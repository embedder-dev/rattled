import { describe, expect, test } from "bun:test";
import { cp, mkdir, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { type FakeHost, fakeHost, fixtures, runIn, tempDir } from "./helpers";

interface Project {
	dir: string;
	host: FakeHost;
	run: (...argv: string[]) => ReturnType<typeof runIn>;
	edit: (path: string, from: string, to: string) => Promise<void>;
	hook: (input: object) => ReturnType<typeof runIn>;
}

async function project(): Promise<Project> {
	const dir = await tempDir();
	await cp(join(fixtures, "safety-monitor.reqif"), join(dir, "v1.reqif"));
	await cp(join(fixtures, "monitor"), join(dir, "monitor"), { recursive: true });
	const host = fakeHost();
	let tick = 0;
	const run = (...argv: string[]) => runIn(dir, argv, new Date(Date.UTC(2026, 11, 20, 12, tick++)), host);
	const edit = async (path: string, from: string, to: string) => {
		const text = await readFile(join(dir, path), "utf8");
		if (!text.includes(from)) throw new Error(`${path} has no ${from}`);
		await writeFile(join(dir, path), text.replace(from, to));
	};
	const hook = async (input: object) => {
		host.stdin = JSON.stringify({ cwd: dir, ...input });
		return run("gate", "check-edit");
	};
	for (const argv of [
		["init", "--key", "Requirement ID"],
		["import", "v1.reqif"],
		["crates", "add", "monitor"],
		["triage", "set", "SR-042", "--class", "provable-now", "--rationale", "A range check"],
	]) {
		const r = await run(...argv);
		if (r.code !== 0) throw new Error(`${argv.join(" ")}: ${r.stderr}`);
	}
	return { dir, host, run, edit, hook };
}

async function signed(): Promise<Project> {
	const p = await project();
	p.host.tty = true;
	p.host.answers = ["yes", "SR-042"];
	expect((await p.run("signers", "add", "Bob Wei", "bob@example.com")).code).toBe(0);
	const r = await p.run("signoff", "SR-042");
	expect(r.stderr).toBe("");
	expect(r.code).toBe(0);
	p.host.tty = false;
	return p;
}

async function stateOf(p: Project, key: string): Promise<{ state: string; reason: string; next?: string }> {
	return JSON.parse((await p.run("show", key, "--json")).stdout);
}

describe("signers and sign-off are for people", () => {
	test("agents and CI can't add a signer or sign", async () => {
		const p = await project();
		const add = await p.run("signers", "add", "Agent", "agent@example.com");
		expect(add.code).toBe(1);
		expect(add.stderr).toContain("Only a person at a terminal");
		const sign = await p.run("signoff", "SR-042");
		expect(sign.code).toBe(1);
		expect(sign.stderr).toContain("Only a person at a terminal can sign off");
	});

	test("someone who isn't a signer can't sign", async () => {
		const p = await project();
		p.host.tty = true;
		const r = await p.run("signoff", "SR-042");
		expect(r.stderr).toContain("bob@example.com) is not a signer");
	});

	test("the signer has to type the key", async () => {
		const p = await project();
		p.host.tty = true;
		p.host.answers = ["yes", "y"];
		await p.run("signers", "add", "Bob Wei", "bob@example.com");
		const r = await p.run("signoff", "SR-042");
		expect(r.stderr).toContain("Not signed");
		expect((await stateOf(p, "SR-042")).state).toBe("drafting");
	});

	test("only a requirement triaged as provable now, with a clause, can be signed", async () => {
		const p = await project();
		p.host.tty = true;
		p.host.answers = ["yes"];
		await p.run("signers", "add", "Bob Wei", "bob@example.com");
		expect((await p.run("signoff", "SR-040")).stderr).toContain("SR-040 is untriaged");
		await p.run("triage", "set", "SR-043", "--class", "provable-now", "--rationale", "x");
		expect((await p.run("signoff", "SR-043")).stderr).toContain("No function has a clause named sr_043");
	});

	test("a sign-off records the signer, the requirement and every region's hash", async () => {
		const p = await signed();
		expect(p.host.asked.at(-1)).toBe("Type SR-042 to sign as Bob Wei <bob@example.com>: ");
		const record = JSON.parse(await readFile(join(p.dir, ".reqproof/signoffs/SR-042.json"), "utf8"));
		expect(record.signer).toEqual({ name: "Bob Wei", email: "bob@example.com" });
		expect(record.clause).toBe("sr_042");
		expect(Object.keys(record.regions).sort()).toEqual([
			"monitor/BUILD.bazel",
			"monitor/specs/Lib.antt",
			"monitor/src/lib.rt##ghost-imports",
			"monitor/src/lib.rt##inner-attribute",
			"monitor/src/lib.rt#threshold_ok#attribute",
			"monitor/src/lib.rt#threshold_ok#clause:ensures sr_042",
			"monitor/src/lib.rt#threshold_ok#signature",
		]);
		expect((await stateOf(p, "SR-042")).state).toBe("signed");
		expect((await p.run("verify")).code).toBe(0);
	});
});

describe("verify", () => {
	test("bodies and proofs are free", async () => {
		const p = await signed();
		await p.edit("monitor/src/lib.rt", "limit >= 5000 && limit <= 20000", "(5000..=20000).contains(&limit)");
		await p.edit("monitor/proofs/Lib.antt", "(auto)", "(auto, extra)");
		await p.edit("monitor/src/lib.rt", "ensures sr_040 { result", "ensures sr_040 { ¬ result");
		const r = await p.run("verify");
		expect(r.stdout).toContain("SR-042  ok");
		expect(r.code).toBe(0);
	});

	test("a changed clause, spec, build rule or new requires revokes the sign-off", async () => {
		const cases: [string, string, string, string][] = [
			["monitor/src/lib.rt", "result ≡ in_range limit", "result ≡ true", "region-changed"],
			["monitor/specs/Lib.antt", "leb limit 20000", "leb limit 30000", "region-changed"],
			["monitor/BUILD.bazel", 'name = "monitor",', 'name = "monitor", proved = False,', "region-changed"],
			[
				"monitor/src/lib.rt",
				"    ensures sr_042",
				"    requires { limit < 9 }\n    ensures sr_042",
				"region-added",
			],
			["monitor/src/lib.rt", "#[total]\npub fn threshold_ok", "pub fn threshold_ok", "region-removed"],
		];
		for (const [path, from, to, kind] of cases) {
			const p = await signed();
			await p.edit(path, from, to);
			const r = await p.run("verify", "--json");
			expect(r.code).toBe(1);
			const result = JSON.parse(r.stdout);
			expect(result.ok).toBe(false);
			expect(result.signoffs[0].problems.map((x: { kind: string }) => x.kind)).toContain(kind);
			expect((await stateOf(p, "SR-042")).state).toBe("signoff-revoked");
		}
	});

	test("a file that can't be read fails closed", async () => {
		const p = await signed();
		await p.edit("monitor/src/lib.rt", "pub struct Monitor {", "pub struct Monitor {{");
		const r = await p.run("verify");
		expect(r.code).toBe(1);
		expect(r.stdout).toContain("extract-error");
	});

	test("a requirement edited in codebeamer revokes its sign-off and asks for triage", async () => {
		const p = await signed();
		const source = await readFile(join(p.dir, "v1.reqif"), "utf8");
		await writeFile(join(p.dir, "v2.reqif"), source.replace("12.0 A &#177; 0.5 A", "11.0 A &#177; 0.5 A"));
		await p.run("import", "v2.reqif");
		const s = await stateOf(p, "SR-042");
		expect(s.state).toBe("signoff-revoked");
		expect(s.reason).toContain("requirement-changed");
		expect(s.next).toBe("reqproof triage set SR-042");
		await p.run("triage", "set", "SR-042", "--class", "provable-now", "--rationale", "still a range check");
		expect((await stateOf(p, "SR-042")).next).toBe("redraft, then a human runs reqproof signoff SR-042");
	});

	test("changing how requirements are read revokes sign-offs", async () => {
		const p = await signed();
		const path = join(p.dir, ".reqproof/config.json");
		const config = JSON.parse(await readFile(path, "utf8"));
		config.source.hashIgnore.push("ReqIF.Text");
		await writeFile(path, JSON.stringify(config));
		expect((await p.run("verify")).stdout).toContain("config-changed");
	});

	test("a sign-off by someone no longer a signer doesn't count", async () => {
		const p = await signed();
		const path = join(p.dir, ".reqproof/config.json");
		const config = JSON.parse(await readFile(path, "utf8"));
		config.signers = [];
		await writeFile(path, JSON.stringify(config));
		expect((await p.run("verify")).stdout).toContain("signer-not-allowed");
	});
});

describe("gate check-edit", () => {
	const lib = (p: Project) => join(p.dir, "monitor/src/lib.rt");

	test("refuses an Edit to a signed clause, with exit 2 and the reason", async () => {
		const p = await signed();
		const r = await p.hook({
			tool_name: "Edit",
			tool_input: { file_path: lib(p), old_string: "result ≡ in_range limit", new_string: "result ≡ true" },
		});
		expect(r.code).toBe(2);
		expect(r.stderr).toContain("SR-042 (signed by Bob Wei)");
		expect(r.stderr).toContain("threshold_ok#clause:ensures sr_042");
	});

	test("allows bodies, proofs and unsigned clauses", async () => {
		const p = await signed();
		const allowed = [
			{
				tool_name: "Edit",
				tool_input: { file_path: lib(p), old_string: "limit >= 5000", new_string: "5000 <= limit" },
			},
			{
				tool_name: "Edit",
				tool_input: { file_path: lib(p), old_string: "result ≡ trips", new_string: "result ≡ ¬ trips" },
			},
			{
				tool_name: "Write",
				tool_input: { file_path: join(p.dir, "monitor/proofs/Extra.antt"), content: "x" },
			},
			{ tool_name: "Write", tool_input: { file_path: join(p.dir, "notes.md"), content: "x" } },
			{ tool_name: "Bash", tool_input: { command: "ls" } },
		];
		for (const input of allowed) {
			const r = await p.hook(input);
			expect(`${JSON.stringify(input)} ${r.code} ${r.stderr}`).toBe(`${JSON.stringify(input)} 0 `);
		}
	});

	test("refuses specs, build files, a new spec file and the store", async () => {
		const p = await signed();
		const refused = [
			{
				tool_name: "MultiEdit",
				tool_input: {
					file_path: join(p.dir, "monitor/specs/Lib.antt"),
					edits: [{ old_string: "leb limit 20000", new_string: "leb limit 30000" }],
				},
			},
			{ tool_name: "Write", tool_input: { file_path: join(p.dir, "monitor/specs/More.antt"), content: "x" } },
			{
				tool_name: "Edit",
				tool_input: {
					file_path: join(p.dir, "monitor/BUILD.bazel"),
					old_string: "deps",
					new_string: "proved = False, deps",
				},
			},
			{
				tool_name: "Write",
				tool_input: { file_path: join(p.dir, ".reqproof/signoffs/SR-043.json"), content: "{}" },
			},
			{
				tool_name: "Edit",
				tool_input: {
					file_path: lib(p),
					old_string: "#[total]\npub fn threshold_ok",
					new_string: "pub fn threshold_ok",
				},
			},
		];
		for (const input of refused) expect((await p.hook(input)).code).toBe(2);
	});

	test("refuses when it can't make sense of the input", async () => {
		const p = await signed();
		p.host.stdin = "not json";
		const r = await p.run("gate", "check-edit");
		expect(r.code).toBe(2);
		expect(r.stderr).toContain("refuses it");
	});

	test("an edit before any sign-off is free", async () => {
		const p = await project();
		const r = await p.hook({
			tool_name: "Edit",
			tool_input: { file_path: lib(p), old_string: "result ≡ in_range limit", new_string: "result ≡ true" },
		});
		expect(r.code).toBe(0);
	});
});

describe("gate install", () => {
	test("adds the Claude Code hook and a pre-commit hook, once", async () => {
		const p = await project();
		Bun.spawnSync(["git", "init", "-q"], { cwd: p.dir });
		expect((await p.run("gate", "install")).code).toBe(0);
		expect((await p.run("gate", "install")).code).toBe(0);
		const settings = JSON.parse(await readFile(join(p.dir, ".claude/settings.json"), "utf8"));
		expect(settings.hooks.PreToolUse).toEqual([
			{
				matcher: "Edit|MultiEdit|Write|NotebookEdit",
				hooks: [{ type: "command", command: "reqproof gate check-edit || exit 2" }],
			},
		]);
		expect(await readFile(join(p.dir, ".git/hooks/pre-commit"), "utf8")).toContain("exec reqproof verify");
	});

	test("fails closed when reqproof can't run, and upgrades a hook that didn't", async () => {
		const p = await project();
		await mkdir(join(p.dir, ".claude"), { recursive: true });
		const old = {
			matcher: "Edit|MultiEdit|Write|NotebookEdit",
			hooks: [{ type: "command", command: "reqproof gate check-edit" }],
		};
		await writeFile(join(p.dir, ".claude/settings.json"), JSON.stringify({ hooks: { PreToolUse: [old] } }));
		expect((await p.run("gate", "install")).code).toBe(0);
		const settings = JSON.parse(await readFile(join(p.dir, ".claude/settings.json"), "utf8"));
		expect(settings.hooks.PreToolUse).toHaveLength(1);
		const command = settings.hooks.PreToolUse[0].hooks[0].command;
		expect(command).toBe("reqproof gate check-edit || exit 2");
		const missing = Bun.spawnSync(["sh", "-c", command.replace("reqproof", "reqproof-not-installed")]);
		expect(missing.exitCode).toBe(2);
	});
});
