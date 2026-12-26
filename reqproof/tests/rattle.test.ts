import { describe, expect, test } from "bun:test";
import { cp, mkdir, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { rattleName } from "@/rattle/crate";
import { clausesInGoal, parseDevOutput } from "@/rattle/output";
import { addToLib } from "@/rattle/scaffold";
import { fakeHost, fixtures, runIn, tempDir } from "./helpers";

const failing = await readFile(join(fixtures, "dev-output.txt"), "utf8");
const passing = await readFile(join(fixtures, "dev-pass.txt"), "utf8");

describe("Rattle's output", () => {
	test("open goals, by function", () => {
		const out = parseDevOutput(failing);
		expect(out.passed).toBe(false);
		expect(out.diagnostics.map((d) => [d.function, d.kind, d.file, d.line])).toEqual([
			["threshold_ok", "unanswered", "monitor/src/lib.rt", 22],
			["should_trip", "tactic", "monitor/src/lib.rt", 7],
		]);
		const goals = out.diagnostics[0]?.goals ?? [];
		expect(goals.map((g) => [g.name, g.line, g.claim])).toEqual([
			["returns-clause-sr_042", 25, "result ≡ in_range limit"],
			["overflow_add-sum", 25, "limit + 1 < 2 ^ 16"],
		]);
		expect(goals[0]?.text).toContain("-- the default tactic left this");
	});

	test("a passing trial", () => {
		expect(parseDevOutput(passing)).toEqual({ passed: true, diagnostics: [] });
	});

	test("clause names in goal names", () => {
		expect(clausesInGoal("returns-clause-sr_042")).toEqual(["sr_042"]);
		expect(clausesInGoal("returns-in-Last-clause-found")).toEqual(["found"]);
		expect(clausesInGoal("overflow_add-sum")).toEqual([]);
	});

	test("function names for --only", () => {
		expect(rattleName("threshold_ok")).toBe("threshold_ok");
		expect(rattleName("impl Monitor::reset")).toBe("impl-Monitor-reset");
		expect(rattleName("impl<T> Ring<T>::push")).toBe("impl-Ring-push");
		expect(rattleName("pub mod limits::check")).toBe("limits-check");
		expect(rattleName("impl Drop for Monitor::drop")).toBeUndefined();
	});

	test("exporting a spec module from Lib.antt, once", () => {
		const lib = "-- header\n\npub mod Old\n\nabbrev pub x : ℕ\nx = 1\n";
		const once = addToLib(lib, "SR042");
		expect(once).toBe(
			"-- header\n\npub mod Old\npub mod SR042\npub from SR042 use *\n\nabbrev pub x : ℕ\nx = 1\n",
		);
		expect(addToLib(once, "SR042")).toBe(once);
		expect(addToLib("", "SR042")).toBe("pub mod SR042\npub from SR042 use *\n");
	});
});

async function project() {
	const dir = await tempDir();
	await cp(join(fixtures, "safety-monitor.reqif"), join(dir, "v1.reqif"));
	await cp(join(fixtures, "monitor"), join(dir, "monitor"), { recursive: true });
	await writeFile(join(dir, "MODULE.bazel"), 'module(name = "demo")\n');
	const host = fakeHost();
	const run = (...argv: string[]) => runIn(dir, argv, new Date("2026-12-20T12:00:00Z"), host);
	for (const argv of [
		["init", "--key", "Requirement ID"],
		["import", "v1.reqif"],
		["crates", "add", "monitor"],
	]) {
		expect((await run(...argv)).code).toBe(0);
	}
	return { dir, host, run };
}

describe("check", () => {
	test("runs the trial on the requirement's functions and lists only its goals", async () => {
		const p = await project();
		p.host.onExec = () => ({ code: 1, stdout: "", stderr: failing });
		const r = await p.run("check", "SR-042", "--json");
		expect(r.code).toBe(1);
		expect(p.host.commands).toEqual([
			{ command: ["bazel", "run", "//monitor:monitor.dev", "--", "--only", "threshold_ok"], cwd: p.dir },
		]);
		const data = JSON.parse(r.stdout);
		expect(data.goals.map((g: { name: string }) => g.name)).toEqual([
			"returns-clause-sr_042",
			"overflow_add-sum",
		]);
		expect(data.unrelatedGoals).toBe(1);
	});

	test("a method's prefix, and a clean trial", async () => {
		const p = await project();
		p.host.onExec = () => ({ code: 0, stdout: passing, stderr: "" });
		const r = await p.run("check", "SR-041");
		expect(r.code).toBe(0);
		expect(p.host.commands[0]?.command.slice(-2)).toEqual(["--only", "impl-Monitor-reset"]);
		expect(r.stdout).toContain("SR-041: no open goals");
	});

	test("a requirement with no clause is sent to scaffold", async () => {
		const p = await project();
		const r = await p.run("check", "SR-043");
		expect(r.code).toBe(1);
		expect(r.stderr).toContain("Run reqproof scaffold SR-043");
	});

	test("--verdict builds the crate and reads its axioms", async () => {
		const p = await project();
		p.host.onExec = async () => {
			await mkdir(join(p.dir, "bazel-bin/monitor"), { recursive: true });
			await writeFile(join(p.dir, "bazel-bin/monitor/monitor.verdict.axioms"), "Prim.Axiom.lem\n");
			return { code: 0, stdout: "", stderr: "" };
		};
		const r = await p.run("check", "SR-042", "--verdict", "--json");
		expect(r.code).toBe(0);
		expect(p.host.commands[0]?.command).toEqual(["bazel", "build", "//monitor:monitor"]);
		expect(JSON.parse(r.stdout).axioms).toEqual(["Prim.Axiom.lem"]);

		const evidence = JSON.parse(await readFile(join(p.dir, ".reqproof/evidence/SR-042.json"), "utf8"));
		expect(evidence.records).toHaveLength(1);
		expect(evidence.records[0]).toMatchObject({
			kind: "proof",
			result: "passed",
			target: "x86_64-linux",
			label: "//monitor:monitor",
			axioms: ["Prim.Axiom.lem"],
		});
		expect(evidence.records[0].files[0].name).toBe("verdict.log");
	});

	test("a failed build has no verdict", async () => {
		const p = await project();
		p.host.onExec = () => ({ code: 1, stdout: "", stderr: failing });
		const r = await p.run("check", "SR-042", "--verdict");
		expect(r.code).toBe(1);
		expect(r.stderr).toContain("monitor has no verdict");
		const evidence = JSON.parse(await readFile(join(p.dir, ".reqproof/evidence/SR-042.json"), "utf8"));
		expect(evidence.records[0]).toMatchObject({ result: "failed", axioms: [] });
		const log = await readFile(join(p.dir, ".reqproof/evidence/SR-042/verdict.log"), "utf8");
		expect(log).toStartWith("$ bazel build //monitor:monitor\n");
	});
});

describe("scaffold", () => {
	test("writes the spec module, exports it and prints the clause", async () => {
		const p = await project();
		const r = await p.run("scaffold", "SR-043");
		expect(r.code).toBe(0);
		expect(r.stdout).toContain("ensures sr_043 { specs.sr_043_holds");
		const spec = await readFile(join(p.dir, "monitor/specs/SR043.antt"), "utf8");
		expect(spec).toContain("-- SR-043: Status report");
		expect(spec).toContain("-- The monitor shall send a status frame");
		expect(spec).toContain("abbrev pub sr_043_holds");
		const lib = await readFile(join(p.dir, "monitor/specs/Lib.antt"), "utf8");
		expect(lib.startsWith("pub mod SR043\npub from SR043 use *\n\nfrom Prim.Native.Nat")).toBe(true);
		expect((await p.run("scaffold", "SR-043")).stderr).toContain("already exists");
	});

	test("refuses a crate with sign-offs, which a new spec file would revoke", async () => {
		const p = await project();
		await p.run("triage", "set", "SR-042", "--class", "provable-now", "--rationale", "x");
		p.host.tty = true;
		p.host.answers = ["yes", "SR-042"];
		await p.run("signers", "add", "Bob Wei", "bob@example.com");
		expect((await p.run("signoff", "SR-042")).code).toBe(0);
		const r = await p.run("scaffold", "SR-043");
		expect(r.code).toBe(1);
		expect(r.stderr).toContain("would revoke the sign-off of SR-042");
	});
});

describe("next", () => {
	test("orders the work and says who does it", async () => {
		const p = await project();
		const first = JSON.parse((await p.run("next", "--json")).stdout).steps;
		expect(first).toEqual([expect.objectContaining({ key: "SR-040", action: "triage", who: "agent" })]);
		for (const key of ["SR-040", "SR-041", "SR-042", "SR-043", "SR-044", "SR-045"]) {
			await p.run("triage", "set", key, "--class", "provable-now", "--rationale", "x");
		}
		const all = JSON.parse((await p.run("next", "--all", "--json")).stdout).steps;
		expect(
			all.map((s: { key: string; action: string; who: string }) => `${s.key} ${s.action} ${s.who}`),
		).toEqual([
			"SR-043 scaffold agent",
			"SR-044 scaffold agent",
			"SR-045 scaffold agent",
			"SR-040 request-signoff person",
			"SR-041 request-signoff person",
			"SR-042 request-signoff person",
		]);
	});
});
