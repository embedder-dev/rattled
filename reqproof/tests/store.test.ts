import { describe, expect, test } from "bun:test";
import { readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { fixtures, runIn, tempDir } from "./helpers";

const source = await readFile(join(fixtures, "safety-monitor.reqif"), "utf8");

async function project(): Promise<{ dir: string; run: (...argv: string[]) => ReturnType<typeof runIn> }> {
	const dir = await tempDir();
	await writeFile(join(dir, "v1.reqif"), source);
	let tick = 0;
	const run = (...argv: string[]) => runIn(dir, argv, new Date(Date.UTC(2026, 11, 20, 12, tick++)));
	expect((await run("init", "--key", "Requirement ID")).code).toBe(0);
	return { dir, run };
}

async function states(run: (...argv: string[]) => ReturnType<typeof runIn>, ...flags: string[]) {
	const r = await run("status", "--json", ...flags);
	expect(r.code).toBe(0);
	return Object.fromEntries(
		JSON.parse(r.stdout).requirements.map((q: { key: string; state: string }) => [q.key, q.state]),
	);
}

describe("store", () => {
	test("commands outside a project say to run init", async () => {
		const r = await runIn(await tempDir(), ["status"]);
		expect(r.code).toBe(1);
		expect(r.stderr).toContain("Run reqproof init first");
	});

	test("init refuses to run twice", async () => {
		const { run } = await project();
		expect((await run("init")).stderr).toContain("already exists");
	});

	test("a first import adds every requirement, untriaged", async () => {
		const { dir, run } = await project();
		const r = await run("import", "v1.reqif", "--json");
		expect(JSON.parse(r.stdout).added).toEqual(["SR-040", "SR-041", "SR-042", "SR-043", "SR-044", "SR-045"]);
		expect(Object.values(await states(run))).toEqual(Array(6).fill("untriaged"));
		const stored = JSON.parse(await readFile(join(dir, ".reqproof/requirements/SR-042.json"), "utf8"));
		expect(stored.title).toBe("Trip threshold");
		expect(await readFile(join(dir, ".reqproof/source/v1.reqif"), "utf8")).toBe(source);
	});

	test("triage moves a requirement on, and needs a rationale", async () => {
		const { run } = await project();
		await run("import", "v1.reqif");
		expect((await run("triage", "set", "SR-042", "--class", "provable-now")).code).toBe(2);
		expect(
			(await run("triage", "set", "SR-042", "--class", "needs-clarification", "--rationale", "unclear"))
				.stderr,
		).toContain("at least one --question");
		await run("triage", "set", "SR-042", "--class", "provable-now", "--rationale", "A pure threshold check");
		await run(
			"triage",
			"set",
			"SR-045",
			"--class",
			"needs-chip-model",
			"--rationale",
			"Needs the H5 flash model",
		);
		await run(
			"triage",
			"set",
			"SR-043",
			"--class",
			"needs-clarification",
			"--rationale",
			"Timing source unclear",
			"--question",
			"Is 100 ms a period or a deadline?",
		);
		const s = await states(run);
		expect(s["SR-042"]).toBe("drafting");
		expect(s["SR-045"]).toBe("needs-chip-model");
		expect(s["SR-043"]).toBe("needs-clarification");
		expect(s["SR-040"]).toBe("untriaged");
	});

	test("a re-import after an edit marks only that requirement stale", async () => {
		const { dir, run } = await project();
		await run("import", "v1.reqif");
		for (const key of ["SR-040", "SR-041", "SR-042"]) {
			await run("triage", "set", key, "--class", "provable-now", "--rationale", "pure logic");
		}
		const edited = source
			.replace("12.0 A &#177; 0.5 A", "11.0 A &#177; 0.5 A")
			.replace(/LAST-CHANGE="2026-12-1\dT/g, 'LAST-CHANGE="2026-12-19T');
		await writeFile(join(dir, "v2.reqif"), edited);
		const r = JSON.parse((await run("import", "v2.reqif", "--json")).stdout);
		expect(r.changed).toEqual(["SR-042"]);
		expect(r.unchanged).toHaveLength(5);
		const s = await states(run);
		expect(s["SR-042"]).toBe("stale");
		expect(s["SR-040"]).toBe("drafting");
		expect(s["SR-041"]).toBe("drafting");

		const shown = JSON.parse((await run("show", "SR-042", "--json")).stdout);
		expect(shown.state).toBe("stale");
		expect(shown.next).toBe("reqproof triage set SR-042");
		expect(shown.history.map((e: { event: string }) => e.event)).toEqual(["import", "triage", "import"]);

		await run("triage", "set", "SR-042", "--class", "provable-now", "--rationale", "still pure logic");
		expect((await states(run))["SR-042"]).toBe("drafting");
	});

	test("a removed requirement is withdrawn, and comes back if it returns", async () => {
		const { dir, run } = await project();
		await run("import", "v1.reqif");
		const start = source.indexOf("<SPEC-OBJECT IDENTIFIER", source.indexOf("item-1044") - 200);
		const end = source.indexOf("</SPEC-OBJECT>", start) + "</SPEC-OBJECT>".length;
		const without = (source.slice(0, start) + source.slice(end)).replace(
			/<SPEC-HIERARCHY[^>]*h-1044[\s\S]*?<\/SPEC-HIERARCHY>/,
			"",
		);
		await writeFile(join(dir, "v2.reqif"), without);
		expect(JSON.parse((await run("import", "v2.reqif", "--json")).stdout).removed).toEqual(["SR-044"]);
		expect((await states(run))["SR-044"]).toBeUndefined();
		expect((await states(run, "--all"))["SR-044"]).toBe("withdrawn");
		expect((await run("triage", "set", "SR-044", "--class", "provable-now", "--rationale", "x")).code).toBe(
			1,
		);
		expect(JSON.parse((await run("import", "v1.reqif", "--json")).stdout).restored).toEqual(["SR-044"]);
		expect((await states(run))["SR-044"]).toBe("untriaged");
	});

	test("an item whose key changes is refused", async () => {
		const { dir, run } = await project();
		await run("import", "v1.reqif");
		await writeFile(join(dir, "v2.reqif"), source.replace('THE-VALUE="SR-042"', 'THE-VALUE="SR-142"'));
		const r = await run("import", "v2.reqif");
		expect(r.code).toBe(1);
		expect(r.stderr).toContain("was SR-042 and is now SR-142");
	});

	test("an unchanged re-import writes nothing but the log", async () => {
		const { dir, run } = await project();
		await run("import", "v1.reqif");
		const before = await readFile(join(dir, ".reqproof/requirements/SR-040.json"), "utf8");
		const r = JSON.parse((await run("import", "v1.reqif", "--json")).stdout);
		expect(r.unchanged).toHaveLength(6);
		expect(await readFile(join(dir, ".reqproof/requirements/SR-040.json"), "utf8")).toBe(before);
	});
});
