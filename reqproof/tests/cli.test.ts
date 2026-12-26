import { describe, expect, test } from "bun:test";
import { fixtures, runIn } from "./helpers";

const run = (...argv: string[]) => runIn(fixtures, argv);

describe("cli", () => {
	test("--version", async () => {
		expect((await run("--version")).stdout.trim()).toMatch(/^\d+\.\d+\.\d+$/);
	});

	test("an unknown command is a usage error", async () => {
		const r = await run("frobnicate");
		expect(r.code).toBe(2);
		expect(r.stderr).toContain('no command "frobnicate"');
	});

	test("inspect --json lists the requirements", async () => {
		const r = await run("inspect", "safety-monitor.reqif", "--key", "Requirement ID", "--json");
		expect(r.code).toBe(0);
		const data = JSON.parse(r.stdout);
		expect(data.documents[0].requirements.map((q: { key: string }) => q.key)).toContain("SR-042");
	});

	test("a missing file fails with a message and exit 1", async () => {
		const r = await run("inspect", "nope.reqif");
		expect(r.code).toBe(1);
		expect(r.stderr).toContain("no such file");
	});
});
