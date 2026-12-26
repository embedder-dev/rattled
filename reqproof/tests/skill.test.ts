import { describe, expect, test } from "bun:test";
import { cp, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { withoutComments } from "@/commands/show";
import { fixtures, runIn, tempDir } from "./helpers";

const skill = await readFile(join(import.meta.dir, "../../skills/reqproof/SKILL.md"), "utf8");

describe("the skill", () => {
	test("names only commands and options that exist", async () => {
		const help = (await runIn(await tempDir(), ["help"])).stdout;
		const commands = new Set([...help.matchAll(/^ {2}(\S+) {2,}/gm)].map((m) => m[1]));
		const used = [...skill.matchAll(/reqproof\/src\/cli\.ts ([a-z][a-z-]*)|\breqproof ([a-z][a-z-]*)/g)].map(
			(m) => m[1] ?? m[2],
		);
		expect(used.length).toBeGreaterThan(20);
		const unknown = used.filter((c) => !commands.has(c) && !["is", "binary", "never"].includes(c as string));
		expect(unknown).toEqual([]);
		for (const [command, option] of [...skill.matchAll(/`reqproof (\w+)[^`]*?(--[\w-]+)/g)].map((m) => [
			m[1],
			m[2],
		])) {
			const usage = (await runIn(await tempDir(), ["help", command as string])).stdout;
			if (option !== "--json") expect(usage).toContain(option as string);
		}
	});

	test("has the frontmatter Claude Code reads", () => {
		expect(skill).toStartWith("---\nname: reqproof\ndescription: ");
	});
});

describe("show --contract-only", () => {
	test("prints what a sign-off binds, without the requirement's words", async () => {
		const dir = await tempDir();
		await cp(join(fixtures, "safety-monitor.reqif"), join(dir, "v1.reqif"));
		await cp(join(fixtures, "monitor"), join(dir, "monitor"), { recursive: true });
		const spec = join(dir, "monitor/specs/Lib.antt");
		await writeFile(
			spec,
			`-- SR-042: I_trip shall be 12.0 A\n{- configurable at build time -}\n${await readFile(spec, "utf8")}`,
		);
		for (const argv of [
			["init", "--key", "Requirement ID"],
			["import", "v1.reqif"],
			["crates", "add", "monitor"],
		]) {
			expect((await runIn(dir, argv)).code).toBe(0);
		}
		const r = await runIn(dir, ["show", "SR-042", "--contract-only"]);
		expect(r.code).toBe(0);
		expect(r.stdout).toContain("ensures sr_042 { result ≡ in_range limit }");
		expect(r.stdout).toContain("in_range");
		expect(r.stdout).not.toContain("I_trip");
		expect(r.stdout).not.toContain("configurable");
		const missing = await runIn(dir, ["show", "SR-043", "--contract-only"]);
		expect(missing.code).toBe(1);
		expect(missing.stderr).toContain("No function has a clause named sr_043");
	});

	test("strips AnTT and Rattle comments only from their own files", () => {
		expect(withoutComments("specs/A.antt", "a -- note\n{- block\n -}b")).toBe("a\nb");
		expect(withoutComments("src/lib.rt#f#sig", "fn f() // why\n")).toBe("fn f()");
		expect(withoutComments("BUILD.bazel", "x # y -- z")).toBe("x # y -- z");
	});
});
