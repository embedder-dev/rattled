import { describe, expect, test } from "bun:test";
import { cp, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { strFromU8, strToU8, unzipSync, zipSync } from "fflate";
import { fixtures, runIn, tempDir } from "./helpers";

// A real export from a local codebeamer 2.1.0.3: the SWRS tracker of Embedder's BMS example, 23 items.
// codebeamer stores the .reqif uncompressed in the archive.
const real = join(fixtures, "codebeamer-2.1-swrs.reqifz");
const innerName = "BMS 800V Battery Management ECU (Example)-reqproof.reqif";

async function project() {
	const dir = await tempDir();
	await cp(real, join(dir, "v1.reqifz"));
	let tick = 0;
	const run = (...argv: string[]) => runIn(dir, argv, new Date(Date.UTC(2026, 11, 20, 12, tick++)));
	const ok = async (...argv: string[]) => {
		const r = await run(...argv);
		if (r.code !== 0) throw new Error(`${argv.join(" ")}: ${r.stderr}`);
		return r.stdout;
	};
	await ok("init", "--key", "ReqIF.Name", "--key-pattern", "^([A-Z]+-\\d+)\\s");
	return { dir, run, ok };
}

async function inner(path: string): Promise<string> {
	return strFromU8(unzipSync(new Uint8Array(await readFile(path)))[innerName] as Uint8Array);
}

async function rezip(path: string, text: string): Promise<void> {
	await writeFile(path, zipSync({ [innerName]: strToU8(text) }, { level: 0 }));
}

describe("a real codebeamer 2.1 export", () => {
	test("imports 23 requirements, keyed by the ID at the start of the name, in the tracker's order", async () => {
		const p = await project();
		const result = JSON.parse(await p.ok("import", "v1.reqifz", "--json"));
		const keys = Array.from({ length: 23 }, (_, i) => `SWR-${String(i + 1).padStart(3, "0")}`);
		expect(result.added).toEqual(keys);
		const sr = JSON.parse(await p.ok("show", "SWR-023", "--json")).requirement;
		expect(sr.title).toBe("SWR-023 Startup self-test sequencing");
		expect(sr.text).toStartWith("At each wake-up, the software shall run AFE built-in self-tests");
		expect(sr.fields.ASIL).toEqual({ kind: "enumeration", value: ["D"] });
		expect(sr.fields["ReqIF.ForeignID"].value).toBe("1108");
	});

	test("export adds reqproof's attributes and changes nothing of codebeamer's", async () => {
		const p = await project();
		await p.ok("import", "v1.reqifz");
		await p.ok(
			"triage",
			"set",
			"SWR-002",
			"--class",
			"provable-now",
			"--rationale",
			"A threshold comparison",
		);
		const result = JSON.parse(await p.ok("export", "--json"));
		expect(result.changed).toHaveLength(23);
		const before = await inner(real);
		const after = await inner(result.out);
		const removed = before.split("\n").filter((l) => !after.includes(l));
		expect(removed.every((l) => l.includes("<SPEC-OBJECT IDENTIFIER="))).toBe(true);
		expect(after).toContain('<ATTRIBUTE-VALUE-STRING THE-VALUE="provable-now">');
		expect(after.endsWith(before.slice(before.indexOf("<TOOL-EXTENSIONS>")))).toBe(true);

		const reimport = JSON.parse(await p.ok("import", "reqproof-export.reqifz", "--json"));
		expect(reimport.changed).toEqual([]);
	});

	test("codebeamer's own modified fields don't make a requirement stale", async () => {
		const p = await project();
		await p.ok("import", "v1.reqifz");
		await p.ok(
			"triage",
			"set",
			"SWR-002",
			"--class",
			"provable-now",
			"--rationale",
			"A threshold comparison",
		);
		const before = await inner(real);
		const text = before
			.replace(
				/(<ATTRIBUTE-VALUE-DATE THE-VALUE=")[^"]*(">\s*<DEFINITION>\s*<ATTRIBUTE-DEFINITION-DATE-REF>[^<]*-74<)/g,
				(_, a, b) => `${a}2026-12-21T09:00:00Z${b}`,
			)
			.replace(
				/(<ATTRIBUTE-VALUE-STRING THE-VALUE=")[^"]*(">\s*<DEFINITION>\s*<ATTRIBUTE-DEFINITION-STRING-REF>[^<]*-75<)/g,
				(_, a, b) => `${a}importer${b}`,
			);
		expect(text.split("2026-12-21T09:00:00Z").length).toBe(25);
		await rezip(join(p.dir, "v2.reqifz"), text);
		const r = JSON.parse(await p.ok("import", "v2.reqifz", "--json"));
		expect(r.changed).toEqual([]);
		const state = JSON.parse(await p.ok("show", "SWR-002", "--json")).state;
		expect(state).toBe("drafting");
	});
});
