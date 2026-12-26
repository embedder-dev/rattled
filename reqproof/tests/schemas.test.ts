import { expect, test } from "bun:test";
import { readdir, readFile } from "node:fs/promises";
import { join } from "node:path";
import { jsonSchemas } from "@/schemas/publish";

test("the published JSON Schemas match the code (bun run schemas)", async () => {
	const dir = join(import.meta.dir, "../schemas");
	const expected = jsonSchemas();
	expect((await readdir(dir)).sort()).toEqual(Object.keys(expected).sort());
	for (const [name, text] of Object.entries(expected))
		expect(await readFile(join(dir, name), "utf8")).toBe(text);
});
