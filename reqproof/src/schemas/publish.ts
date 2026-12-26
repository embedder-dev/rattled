import { mkdir, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { z } from "zod";
import { evidenceSchema } from "./evidence";
import { requirementSchema } from "./requirement";
import {
	configSchema,
	historyEventSchema,
	signoffSchema,
	storedRequirementSchema,
	triageSchema,
} from "./store";

export const published: Record<string, z.ZodType> = {
	requirement: requirementSchema,
	"stored-requirement": storedRequirementSchema,
	config: configSchema,
	triage: triageSchema,
	signoff: signoffSchema,
	"history-event": historyEventSchema,
	evidence: evidenceSchema,
};

export function jsonSchemas(): Record<string, string> {
	return Object.fromEntries(
		Object.entries(published).map(([name, schema]) => [
			`${name}.schema.json`,
			`${JSON.stringify(z.toJSONSchema(schema, { io: "input" }), null, 2)}\n`,
		]),
	);
}

if (import.meta.main) {
	const dir = join(import.meta.dir, "../../schemas");
	await mkdir(dir, { recursive: true });
	for (const [name, text] of Object.entries(jsonSchemas())) await writeFile(join(dir, name), text);
}
