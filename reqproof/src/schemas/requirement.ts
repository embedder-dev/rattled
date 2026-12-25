import { z } from "zod";

export const fieldValueSchema = z.discriminatedUnion("kind", [
	z.object({ kind: z.enum(["string", "integer", "real", "boolean", "date"]), value: z.string() }),
	z.object({ kind: z.literal("enumeration"), value: z.array(z.string()) }),
	z.object({ kind: z.literal("xhtml"), value: z.string(), text: z.string() }),
]);
export type FieldValue = z.infer<typeof fieldValueSchema>;

export const requirementSchema = z.object({
	key: z.string().min(1),
	identifier: z.string().min(1),
	lastChange: z.string().optional(),
	type: z.string(),
	title: z.string(),
	text: z.string(),
	fields: z.record(z.string(), fieldValueSchema),
	hash: z.string().regex(/^sha256:[0-9a-f]{64}$/),
	specification: z.string().optional(),
	parentIdentifier: z.string().optional(),
	order: z.number().int().nonnegative(),
});
export type Requirement = z.infer<typeof requirementSchema>;
