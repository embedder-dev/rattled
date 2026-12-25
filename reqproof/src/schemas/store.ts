import { z } from "zod";
import { requirementSchema } from "./requirement";

export const storeSchemaVersion = 1;

export const signerSchema = z.object({ name: z.string().min(1), email: z.string().min(1) });
export type Signer = z.infer<typeof signerSchema>;

export const configSchema = z.object({
	schemaVersion: z.literal(storeSchemaVersion),
	source: z.object({
		keyAttribute: z.string().min(1),
		keyPattern: z.string().optional(),
		titleAttributes: z.array(z.string()),
		textAttributes: z.array(z.string()),
		hashIgnore: z.array(z.string()),
	}),
	signers: z.array(signerSchema),
	crates: z.array(z.string().min(1)).default([]),
});
export type Config = z.infer<typeof configSchema>;

export const storedRequirementSchema = requirementSchema.extend({
	firstImportedAt: z.string(),
	changedAt: z.string(),
	removedAt: z.string().optional(),
});
export type StoredRequirement = z.infer<typeof storedRequirementSchema>;

export const triageClasses = [
	"provable-now",
	"needs-chip-model",
	"verified-other-way",
	"needs-clarification",
] as const;
export const triageClassSchema = z.enum(triageClasses);
export type TriageClass = z.infer<typeof triageClassSchema>;

export const triageSchema = z.object({
	key: z.string(),
	class: triageClassSchema,
	rationale: z.string().min(1),
	questions: z.array(z.string().min(1)),
	requirementHash: z.string(),
	at: z.string(),
});
export type Triage = z.infer<typeof triageSchema>;

export const signoffSchema = z.object({
	key: z.string(),
	clause: z.string(),
	signer: signerSchema,
	at: z.string(),
	requirement: z.object({ identifier: z.string(), hash: z.string(), lastChange: z.string().optional() }),
	configHash: z.string(),
	regions: z.record(z.string(), z.string()),
	gitHead: z.string().optional(),
});
export type Signoff = z.infer<typeof signoffSchema>;

export const historyEventSchema = z.discriminatedUnion("event", [
	z.object({
		event: z.literal("import"),
		at: z.string(),
		file: z.string(),
		added: z.array(z.string()),
		changed: z.array(z.string()),
		removed: z.array(z.string()),
		restored: z.array(z.string()),
	}),
	z.object({
		event: z.literal("triage"),
		at: z.string(),
		key: z.string(),
		class: triageClassSchema,
		requirementHash: z.string(),
	}),
	z.object({
		event: z.literal("signoff"),
		at: z.string(),
		key: z.string(),
		signer: signerSchema,
		requirementHash: z.string(),
		chainHash: z.string(),
	}),
	z.object({
		event: z.literal("signer-added"),
		at: z.string(),
		signer: signerSchema,
	}),
]);
export type HistoryEvent = z.infer<typeof historyEventSchema>;
