import { z } from "zod";

export const evidenceFileSchema = z.object({
	name: z.string().regex(/^[A-Za-z0-9][A-Za-z0-9._-]*$/),
	sha256: z.string().regex(/^sha256:[0-9a-f]{64}$/),
});
export type EvidenceFile = z.infer<typeof evidenceFileSchema>;

export const evidenceRecordSchema = z.object({
	kind: z.enum(["proof", "test"]),
	result: z.enum(["passed", "failed"]),
	at: z.string(),
	target: z.string().min(1),
	label: z.string().min(1),
	artifactSha256: z.string().optional(),
	axioms: z.array(z.string()),
	notes: z.array(z.string()),
	toolVersions: z.record(z.string(), z.string()),
	gitHead: z.string().optional(),
	requirementHash: z.string(),
	chainHash: z.string(),
	files: z.array(evidenceFileSchema),
});
export type EvidenceRecord = z.infer<typeof evidenceRecordSchema>;

export const evidenceSchema = z.object({
	key: z.string(),
	records: z.array(evidenceRecordSchema),
});
export type Evidence = z.infer<typeof evidenceSchema>;

export const verificationStatuses = [
	"Proved",
	"Proved with axioms",
	"Tested",
	"Reviewed",
	"Proof failed",
	"Sign-off revoked",
	"Changed since triage",
	"Not verified",
] as const;
export type VerificationStatus = (typeof verificationStatuses)[number];
