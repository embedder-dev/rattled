import { createHash } from "node:crypto";
import { existsSync } from "node:fs";
import { mkdir, readFile, rename, writeFile } from "node:fs/promises";
import { dirname, join } from "node:path";
import { type Evidence, type EvidenceRecord, evidenceFileSchema, evidenceSchema } from "@/schemas/evidence";
import { fileNameForKey, type Store, StoreError } from "@/store/store";

export interface EvidenceInput extends Omit<EvidenceRecord, "files"> {
	files?: { name: string; content: string | Uint8Array }[];
}

function evidencePath(store: Store, key: string): string {
	return join(store.dir, "evidence", fileNameForKey(key));
}

export function evidenceFilesDir(store: Store, key: string): string {
	return join(store.dir, "evidence", key);
}

function sha256(content: string | Uint8Array): string {
	return `sha256:${createHash("sha256").update(content).digest("hex")}`;
}

export async function readEvidence(store: Store, key: string): Promise<Evidence> {
	const path = evidencePath(store, key);
	if (!existsSync(path)) return { key, records: [] };
	const parsed = evidenceSchema.safeParse(JSON.parse(await readFile(path, "utf8")));
	if (!parsed.success) throw new StoreError(`${path} is not valid: ${parsed.error.message}`);
	return parsed.data;
}

export async function readEvidenceFile(store: Store, key: string, name: string): Promise<Uint8Array> {
	return new Uint8Array(
		await readFile(join(evidenceFilesDir(store, key), evidenceFileSchema.shape.name.parse(name))),
	);
}

/**
 * Records one run's evidence for a requirement. The Rattle runner calls this after a full build, with Bazel's
 * exit status as the result. A record replaces the last one of the same kind and target.
 */
export async function recordEvidence(
	store: Store,
	key: string,
	input: EvidenceInput,
): Promise<EvidenceRecord> {
	const { files: inputs = [], ...rest } = input;
	const dir = evidenceFilesDir(store, key);
	const files = [];
	for (const f of inputs) {
		evidenceFileSchema.shape.name.parse(f.name);
		await mkdir(dir, { recursive: true });
		await writeFile(join(dir, f.name), f.content);
		files.push({ name: f.name, sha256: sha256(f.content) });
	}
	const record: EvidenceRecord = { ...rest, files };
	const evidence = await readEvidence(store, key);
	const records = evidence.records.filter((r) => r.kind !== record.kind || r.target !== record.target);
	records.push(record);
	const path = evidencePath(store, key);
	await mkdir(dirname(path), { recursive: true });
	await writeFile(`${path}.tmp`, `${JSON.stringify(evidenceSchema.parse({ key, records }), null, 2)}\n`);
	await rename(`${path}.tmp`, path);
	return record;
}
