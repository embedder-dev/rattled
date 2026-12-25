import { existsSync } from "node:fs";
import { mkdir, readdir, writeFile } from "node:fs/promises";
import { join } from "node:path";
import type { Host } from "@/host";
import { readReqifContainer, writeReqifContainer } from "@/reqif/archive";
import { parseReqif, serializeReqif } from "@/reqif/model";
import { extractRequirements } from "@/reqif/requirements";
import { deriveAll, type Row } from "@/state/facts";
import { type Store, StoreError } from "@/store/store";
import { evidenceBundle } from "./bundle";
import { readEvidence } from "./records";
import { type EvidenceStatus, evidenceStatus, type WriteBackValues } from "./status";
import { writeBack } from "./writeback";

export interface ExportOptions {
	out: string;
	bundles: string | undefined;
	evidenceUrl: string | undefined;
	now: string;
	host: Host;
}

export interface ExportResult {
	out: string;
	requirements: { key: string; status: string; reason: string; bundle: string | undefined }[];
	changed: string[];
	definitionsAdded: string[];
}

function urlFor(template: string, key: string, file: string): string {
	return template.replaceAll("{key}", encodeURIComponent(key)).replaceAll("{file}", encodeURIComponent(file));
}

export async function statuses(store: Store, evidenceUrl?: string, rows?: Row[]): Promise<EvidenceStatus[]> {
	const out: EvidenceStatus[] = [];
	for (const row of rows ?? (await deriveAll(store))) {
		if (row.requirement.removedAt !== undefined) continue;
		const key = row.requirement.key;
		const url = evidenceUrl ? urlFor(evidenceUrl, key, `${key}-evidence.zip`) : undefined;
		out.push(evidenceStatus(row, await store.triage(key), (await readEvidence(store, key)).records, url));
	}
	return out;
}

async function sourceFile(store: Store): Promise<string> {
	const dir = join(store.dir, "source");
	const names = existsSync(dir) ? await readdir(dir) : [];
	const [name, ...rest] = names;
	if (!name || rest.length > 0)
		throw new StoreError("Nothing to export onto. Run reqproof import FILE first.");
	return join(dir, name);
}

/**
 * Writes the last import back out with reqproof's attributes filled in, ready for codebeamer to re-import.
 * Fails, writing nothing, if the result would change any requirement's own content.
 */
export async function exportEvidence(store: Store, options: ExportOptions): Promise<ExportResult> {
	const container = await readReqifContainer(await sourceFile(store));
	const rows = await deriveAll(store);
	const byIdentifier = new Map(rows.map((r) => [r.requirement.identifier, r]));
	const all = await statuses(store, options.bundles ? options.evidenceUrl : undefined, rows);
	const byKey = new Map(all.map((s) => [s.key, s]));

	const values = new Map<string, WriteBackValues>();
	for (const [identifier, row] of byIdentifier) {
		const status = byKey.get(row.requirement.key);
		if (status) values.set(identifier, status.values);
	}

	const result: ExportResult = { out: options.out, requirements: [], changed: [], definitionsAdded: [] };
	const documents = [];
	for (const doc of container.documents) {
		const model = parseReqif(doc.text);
		const written = writeBack(model, values, options.now);
		result.changed.push(...written.changed.map((id) => byIdentifier.get(id)?.requirement.key ?? id));
		result.definitionsAdded.push(...written.definitionsAdded);
		const text = serializeReqif(model);
		for (const r of extractRequirements(parseReqif(text), store.extractOptions())) {
			const stored = byIdentifier.get(r.identifier)?.requirement;
			if (stored && stored.hash !== r.hash) {
				throw new StoreError(
					`Export would change ${r.key}'s own content; nothing written. This is a bug in reqproof.`,
				);
			}
		}
		documents.push({ name: doc.name, text });
	}

	const gitHead = await options.host.gitHead(store.root);
	for (const s of all) {
		let bundle: string | undefined;
		if (options.bundles && s.record) {
			const row = rows.find((r) => r.requirement.key === s.key);
			if (!row) continue;
			const b = await evidenceBundle(
				store,
				s,
				row.requirement,
				await store.triage(s.key),
				row.check,
				gitHead,
			);
			await mkdir(options.bundles, { recursive: true });
			await writeFile(join(options.bundles, b.name), b.bytes);
			bundle = join(options.bundles, b.name);
		}
		result.requirements.push({ key: s.key, status: s.status, reason: s.reason, bundle });
	}
	await writeReqifContainer(options.out, { zipped: container.zipped, documents, others: container.others });
	return result;
}
