import { readReqifContainer } from "@/reqif/archive";
import { parseReqif } from "@/reqif/model";
import { extractRequirements } from "@/reqif/requirements";
import type { Requirement } from "@/schemas/requirement";
import type { StoredRequirement } from "@/schemas/store";
import { type Store, StoreError } from "./store";

export interface ImportResult {
	file: string;
	added: string[];
	changed: string[];
	removed: string[];
	restored: string[];
	unchanged: string[];
}

export async function readRequirements(file: string, store: Store): Promise<Requirement[]> {
	const container = await readReqifContainer(file);
	const all = container.documents.flatMap((d) =>
		extractRequirements(parseReqif(d.text), store.extractOptions()),
	);
	const seen = new Map<string, string>();
	for (const r of all) {
		const other = seen.get(r.key);
		if (other !== undefined)
			throw new StoreError(`Two requirements have the key ${r.key} (${other} and ${r.identifier})`);
		seen.set(r.key, r.identifier);
	}
	return all;
}

function same(a: StoredRequirement, b: StoredRequirement): boolean {
	return JSON.stringify(a) === JSON.stringify(b);
}

export async function importRequirements(store: Store, file: string, now: string): Promise<ImportResult> {
	const incoming = await readRequirements(file, store);
	const existing = await store.requirements();
	const byIdentifier = new Map(existing.map((r) => [r.identifier, r]));
	const byKey = new Map(existing.map((r) => [r.key, r]));
	const result: ImportResult = { file, added: [], changed: [], removed: [], restored: [], unchanged: [] };
	const writes: StoredRequirement[] = [];
	const seen = new Set<string>();

	for (const r of incoming) {
		const old = byIdentifier.get(r.identifier) ?? byKey.get(r.key);
		if (old && old.key !== r.key) {
			throw new StoreError(
				`The item ${r.identifier} was ${old.key} and is now ${r.key}. reqproof doesn't rename requirements; check the key attribute "${store.config.source.keyAttribute}".`,
			);
		}
		seen.add(r.key);
		if (!old) {
			result.added.push(r.key);
			writes.push({ ...r, firstImportedAt: now, changedAt: now });
			continue;
		}
		const changed = old.hash !== r.hash;
		if (old.removedAt !== undefined) result.restored.push(r.key);
		if (changed) result.changed.push(r.key);
		else if (old.removedAt === undefined) result.unchanged.push(r.key);
		const next: StoredRequirement = {
			...r,
			firstImportedAt: old.firstImportedAt,
			changedAt: changed ? now : old.changedAt,
		};
		if (!same(old, next)) writes.push(next);
	}

	for (const old of existing) {
		if (seen.has(old.key) || old.removedAt !== undefined) continue;
		result.removed.push(old.key);
		writes.push({ ...old, removedAt: now });
	}

	for (const w of writes) await store.writeRequirement(w);
	await store.saveSource(file);
	await store.record({
		event: "import",
		at: now,
		file: file.split("/").pop() ?? file,
		added: result.added,
		changed: result.changed,
		removed: result.removed,
		restored: result.restored,
	});
	return result;
}
