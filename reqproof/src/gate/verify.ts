import type { Signoff, StoredRequirement } from "@/schemas/store";
import type { Store } from "@/store/store";
import { chainFor, configHash, diffRegions, type Scan, scanCrates } from "./chain";

export type Problem =
	| { kind: "signer-not-allowed"; detail: string }
	| { kind: "requirement-missing"; detail: string }
	| { kind: "requirement-withdrawn"; detail: string }
	| { kind: "requirement-changed"; detail: string }
	| { kind: "config-changed"; detail: string }
	| { kind: "extract-error"; detail: string }
	| { kind: "region-changed" | "region-added" | "region-removed"; detail: string };

export interface SignoffCheck {
	key: string;
	signoff: Signoff;
	problems: Problem[];
}

export function checkSignoff(
	store: Store,
	scan: Scan | Error,
	signoff: Signoff,
	requirement: StoredRequirement | undefined,
): SignoffCheck {
	const problems: Problem[] = [];
	const key = signoff.key;
	if (!store.config.signers.some((s) => s.email === signoff.signer.email)) {
		problems.push({
			kind: "signer-not-allowed",
			detail: `${signoff.signer.email} is not a signer in config.json`,
		});
	}
	if (!requirement) problems.push({ kind: "requirement-missing", detail: `No requirement ${key}` });
	else if (requirement.removedAt !== undefined) {
		problems.push({
			kind: "requirement-withdrawn",
			detail: `${key} was withdrawn on ${requirement.removedAt}`,
		});
	} else if (requirement.hash !== signoff.requirement.hash) {
		problems.push({
			kind: "requirement-changed",
			detail: `${key} changed in codebeamer on ${requirement.changedAt}`,
		});
	}
	if (configHash(store.config) !== signoff.configHash) {
		problems.push({ kind: "config-changed", detail: "The source settings in config.json changed" });
	}
	if (scan instanceof Error) {
		problems.push({ kind: "extract-error", detail: scan.message });
		return { key, signoff, problems };
	}
	const chain = chainFor(scan, key);
	for (const e of chain.errors) problems.push({ kind: "extract-error", detail: e });
	const drift = diffRegions(signoff.regions, chain.regions);
	for (const id of drift.changed) problems.push({ kind: "region-changed", detail: id });
	for (const id of drift.added) problems.push({ kind: "region-added", detail: id });
	for (const id of drift.removed) problems.push({ kind: "region-removed", detail: id });
	return { key, signoff, problems };
}

export async function scanOrError(store: Store): Promise<Scan | Error> {
	try {
		return await scanCrates(store.root, store.config);
	} catch (e) {
		return e instanceof Error ? e : new Error(String(e));
	}
}

export async function checkAll(store: Store): Promise<SignoffCheck[]> {
	const signoffs = await store.signoffs();
	if (signoffs.length === 0) return [];
	const scan = await scanOrError(store);
	const out: SignoffCheck[] = [];
	for (const s of signoffs) out.push(checkSignoff(store, scan, s, await store.requirement(s.key)));
	return out;
}
