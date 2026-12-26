import { checkAll, type SignoffCheck } from "@/gate/verify";
import type { StoredRequirement } from "@/schemas/store";
import type { Store } from "@/store/store";
import { type DerivedState, deriveState } from "./derive";

export interface Row {
	requirement: StoredRequirement;
	derived: DerivedState;
	check: SignoffCheck | undefined;
}

export async function deriveAll(store: Store): Promise<Row[]> {
	const checks = new Map((await checkAll(store)).map((c) => [c.key, c]));
	const rows: Row[] = [];
	for (const requirement of await store.requirements()) {
		const check = checks.get(requirement.key);
		const triage = await store.triage(requirement.key);
		const signoff = check ? { record: check.signoff, problems: check.problems } : undefined;
		rows.push({ requirement, check, derived: deriveState({ requirement, triage, signoff }) });
	}
	return rows;
}

export async function deriveOne(store: Store, key: string): Promise<Row | undefined> {
	return (await deriveAll(store)).find((r) => r.requirement.key === key);
}
