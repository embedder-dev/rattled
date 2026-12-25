import type { Problem } from "@/gate/verify";
import type { Signoff, StoredRequirement, Triage } from "@/schemas/store";

export const requirementStates = [
	"untriaged",
	"stale",
	"needs-clarification",
	"needs-chip-model",
	"verified-other-way",
	"drafting",
	"signed",
	"signoff-revoked",
	"withdrawn",
] as const;
export type RequirementState = (typeof requirementStates)[number];

export interface DerivedState {
	state: RequirementState;
	reason: string;
	next: string | undefined;
}

export interface Facts {
	requirement: StoredRequirement;
	triage: Triage | undefined;
	signoff?: { record: Signoff; problems: Problem[] } | undefined;
}

export function deriveState({ requirement, triage, signoff }: Facts): DerivedState {
	const key = requirement.key;
	if (requirement.removedAt !== undefined) {
		return { state: "withdrawn", reason: `Not in the import of ${requirement.removedAt}`, next: undefined };
	}
	if (!triage) {
		return { state: "untriaged", reason: "Imported, not yet triaged", next: `reqproof triage set ${key}` };
	}
	const triageCurrent = triage.requirementHash === requirement.hash;
	if (signoff && signoff.problems.length > 0) {
		const first = signoff.problems[0];
		return {
			state: "signoff-revoked",
			reason: `Signed by ${signoff.record.signer.name} on ${signoff.record.at}, but ${first?.kind}: ${first?.detail}${signoff.problems.length > 1 ? ` (and ${signoff.problems.length - 1} more)` : ""}`,
			next: triageCurrent
				? `redraft, then a human runs reqproof signoff ${key}`
				: `reqproof triage set ${key}`,
		};
	}
	if (!triageCurrent) {
		return {
			state: "stale",
			reason: `The requirement changed on ${requirement.changedAt}, after its triage on ${triage.at}`,
			next: `reqproof triage set ${key}`,
		};
	}
	switch (triage.class) {
		case "needs-clarification":
			return {
				state: "needs-clarification",
				reason: `${triage.questions.length} open question(s) for its owner`,
				next: undefined,
			};
		case "needs-chip-model":
			return { state: "needs-chip-model", reason: triage.rationale, next: undefined };
		case "verified-other-way":
			return { state: "verified-other-way", reason: triage.rationale, next: undefined };
		case "provable-now":
			if (signoff) {
				return {
					state: "signed",
					reason: `Signed by ${signoff.record.signer.name} on ${signoff.record.at}`,
					next: undefined,
				};
			}
			return { state: "drafting", reason: "Triaged as provable now", next: `reqproof show ${key}` };
	}
}
