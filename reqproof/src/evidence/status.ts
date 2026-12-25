import { chainHash } from "@/gate/chain";
import type { ownedAttributes } from "@/reqif/requirements";
import type { EvidenceRecord, VerificationStatus } from "@/schemas/evidence";
import type { Triage } from "@/schemas/store";
import type { Row } from "@/state/facts";

export type OwnedAttribute = (typeof ownedAttributes)[number];
export type WriteBackValues = Record<OwnedAttribute, string>;

export interface EvidenceStatus {
	key: string;
	status: VerificationStatus;
	reason: string;
	record: EvidenceRecord | undefined;
	values: WriteBackValues;
}

function newest(records: EvidenceRecord[]): EvidenceRecord | undefined {
	return [...records].sort((a, b) => (a.at < b.at ? 1 : a.at > b.at ? -1 : 0))[0];
}

/** The record that counts: the newest proof that ran on the signed chain, else the newest passing test. */
function current(
	records: EvidenceRecord[],
	requirementHash: string,
	chain: string,
): EvidenceRecord | undefined {
	const onChain = records.filter((r) => r.requirementHash === requirementHash && r.chainHash === chain);
	return (
		newest(onChain.filter((r) => r.kind === "proof")) ?? newest(onChain.filter((r) => r.result === "passed"))
	);
}

function statusOf(record: EvidenceRecord | undefined): VerificationStatus {
	if (!record) return "Reviewed";
	if (record.result === "failed") return "Proof failed";
	if (record.kind === "test") return "Tested";
	return record.axioms.length === 0 ? "Proved" : "Proved with axioms";
}

export function verdictId(record: EvidenceRecord): string {
	return record.artifactSha256
		? `${record.label}@${record.artifactSha256.replace(/^sha256:/, "").slice(0, 16)}`
		: record.label;
}

export function evidenceStatus(
	row: Row,
	triage: Triage | undefined,
	records: EvidenceRecord[],
	evidenceUrl: string | undefined,
): EvidenceStatus {
	const { requirement, derived, check } = row;
	const values: WriteBackValues = {
		VerificationStatus: "Not verified",
		VerdictId: "",
		Axioms: "",
		Target: "",
		ToolVersions: "",
		LastVerified: "",
		SpecSignedBy: "",
		SpecSignedAt: "",
		TriageClass: triage?.class ?? "",
		OpenQuestions: triage?.questions.join("\n") ?? "",
		EvidenceURL: "",
	};
	const done = (status: VerificationStatus, reason: string, record?: EvidenceRecord): EvidenceStatus => {
		values.VerificationStatus = status;
		return { key: requirement.key, status, reason, record, values };
	};
	switch (derived.state) {
		case "signoff-revoked":
			return done("Sign-off revoked", derived.reason);
		case "stale":
			return done("Changed since triage", derived.reason);
		case "signed":
			break;
		default:
			return done("Not verified", derived.reason);
	}
	const signoff = check?.signoff;
	if (!signoff) return done("Not verified", derived.reason);
	values.SpecSignedBy = `${signoff.signer.name} <${signoff.signer.email}>`;
	values.SpecSignedAt = signoff.at;
	const record = current(records, requirement.hash, chainHash(signoff.regions));
	const status = statusOf(record);
	if (!record) return done(status, "The contract and spec are signed, with no verdict on them yet");
	values.VerdictId = verdictId(record);
	values.Axioms = record.axioms.length === 0 ? "none" : record.axioms.join("\n");
	values.Target = record.target;
	values.ToolVersions = Object.entries(record.toolVersions)
		.sort(([a], [b]) => (a < b ? -1 : 1))
		.map(([tool, v]) => `${tool} ${v}`)
		.join(", ");
	values.LastVerified = record.at;
	values.EvidenceURL = evidenceUrl ?? "";
	const what = record.kind === "proof" ? "verdict" : "test run";
	return done(status, `${what} ${record.result} on ${record.target}, ${record.at}`, record);
}
