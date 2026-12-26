import { createHash } from "node:crypto";
import { strToU8, zipSync } from "fflate";
import type { SignoffCheck } from "@/gate/verify";
import type { StoredRequirement, Triage } from "@/schemas/store";
import type { Store } from "@/store/store";
import { readEvidenceFile } from "./records";
import type { EvidenceStatus } from "./status";

const fixedTime = new Date("2000-01-01T00:00:00Z");

export interface Bundle {
	name: string;
	bytes: Uint8Array;
	sha256: string;
}

function readme(s: EvidenceStatus, r: StoredRequirement): string {
	const record = s.record;
	const claim =
		record?.kind === "proof"
			? "rests on Rattle's verdict for the target named, under the axioms listed"
			: "rests on a test run, not on a proof";
	return [
		`Evidence for ${r.key}: ${r.title}`,
		"",
		`Status: ${s.status}. ${s.reason}.`,
		`This status ${claim}, and on a person's sign-off that the contract and spec state the requirement.`,
		"",
		"evidence.json  the requirement, its triage, the sign-off with the hash of each region it binds, and the run's record",
		"files/         the run's own output, as recorded (each file's SHA-256 is in evidence.json)",
		"",
	].join("\n");
}

/** A ZIP of everything a reviewer needs to check one requirement's status. Same inputs, same bytes. */
export async function evidenceBundle(
	store: Store,
	status: EvidenceStatus,
	requirement: StoredRequirement,
	triage: Triage | undefined,
	check: SignoffCheck | undefined,
	gitHead: string | undefined,
): Promise<Bundle> {
	const files: Record<string, Uint8Array> = {};
	const record = status.record;
	for (const f of record?.files ?? [])
		files[`files/${f.name}`] = await readEvidenceFile(store, status.key, f.name);
	const manifest = {
		key: status.key,
		status: status.status,
		reason: status.reason,
		writeBack: status.values,
		requirement,
		triage: triage ?? null,
		signoff: check?.signoff ?? null,
		record: record ?? null,
		repository: { gitHead: gitHead ?? null },
	};
	files["evidence.json"] = strToU8(`${JSON.stringify(manifest, null, 2)}\n`);
	files["README.txt"] = strToU8(readme(status, requirement));
	const bytes = zipSync(files, { level: 6, mtime: fixedTime });
	return {
		name: `${status.key}-evidence.zip`,
		bytes,
		sha256: `sha256:${createHash("sha256").update(bytes).digest("hex")}`,
	};
}
