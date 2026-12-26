import { createHash } from "node:crypto";
import { existsSync, statSync } from "node:fs";
import { readFile } from "node:fs/promises";
import { join } from "node:path";
import { chainFor, chainHash, type Scan } from "@/gate/chain";
import type { Host } from "@/host";
import type { BazelCrate } from "@/rattle/crate";
import type { VerdictRun } from "@/rattle/runner";
import type { EvidenceRecord } from "@/schemas/evidence";
import type { StoredRequirement } from "@/schemas/store";
import type { Store } from "@/store/store";
import { version } from "@/version";
import { recordEvidence } from "./records";

/** The targets a crate names in `#![targets(..)]`, which is what its verdict holds for. */
export function crateTargets(scan: Scan, crate: string): string {
	const targets = new Set<string>();
	for (const f of scan.files.values()) {
		if (f.crate !== crate || f.kind !== "rattle") continue;
		for (const m of f.text.matchAll(/#!\[\s*targets\s*\(([^)]*)\)\s*\]/g)) {
			for (const t of (m[1] ?? "").matchAll(/"([^"]+)"/g)) targets.add(t[1] as string);
		}
	}
	return targets.size > 0 ? [...targets].sort().join(", ") : "the build host (no #![targets])";
}

async function fileHash(path: string): Promise<string | undefined> {
	if (!existsSync(path) || !statSync(path).isFile()) return undefined;
	return `sha256:${createHash("sha256")
		.update(await readFile(path))
		.digest("hex")}`;
}

/** Records a full build's result as evidence for `requirement`, bound to the chain as it was scanned. */
export async function recordVerdict(
	store: Store,
	requirement: StoredRequirement,
	scan: Scan,
	crate: BazelCrate,
	run: VerdictRun,
	host: Host,
	at: string,
): Promise<EvidenceRecord> {
	const passed = run.exitCode === 0;
	const gitHead = await host.gitHead(store.root);
	return recordEvidence(store, requirement.key, {
		kind: "proof",
		result: passed ? "passed" : "failed",
		at,
		target: crateTargets(scan, crate.path),
		label: `//${crate.package}:${crate.name}`,
		artifactSha256: passed
			? await fileHash(join(crate.workspace, "bazel-bin", crate.package, crate.name))
			: undefined,
		axioms: run.axioms ?? [],
		notes: [],
		toolVersions: { reqproof: version, ...(gitHead ? { rattled: gitHead.slice(0, 12) } : {}) },
		gitHead,
		requirementHash: requirement.hash,
		chainHash: chainHash(chainFor(scan, requirement.key).regions),
		files: [{ name: "verdict.log", content: `$ ${run.command.join(" ")}\n${run.raw}` }],
	});
}
