import { parseArgs } from "node:util";
import { clauseOwners, scanCrates } from "@/gate/chain";
import { clauseNameForKey } from "@/gate/rattle";
import { deriveAll, type Row } from "@/state/facts";
import { Store } from "@/store/store";
import { type Command, UsageError } from "./types";

export interface NextStep {
	key: string;
	state: string;
	action: "triage" | "redraft" | "scaffold" | "request-signoff" | "prove";
	who: "agent" | "person";
	command: string | undefined;
	why: string;
}

const order: Record<NextStep["action"], number> = {
	redraft: 0,
	triage: 1,
	prove: 2,
	scaffold: 3,
	"request-signoff": 4,
};

function stepFor(row: Row, hasClause: boolean): NextStep | undefined {
	const key = row.requirement.key;
	const base = { key, state: row.derived.state };
	switch (row.derived.state) {
		case "untriaged":
		case "stale":
			return {
				...base,
				action: "triage",
				who: "agent",
				command: `reqproof triage set ${key} --class .. --rationale ..`,
				why: row.derived.reason,
			};
		case "signoff-revoked": {
			const changed = row.check?.problems.some((p) => p.kind === "requirement-changed");
			return changed && row.derived.next?.startsWith("reqproof triage")
				? {
						...base,
						action: "triage",
						who: "agent",
						command: `reqproof triage set ${key} --class .. --rationale ..`,
						why: row.derived.reason,
					}
				: {
						...base,
						action: "redraft",
						who: "agent",
						command: `reqproof show ${key}`,
						why: `${row.derived.reason}. Redraft the contract, then ask a person to sign it again.`,
					};
		}
		case "drafting":
			return hasClause
				? {
						...base,
						action: "request-signoff",
						who: "person",
						command: `reqproof signoff ${key}`,
						why: `${key} has its clause ${clauseNameForKey(key)}. A person reviews the contract and spec and signs them.`,
					}
				: {
						...base,
						action: "scaffold",
						who: "agent",
						command: `reqproof scaffold ${key}`,
						why: `No function has a clause named ${clauseNameForKey(key)} yet`,
					};
		case "signed":
			return {
				...base,
				action: "prove",
				who: "agent",
				command: `reqproof check ${key}`,
				why: "Signed. Prove it: edit proofs/ until check has no open goals, then check --verdict.",
			};
		default:
			return undefined;
	}
}

export const nextCommand: Command = {
	name: "next",
	summary: "Name the next thing to do, and which requirement it's for",
	usage: "reqproof next [--all]",
	async run({ cwd, args, out }) {
		const { values, positionals } = parseArgs({
			args,
			options: { all: { type: "boolean" } },
			allowPositionals: true,
		});
		if (positionals.length > 0) throw new UsageError("next takes no arguments");
		const store = await Store.open(cwd);
		const rows = await deriveAll(store);
		let scan: Awaited<ReturnType<typeof scanCrates>> | undefined;
		try {
			scan = await scanCrates(store.root, store.config);
		} catch {
			scan = undefined;
		}
		const steps = rows
			.map((r) => stepFor(r, scan ? clauseOwners(scan, r.requirement.key).length > 0 : false))
			.filter((s): s is NextStep => s !== undefined)
			.sort((a, b) => order[a.action] - order[b.action]);
		const shown = values.all ? steps : steps.slice(0, 1);
		if (out.json) {
			out.data({ steps: shown });
			return;
		}
		if (shown.length === 0) {
			out.print("Nothing to do: every requirement is waiting on its owner, out of scope for proof, or done.");
			return;
		}
		for (const s of shown) {
			out.print(`${s.key} (${s.state}): ${s.action}${s.who === "person" ? ", by a person" : ""}`);
			out.print(`  ${s.why}`);
			if (s.command) out.print(`  ${s.command}`);
		}
	},
};
