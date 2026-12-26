import { parseArgs } from "node:util";
import { chainFor, scanCrates } from "@/gate/chain";
import { deriveOne } from "@/state/facts";
import { Store } from "@/store/store";
import { type Command, CommandFailed, UsageError } from "./types";

export const showCommand: Command = {
	name: "show",
	summary: "Show one requirement: its text, fields, triage, state and history",
	usage: "reqproof show KEY [--contract-only]",
	async run({ cwd, args, out }) {
		const { values, positionals } = parseArgs({
			args,
			options: { "contract-only": { type: "boolean" } },
			allowPositionals: true,
		});
		const [key] = positionals;
		if (!key || positionals.length > 1) throw new UsageError("show takes one requirement key");
		const store = await Store.open(cwd);
		if (values["contract-only"]) {
			if (!(await store.requirement(key))) throw new CommandFailed(`No requirement ${key}`);
			const chain = chainFor(await scanCrates(store.root, store.config), key);
			if (Object.keys(chain.texts).length === 0) throw new CommandFailed(chain.errors.join("\n"));
			const regions = Object.entries(chain.texts).map(([id, text]) => ({
				id,
				text: withoutComments(id, text),
			}));
			if (out.json) out.data({ key, clause: chain.clause, regions, errors: chain.errors });
			else for (const r of regions) out.print(`── ${r.id}\n${r.text}\n`);
			return;
		}
		const row = await deriveOne(store, key);
		if (!row) throw new CommandFailed(`No requirement ${key}`);
		const { requirement, derived, check } = row;
		const triage = await store.triage(key);
		const history = (await store.history()).filter((e) =>
			e.event === "import"
				? [e.added, e.changed, e.removed, e.restored].some((keys) => keys.includes(key))
				: "key" in e && e.key === key,
		);
		if (out.json) {
			out.data({
				requirement,
				triage: triage ?? null,
				signoff: check?.signoff ?? null,
				problems: check?.problems ?? [],
				...derived,
				history,
			});
			return;
		}
		out.print(`${requirement.key}  ${requirement.title}`);
		out.print(
			`${requirement.type}, ${requirement.identifier}${requirement.lastChange ? `, changed ${requirement.lastChange}` : ""}`,
		);
		out.print("");
		out.print(requirement.text);
		out.print("");
		out.print(`State: ${derived.state}. ${derived.reason}.`);
		if (triage) {
			out.print(`Triage: ${triage.class}, ${triage.at}. ${triage.rationale}`);
			for (const q of triage.questions) out.print(`  ? ${q}`);
		}
		if (check) {
			out.print(`Signed: ${check.signoff.signer.name} <${check.signoff.signer.email}>, ${check.signoff.at}`);
			for (const p of check.problems) out.print(`  ! ${p.kind}: ${p.detail}`);
		}
		if (derived.next) out.print(`Next: ${derived.next}`);
	},
};

/** Comments can carry the requirement's own words (scaffold writes them into the spec), which a back-translation mustn't see. */
export function withoutComments(id: string, text: string): string {
	const path = id.split("#")[0] ?? id;
	if (!/\.(antt|rt)$/.test(path)) return text;
	let out = text.replace(/\{-[\s\S]*?-\}/g, "").replace(/--.*$/gm, "");
	if (path.endsWith(".rt")) out = out.replace(/\/\/.*$/gm, "");
	return out
		.split("\n")
		.map((l) => l.trimEnd())
		.join("\n")
		.replace(/\n{3,}/g, "\n\n")
		.trim();
}
