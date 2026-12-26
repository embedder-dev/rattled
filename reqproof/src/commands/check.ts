import { parseArgs } from "node:util";
import { recordVerdict } from "@/evidence/verdict";
import { clauseOwners, scanCrates } from "@/gate/chain";
import { clauseNameForKey } from "@/gate/rattle";
import { bazelCrate, rattleName } from "@/rattle/crate";
import { goalsFor, runDev, runVerdict } from "@/rattle/runner";
import { Store } from "@/store/store";
import { type Command, CommandFailed, UsageError } from "./types";

export const checkCommand: Command = {
	name: "check",
	summary:
		"Run Rattle's trial on a requirement's functions and list its open goals; --verdict builds for a verdict",
	usage: "reqproof check KEY [--verdict]   (--verdict also records the result as evidence)",
	async run({ cwd, args, out, host, now }) {
		const { values, positionals } = parseArgs({
			args,
			options: { verdict: { type: "boolean" } },
			allowPositionals: true,
		});
		const [key, ...rest] = positionals;
		if (!key || rest.length > 0) throw new UsageError("check takes one requirement key");
		const store = await Store.open(cwd);
		const requirement = await store.requirement(key);
		if (!requirement) throw new CommandFailed(`No requirement ${key}`);
		const clause = clauseNameForKey(key);
		const scan = await scanCrates(store.root, store.config);
		const owners = clauseOwners(scan, key);
		if (owners.length === 0) {
			throw new CommandFailed(
				`No function has a clause named ${clause}. Run reqproof scaffold ${key}, then write ensures ${clause} { .. }.`,
			);
		}
		const crates = [...new Set(owners.map((o) => o.crate))];
		if (crates.length > 1)
			throw new CommandFailed(`${key}'s clauses are in several crates (${crates.join(", ")})`);
		const crate = await bazelCrate(store.root, crates[0] as string);

		if (values.verdict) {
			const verdict = await runVerdict(host, crate);
			const ok = verdict.exitCode === 0;
			await recordVerdict(store, requirement, scan, crate, verdict, host, now().toISOString());
			if (out.json)
				out.data({ ok, key, crate: crate.path, command: verdict.command, axioms: verdict.axioms ?? null });
			else {
				out.print(`$ ${verdict.command.join(" ")}`);
				if (!ok) out.print(verdict.raw.trimEnd());
				else if (verdict.axioms && verdict.axioms.length > 0)
					out.print(`Proved, with axioms:\n  ${verdict.axioms.join("\n  ")}`);
				else out.print("Proved, with no axioms.");
			}
			if (!ok) throw new CommandFailed(`${crate.name} has no verdict`, 1, out.json);
			return;
		}

		const names = owners.map((o) => rattleName(o.owner));
		const only = names.every((n) => n !== undefined) ? [...new Set(names as string[])] : undefined;
		const run = await runDev(host, crate, only);
		const mine = goalsFor(
			run.output,
			clause,
			owners.map((o) => o.owner),
		);
		const ok = run.exitCode === 0 && run.output.passed && mine.goals.length === 0 && mine.others.length === 0;
		if (out.json) {
			out.data({
				ok,
				key,
				clause,
				crate: crate.path,
				command: run.command,
				exitCode: run.exitCode,
				goals: mine.goals,
				errors: mine.others.map((d) => ({ message: d.message, file: d.file, line: d.line, text: d.text })),
				unrelatedGoals: mine.unrelated,
			});
		} else {
			out.print(`$ ${run.command.join(" ")}`);
			for (const d of mine.others) out.print(`${d.text}\n`);
			for (const g of mine.goals) {
				out.print(`${g.function ?? "?"} (${g.file ?? "?"}${g.line ? `, line ${g.line}` : ""})\n${g.text}\n`);
			}
			if (mine.unrelated > 0)
				out.print(`${mine.unrelated} other open goal(s) in this crate belong to other requirements.`);
			if (ok)
				out.print(`${key}: no open goals. Only a build gives a verdict: reqproof check ${key} --verdict`);
			else if (mine.goals.length === 0 && mine.others.length === 0) out.print(run.raw.trimEnd());
		}
		if (!ok) {
			throw new CommandFailed(
				`${key} has ${mine.goals.length} open goal(s) and ${mine.others.length} error(s)`,
				1,
				out.json,
			);
		}
	},
};
