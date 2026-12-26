import { parseArgs } from "node:util";
import { chainFor, chainHash, configHash, scanCrates } from "@/gate/chain";
import { deriveOne } from "@/state/facts";
import { Store } from "@/store/store";
import { type Command, CommandFailed, UsageError } from "./types";

export const signoffCommand: Command = {
	name: "signoff",
	summary: "Sign off a requirement's contract and spec (people only, at a terminal)",
	usage: "reqproof signoff KEY",
	async run({ cwd, args, out, now, host }) {
		const { positionals } = parseArgs({ args, options: {}, allowPositionals: true });
		const [key, ...rest] = positionals;
		if (!key || rest.length > 0) throw new UsageError("signoff takes one requirement key");
		if (!host.interactive()) {
			throw new CommandFailed(
				"Only a person at a terminal can sign off. Agents and CI can't, and this refuses without a TTY or with CI or CLAUDECODE set.",
			);
		}
		const store = await Store.open(cwd);
		const identity = await host.gitIdentity(store.root);
		const signer = store.config.signers.find((s) => s.email === identity?.email);
		if (!signer) {
			throw new CommandFailed(
				`git's user.email (${identity?.email ?? "unset"}) is not a signer. A signer runs reqproof signers add first.`,
			);
		}
		const row = await deriveOne(store, key);
		if (!row) throw new CommandFailed(`No requirement ${key}`);
		const triage = await store.triage(key);
		const { requirement } = row;
		if (requirement.removedAt !== undefined) throw new CommandFailed(`${key} was withdrawn`);
		if (triage?.class !== "provable-now" || triage.requirementHash !== requirement.hash) {
			throw new CommandFailed(
				`${key} is ${row.derived.state}. Only a requirement triaged as provable now can be signed.`,
			);
		}
		const chain = chainFor(await scanCrates(store.root, store.config), key);
		if (chain.errors.length > 0)
			throw new CommandFailed(`Can't sign ${key}:\n  ${chain.errors.join("\n  ")}`);

		out.print(`${requirement.key}  ${requirement.title}\n\n${requirement.text}\n`);
		out.print(`Signing these ${Object.keys(chain.regions).length} regions of the contract and spec:\n`);
		for (const [id, text] of Object.entries(chain.texts)) {
			const body = text.length > 2000 ? `${text.slice(0, 2000)}\n…` : text;
			out.print(`── ${id}\n${body}\n`);
		}
		const answer = await host.ask(`Type ${key} to sign as ${signer.name} <${signer.email}>: `);
		if (answer.trim() !== key) throw new CommandFailed("Not signed");

		const at = now().toISOString();
		const record = {
			key,
			clause: chain.clause,
			signer,
			at,
			requirement: {
				identifier: requirement.identifier,
				hash: requirement.hash,
				lastChange: requirement.lastChange,
			},
			configHash: configHash(store.config),
			regions: chain.regions,
			gitHead: await host.gitHead(store.root),
		};
		await store.writeSignoff(record);
		await store.record({
			event: "signoff",
			at,
			key,
			signer,
			requirementHash: requirement.hash,
			chainHash: chainHash(chain.regions),
		});
		if (out.json) out.data({ ok: true, signoff: record });
		else out.print(`Signed ${key}. Commit .reqproof/ with the contract.`);
	},
};
