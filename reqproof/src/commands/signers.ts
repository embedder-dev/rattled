import { parseArgs } from "node:util";
import { Store } from "@/store/store";
import { type Command, CommandFailed, UsageError } from "./types";

export const signersCommand: Command = {
	name: "signers",
	summary: "List the people who may sign off, or add one (people only, at a terminal)",
	usage: "reqproof signers [add NAME EMAIL]",
	async run({ cwd, args, out, now, host }) {
		const { positionals } = parseArgs({ args, options: {}, allowPositionals: true });
		const store = await Store.open(cwd);
		if (positionals.length === 0) {
			if (out.json) out.data({ signers: store.config.signers });
			else if (store.config.signers.length === 0)
				out.print("No signers yet. A person runs reqproof signers add.");
			else for (const s of store.config.signers) out.print(`${s.name} <${s.email}>`);
			return;
		}
		const [verb, name, email, ...rest] = positionals;
		if (verb !== "add" || !name || !email || rest.length > 0)
			throw new UsageError("signers add takes a name and an email");
		if (!host.interactive()) {
			throw new CommandFailed("Only a person at a terminal can add a signer. Agents and CI can't.");
		}
		if (store.config.signers.some((s) => s.email === email))
			throw new CommandFailed(`${email} is already a signer`);
		const answer = await host.ask(`Add ${name} <${email}> as a signer? Type yes: `);
		if (answer.trim() !== "yes") throw new CommandFailed("Not added");
		const signer = { name, email };
		await store.writeConfig({ ...store.config, signers: [...store.config.signers, signer] });
		await store.record({ event: "signer-added", at: now().toISOString(), signer });
		if (out.json) out.data({ ok: true, signers: store.config.signers });
		else out.print(`Added ${name} <${email}>`);
	},
};
