import { resolve } from "node:path";
import { parseArgs } from "node:util";
import { importRequirements } from "@/store/import";
import { Store } from "@/store/store";
import { type Command, UsageError } from "./types";

export const importCommand: Command = {
	name: "import",
	summary: "Import a ReqIF export, and mark what changed since the last import",
	usage: "reqproof import FILE",
	async run({ cwd, args, out, now }) {
		const { positionals } = parseArgs({ args, options: {}, allowPositionals: true });
		const [file] = positionals;
		if (!file || positionals.length > 1) throw new UsageError("import takes one ReqIF file");
		const store = await Store.open(cwd);
		const result = await importRequirements(store, resolve(cwd, file), now().toISOString());
		if (out.json) {
			out.data({ ok: true, ...result });
			return;
		}
		const line = (label: string, keys: string[]) => {
			if (keys.length > 0) out.print(`${label.padEnd(10)}${keys.join(", ")}`);
		};
		line("added", result.added);
		line("changed", result.changed);
		line("removed", result.removed);
		line("restored", result.restored);
		out.print(`${result.unchanged.length} unchanged`);
	},
};
