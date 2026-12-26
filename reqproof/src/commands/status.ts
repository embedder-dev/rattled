import { parseArgs } from "node:util";
import { deriveAll } from "@/state/facts";
import { Store } from "@/store/store";
import { type Command, UsageError } from "./types";

export const statusCommand: Command = {
	name: "status",
	summary: "Show each requirement's state",
	usage: "reqproof status [--all]",
	async run({ cwd, args, out }) {
		const { values, positionals } = parseArgs({
			args,
			options: { all: { type: "boolean" } },
			allowPositionals: true,
		});
		if (positionals.length > 0) throw new UsageError("status takes no arguments");
		const store = await Store.open(cwd);
		const rows = (await deriveAll(store)).filter((r) => values.all || r.derived.state !== "withdrawn");
		if (out.json) {
			out.data({
				requirements: rows.map((r) => ({ key: r.requirement.key, title: r.requirement.title, ...r.derived })),
			});
			return;
		}
		if (rows.length === 0) {
			out.print("No requirements. Run reqproof import FILE.");
			return;
		}
		const keyWidth = Math.max(...rows.map((r) => r.requirement.key.length));
		const stateWidth = Math.max(...rows.map((r) => r.derived.state.length));
		for (const r of rows)
			out.print(
				`${r.requirement.key.padEnd(keyWidth)}  ${r.derived.state.padEnd(stateWidth)}  ${r.requirement.title}`,
			);
	},
};
