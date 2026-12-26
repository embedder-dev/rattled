import { parseArgs } from "node:util";
import { compileKeyPattern } from "@/reqif/requirements";
import { Store } from "@/store/store";
import { type Command, UsageError } from "./types";

export const initCommand: Command = {
	name: "init",
	summary: "Create .reqproof/ in this folder",
	usage: "reqproof init [--key ATTRIBUTE] [--key-pattern REGEX]",
	async run({ cwd, args, out }) {
		const { values, positionals } = parseArgs({
			args,
			options: { key: { type: "string" }, "key-pattern": { type: "string" } },
			allowPositionals: true,
		});
		if (positionals.length > 0) throw new UsageError("init takes no arguments");
		compileKeyPattern(values["key-pattern"]);
		const store = await Store.init(cwd, {
			...(values.key ? { keyAttribute: values.key } : {}),
			...(values["key-pattern"] ? { keyPattern: values["key-pattern"] } : {}),
		});
		if (out.json) out.data({ ok: true, dir: store.dir, config: store.config });
		else out.print(`Created ${store.dir}. Requirements are keyed by "${store.config.source.keyAttribute}".`);
	},
};
