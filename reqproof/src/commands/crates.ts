import { existsSync } from "node:fs";
import { join, relative, resolve, sep } from "node:path";
import { parseArgs } from "node:util";
import { Store } from "@/store/store";
import { type Command, CommandFailed, UsageError } from "./types";

export const cratesCommand: Command = {
	name: "crates",
	summary: "List the Rattle crates whose contracts the gate protects, or add one",
	usage: "reqproof crates [add PATH]",
	async run({ cwd, args, out }) {
		const { positionals } = parseArgs({ args, options: {}, allowPositionals: true });
		const store = await Store.open(cwd);
		if (positionals.length > 0) {
			const [verb, path, ...rest] = positionals;
			if (verb !== "add" || !path || rest.length > 0) throw new UsageError("crates add takes one folder");
			const absolute = resolve(cwd, path);
			const crate = relative(store.root, absolute).split(sep).join("/");
			if (crate.startsWith("..") || crate === "")
				throw new CommandFailed(`${path} is not inside ${store.root}`);
			if (!existsSync(join(absolute, "BUILD.bazel")) && !existsSync(join(absolute, "BUILD"))) {
				throw new CommandFailed(`${crate} has no BUILD.bazel, so it isn't a crate`);
			}
			if (!store.config.crates.includes(crate)) {
				await store.writeConfig({ ...store.config, crates: [...store.config.crates, crate].sort() });
			}
		}
		if (out.json) out.data({ crates: store.config.crates });
		else for (const c of store.config.crates) out.print(c);
	},
};
