import { existsSync } from "node:fs";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { parseArgs } from "node:util";
import { clauseNameForKey } from "@/gate/rattle";
import { addToLib, specFile, specModuleName } from "@/rattle/scaffold";
import { Store } from "@/store/store";
import { type Command, CommandFailed, UsageError } from "./types";

export const scaffoldCommand: Command = {
	name: "scaffold",
	summary: "Write a requirement's spec module and print its named clause to paste",
	usage: "reqproof scaffold KEY [--crate PATH]",
	async run({ cwd, args, out }) {
		const { values, positionals } = parseArgs({
			args,
			options: { crate: { type: "string" } },
			allowPositionals: true,
		});
		const [key, ...rest] = positionals;
		if (!key || rest.length > 0) throw new UsageError("scaffold takes one requirement key");
		const store = await Store.open(cwd);
		const requirement = await store.requirement(key);
		if (!requirement) throw new CommandFailed(`No requirement ${key}`);
		const crates = store.config.crates;
		const crate = values.crate?.replace(/\/+$/, "") ?? (crates.length === 1 ? crates[0] : undefined);
		if (!crate)
			throw new UsageError(
				crates.length === 0 ? "Add a crate first: reqproof crates add PATH" : "Name the crate with --crate",
			);
		if (!crates.includes(crate))
			throw new CommandFailed(`${crate} isn't one of reqproof's crates. Run reqproof crates add ${crate}.`);

		const signed = (await store.signoffs()).filter((s) =>
			Object.keys(s.regions).some((id) => id.startsWith(`${crate}/`)),
		);
		if (signed.length > 0) {
			throw new CommandFailed(
				`A new file in ${crate}/specs/ would revoke the sign-off of ${signed.map((s) => s.key).join(", ")}, since a sign-off binds all of a crate's specs. Put ${key} in its own crate, or ask the signer.`,
			);
		}
		const module = specModuleName(key);
		const path = join(store.root, crate, "specs", `${module}.antt`);
		if (existsSync(path)) throw new CommandFailed(`${crate}/specs/${module}.antt already exists`);
		await mkdir(join(store.root, crate, "specs"), { recursive: true });
		await writeFile(path, specFile(requirement));
		const libPath = join(store.root, crate, "specs", "Lib.antt");
		const lib = existsSync(libPath) ? await readFile(libPath, "utf8") : "";
		await writeFile(libPath, addToLib(lib, module));

		const clause = clauseNameForKey(key);
		const stub = `ensures ${clause} { specs.${clause}_holds .. ≡ true }`;
		if (out.json)
			out.data({
				ok: true,
				key,
				clause,
				spec: `${crate}/specs/${module}.antt`,
				lib: `${crate}/specs/Lib.antt`,
				stub,
			});
		else {
			out.print(`Wrote ${crate}/specs/${module}.antt and exported it from ${crate}/specs/Lib.antt.`);
			out.print(`Give the function that meets ${key} this clause, in the spec's terms:\n\n    ${stub}\n`);
			out.print(`Then run reqproof check ${key}.`);
		}
	},
};
