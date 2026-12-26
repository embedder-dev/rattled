import { parseArgs } from "node:util";
import { checkAll } from "@/gate/verify";
import { Store } from "@/store/store";
import { type Command, CommandFailed, UsageError } from "./types";

export const verifyCommand: Command = {
	name: "verify",
	summary: "Check that every signed contract and spec is still as it was signed",
	usage: "reqproof verify [KEY...]",
	async run({ cwd, args, out }) {
		const { positionals } = parseArgs({ args, options: {}, allowPositionals: true });
		const store = await Store.open(cwd);
		const all = await checkAll(store);
		const unknown = positionals.filter((k) => !all.some((c) => c.key === k));
		if (unknown.length > 0) throw new UsageError(`No sign-off for ${unknown.join(", ")}`);
		const checks = positionals.length > 0 ? all.filter((c) => positionals.includes(c.key)) : all;
		const failed = checks.filter((c) => c.problems.length > 0);
		if (out.json) {
			out.data({
				ok: failed.length === 0,
				signoffs: checks.map((c) => ({ key: c.key, ok: c.problems.length === 0, problems: c.problems })),
			});
		} else {
			for (const c of checks) {
				out.print(`${c.key}  ${c.problems.length === 0 ? "ok" : "REVOKED"}`);
				for (const p of c.problems) out.print(`  ${p.kind}: ${p.detail}`);
			}
			if (checks.length === 0) out.print("No sign-offs yet.");
		}
		if (failed.length > 0) {
			throw new CommandFailed(
				`${failed.length} sign-off(s) no longer match: ${failed.map((c) => c.key).join(", ")}`,
				1,
				out.json,
			);
		}
	},
};
