import { readdir } from "node:fs/promises";
import { extname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { exportEvidence, statuses } from "@/evidence/export";
import { Store } from "@/store/store";
import { type Command, CommandFailed, UsageError } from "./types";

export const exportCommand: Command = {
	name: "export",
	summary: "Write evidence back onto the last import, as ReqIF for codebeamer to re-import",
	usage: "reqproof export [--out FILE] [--bundles DIR [--evidence-url TEMPLATE]]",
	async run({ cwd, args, out, now, host }) {
		const { values, positionals } = parseArgs({
			args,
			options: {
				out: { type: "string" },
				bundles: { type: "string" },
				"evidence-url": { type: "string" },
			},
			allowPositionals: true,
		});
		if (positionals.length > 0) throw new UsageError("export takes no positional arguments");
		if (values["evidence-url"] && !values.bundles) {
			throw new UsageError("--evidence-url names where the bundles go, so it needs --bundles");
		}
		const store = await Store.open(cwd);
		const [source] = await readdir(join(store.dir, "source")).catch(() => []);
		if (!source) throw new CommandFailed("Nothing to export onto. Run reqproof import FILE first.");
		const ext = extname(source);
		const file = resolve(cwd, values.out ?? `reqproof-export${ext}`);
		if (extname(file).toLowerCase() !== ext.toLowerCase()) {
			throw new UsageError(`The last import was a ${ext} file, so the export is one too`);
		}
		const result = await exportEvidence(store, {
			out: file,
			bundles: values.bundles ? resolve(cwd, values.bundles) : undefined,
			evidenceUrl: values["evidence-url"],
			now: now().toISOString(),
			host,
		});
		if (out.json) {
			out.data({ ok: true, ...result });
			return;
		}
		const width = Math.max(0, ...result.requirements.map((r) => r.key.length));
		for (const r of result.requirements) out.print(`${r.key.padEnd(width)}  ${r.status}`);
		out.print(
			`Wrote ${file}: ${result.changed.length} item(s) updated${result.definitionsAdded.length > 0 ? `, ${result.definitionsAdded.length} new attribute definition(s)` : ""}.`,
		);
	},
};

export const evidenceCommand: Command = {
	name: "evidence",
	summary: "Show what export would write back for each requirement, and why",
	usage: "reqproof evidence [KEY]",
	async run({ cwd, args, out }) {
		const { positionals } = parseArgs({ args, options: {}, allowPositionals: true });
		if (positionals.length > 1) throw new UsageError("evidence takes at most one requirement key");
		const [key] = positionals;
		const store = await Store.open(cwd);
		const all = (await statuses(store)).filter((s) => !key || s.key === key);
		if (key && all.length === 0) throw new CommandFailed(`No requirement ${key}`);
		if (out.json) {
			out.data({
				requirements: all.map((s) => ({
					key: s.key,
					status: s.status,
					reason: s.reason,
					record: s.record ?? null,
					writeBack: s.values,
				})),
			});
			return;
		}
		for (const s of all) {
			out.print(`${s.key}  ${s.status}. ${s.reason}.`);
			if (!key) continue;
			for (const [name, value] of Object.entries(s.values)) {
				if (value !== "") out.print(`  ${name.padEnd(18)} ${value.replaceAll("\n", "; ")}`);
			}
		}
	},
};
