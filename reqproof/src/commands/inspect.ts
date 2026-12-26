import { resolve } from "node:path";
import { parseArgs } from "node:util";
import { readReqifContainer } from "@/reqif/archive";
import { parseReqif } from "@/reqif/model";
import { defaultExtractOptions, extractRequirements } from "@/reqif/requirements";
import { type Command, UsageError } from "./types";

export const inspectCommand: Command = {
	name: "inspect",
	summary: "List the requirements in a ReqIF file without importing it",
	usage: "reqproof inspect FILE [--key ATTRIBUTE] [--key-pattern REGEX] [--json]",
	async run({ cwd, args, out }) {
		const { values, positionals } = parseArgs({
			args,
			options: { key: { type: "string" }, "key-pattern": { type: "string" } },
			allowPositionals: true,
		});
		const [file] = positionals;
		if (!file || positionals.length > 1) throw new UsageError("inspect takes one ReqIF file");
		const container = await readReqifContainer(resolve(cwd, file));
		const options = {
			...defaultExtractOptions,
			keyAttribute: values.key ?? defaultExtractOptions.keyAttribute,
			keyPattern: values["key-pattern"],
		};
		const documents = container.documents.map((d) => {
			const model = parseReqif(d.text);
			const type = [...model.specObjectTypes.values()].map((t) => ({
				name: t.longName,
				attributes: [...t.attributes.values()].map((a) => ({
					name: a.longName,
					kind: a.kind,
					editable: a.editable,
				})),
			}));
			return {
				name: d.name,
				header: model.header,
				types: type,
				requirements: extractRequirements(model, options),
			};
		});
		if (out.json) {
			out.data({ file, documents });
			return;
		}
		for (const d of documents) {
			out.print(
				`${d.name}: ${d.header.title ?? "(untitled)"} from ${d.header.sourceToolId ?? "an unknown tool"}`,
			);
			for (const t of d.types) {
				out.print(`  type ${t.name}: ${t.attributes.map((a) => `${a.name} (${a.kind})`).join(", ")}`);
			}
			for (const r of d.requirements) out.print(`  ${r.key}  ${r.hash.slice(7, 19)}  ${r.title}`);
		}
	},
};
