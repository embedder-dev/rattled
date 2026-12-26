import { parseArgs } from "node:util";
import { triageClasses, triageClassSchema } from "@/schemas/store";
import { deriveOne } from "@/state/facts";
import { Store } from "@/store/store";
import { type Command, CommandFailed, UsageError } from "./types";

export const triageCommand: Command = {
	name: "triage",
	summary: "Record a requirement's triage class and why",
	usage: `reqproof triage set KEY --class ${triageClasses.join("|")} --rationale TEXT [--question TEXT]...`,
	async run({ cwd, args, out, now }) {
		const { values, positionals } = parseArgs({
			args,
			options: {
				class: { type: "string" },
				rationale: { type: "string" },
				question: { type: "string", multiple: true },
			},
			allowPositionals: true,
		});
		const [verb, key, ...rest] = positionals;
		if (verb !== "set" || !key || rest.length > 0)
			throw new UsageError("triage set takes one requirement key");
		const parsedClass = triageClassSchema.safeParse(values.class);
		if (!parsedClass.success) throw new UsageError(`--class must be one of ${triageClasses.join(", ")}`);
		const rationale = values.rationale?.trim();
		if (!rationale) throw new UsageError("--rationale is required");
		const questions = (values.question ?? []).map((q) => q.trim()).filter((q) => q !== "");
		if (parsedClass.data === "needs-clarification" && questions.length === 0) {
			throw new UsageError("needs-clarification takes at least one --question for the requirement's owner");
		}
		if (parsedClass.data !== "needs-clarification" && questions.length > 0) {
			throw new UsageError("--question goes only with --class needs-clarification");
		}

		const store = await Store.open(cwd);
		const requirement = await store.requirement(key);
		if (!requirement) throw new CommandFailed(`No requirement ${key}`);
		if (requirement.removedAt !== undefined)
			throw new CommandFailed(`${key} was withdrawn on ${requirement.removedAt}`);
		const at = now().toISOString();
		const triage = {
			key,
			class: parsedClass.data,
			rationale,
			questions,
			requirementHash: requirement.hash,
			at,
		};
		await store.writeTriage(triage);
		await store.record({ event: "triage", at, key, class: triage.class, requirementHash: requirement.hash });
		const derived = (await deriveOne(store, key))?.derived;
		if (!derived) throw new CommandFailed(`No requirement ${key}`);
		if (out.json) out.data({ ok: true, triage, ...derived });
		else out.print(`${key}: ${derived.state}${derived.next ? `. Next: ${derived.next}` : ""}`);
	},
};
