import { existsSync } from "node:fs";
import { readFile } from "node:fs/promises";
import { relative, resolve, sep } from "node:path";
import { z } from "zod";
import type { Store } from "@/store/store";
import { storeDirName } from "@/store/store";
import { chainFor, classify, crateOf, type Scan, scanCrates, scanText } from "./chain";

const hookInputSchema = z.object({
	tool_name: z.string(),
	tool_input: z.record(z.string(), z.unknown()),
	cwd: z.string().optional(),
});
export type HookInput = z.infer<typeof hookInputSchema>;

export function parseHookInput(text: string): HookInput {
	return hookInputSchema.parse(JSON.parse(text));
}

const editSchema = z.object({
	old_string: z.string(),
	new_string: z.string(),
	replace_all: z.boolean().optional(),
});

function applyEdit(text: string, edit: z.infer<typeof editSchema>): string | undefined {
	if (!text.includes(edit.old_string)) return undefined;
	if (edit.replace_all) return text.split(edit.old_string).join(edit.new_string);
	const at = text.indexOf(edit.old_string);
	return text.slice(0, at) + edit.new_string + text.slice(at + edit.old_string.length);
}

export interface ProposedWrite {
	path: string;
	content: string | undefined;
}

export async function proposedWrite(input: HookInput, cwd: string): Promise<ProposedWrite | undefined> {
	const filePath = input.tool_input.file_path ?? input.tool_input.notebook_path;
	if (typeof filePath !== "string") return undefined;
	const path = resolve(input.cwd ?? cwd, filePath);
	const current = existsSync(path) ? await readFile(path, "utf8") : "";
	switch (input.tool_name) {
		case "Write": {
			const content = input.tool_input.content;
			return { path, content: typeof content === "string" ? content : undefined };
		}
		case "Edit": {
			const edit = editSchema.safeParse(input.tool_input);
			return { path, content: edit.success ? applyEdit(current, edit.data) : undefined };
		}
		case "MultiEdit": {
			const edits = z.array(editSchema).safeParse(input.tool_input.edits);
			if (!edits.success) return { path, content: undefined };
			let text: string | undefined = current;
			for (const e of edits.data) text = text === undefined ? undefined : applyEdit(text, e);
			return { path, content: text };
		}
		default:
			return { path, content: undefined };
	}
}

export interface EditDecision {
	allow: boolean;
	reason: string;
}

function withFile(scan: Scan, store: Store, path: string, content: string): Scan {
	const files = new Map(scan.files);
	const crate = crateOf(store.config, path);
	const kind = crate ? classify(crate, path) : undefined;
	if (crate && kind) files.set(path, scanText(crate, path, kind, content));
	return { files };
}

export async function decideEdit(store: Store, write: ProposedWrite): Promise<EditDecision> {
	const rel = relative(store.root, write.path).split(sep).join("/");
	if (rel.startsWith("..")) return { allow: true, reason: "Outside the project" };
	if (rel === storeDirName || rel.startsWith(`${storeDirName}/`)) {
		return {
			allow: false,
			reason: `${rel} is reqproof's record. Change it only through reqproof's commands, and sign-offs only by a person.`,
		};
	}
	const crate = crateOf(store.config, rel);
	if (!crate || !classify(crate, rel))
		return { allow: true, reason: "Not a contract, spec or build file of a crate" };

	const signoffs = (await store.signoffs()).filter((s) =>
		Object.keys(s.regions).some((id) => id.startsWith(`${crate}/`)),
	);
	if (signoffs.length === 0) return { allow: true, reason: "No sign-off covers this crate" };
	if (write.content === undefined) {
		return {
			allow: false,
			reason: `reqproof can't tell what this edit does to ${rel}, which signed contracts rely on`,
		};
	}

	const before = await scanCrates(store.root, store.config);
	const after = withFile(before, store, rel, write.content);
	const touched: string[] = [];
	for (const s of signoffs) {
		const a = chainFor(before, s.key);
		const b = chainFor(after, s.key);
		const same =
			JSON.stringify(a.regions) === JSON.stringify(b.regions) && b.errors.length <= a.errors.length;
		if (!same) {
			const ids = new Set([...Object.keys(a.regions), ...Object.keys(b.regions)]);
			const changed = [...ids].filter((id) => a.regions[id] !== b.regions[id]);
			touched.push(
				`${s.key} (signed by ${s.signer.name}): ${changed.slice(0, 3).join("; ") || b.errors.join("; ")}`,
			);
		}
	}
	if (touched.length === 0) return { allow: true, reason: "The edit leaves every signed region as it is" };
	return {
		allow: false,
		reason: [
			`This edit changes a signed contract or spec, which needs a new sign-off by a person:`,
			...touched.map((t) => `  ${t}`),
			"Edits under proofs/ and function bodies are free. If the contract is wrong, say so and stop; don't weaken it, and don't add proved = False, unproved or axioms.",
		].join("\n"),
	};
}
