import { createHash } from "node:crypto";
import type { FieldValue, Requirement } from "@/schemas/requirement";
import { type AttributeDefinition, type AttributeValue, ReqifError, type ReqifModel } from "./model";
import { decodeEntities, type XmlElement, type XmlNode } from "./xml";

export const ownedAttributes = [
	"VerificationStatus",
	"VerdictId",
	"Axioms",
	"Target",
	"ToolVersions",
	"LastVerified",
	"SpecSignedBy",
	"SpecSignedAt",
	"TriageClass",
	"OpenQuestions",
	"EvidenceURL",
] as const;

export interface ExtractOptions {
	keyAttribute: string;
	keyPattern?: string | undefined;
	titleAttributes: string[];
	textAttributes: string[];
	hashIgnore: string[];
}

export const defaultExtractOptions: ExtractOptions = {
	keyAttribute: "ReqIF.ForeignID",
	titleAttributes: ["ReqIF.Name", "ReqIF.ChapterName"],
	textAttributes: ["ReqIF.Text", "ReqIF.Description"],
	hashIgnore: ["Modified at", "Modified by", "Version", "ReqIF.ForeignModifiedOn", "ReqIF.ForeignModifiedBy"],
};

const blockElements = /^(div|p|ul|ol|li|table|thead|tbody|tr|td|th|h[1-6]|blockquote|pre|br)$/;
const containerElements = /^(div|ul|ol|table|thead|tbody|tr|blockquote)$/;

function canonicalXhtml(nodes: XmlNode[], container = true): string {
	let out = "";
	for (const node of nodes) {
		if (node.kind === "text" && container && node.raw.trim() === "") continue;
		if (node.kind === "text")
			out += decodeEntities(node.raw).replace(/\s+/g, " ").replace(/&/g, "&amp;").replace(/</g, "&lt;");
		else if (node.kind === "raw") {
			if (node.raw.startsWith("<![CDATA[")) out += node.raw.slice(9, -3).replace(/\s+/g, " ");
		} else out += canonicalElement(node);
	}
	return out;
}

function canonicalElement(e: XmlElement): string {
	const attrs = e.attributes
		.filter((a) => a.name !== "xmlns" && !a.name.startsWith("xmlns:"))
		.map((a) => ({
			name: a.name.includes(":") ? a.name.slice(a.name.indexOf(":") + 1) : a.name,
			value: a.value,
		}))
		.sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0))
		.map((a) => ` ${a.name}="${a.value.replace(/&/g, "&amp;").replace(/"/g, "&quot;")}"`)
		.join("");
	const raw = canonicalXhtml(e.children, containerElements.test(e.localName));
	const inner = blockElements.test(e.localName) && e.localName !== "pre" ? raw.trim() : raw;
	return inner === "" ? `<${e.localName}${attrs}/>` : `<${e.localName}${attrs}>${inner}</${e.localName}>`;
}

function plainText(nodes: XmlNode[]): string {
	const parts: string[] = [];
	const walk = (list: XmlNode[]) => {
		for (const n of list) {
			if (n.kind === "element") {
				const block = blockElements.test(n.localName);
				if (block) parts.push("\n");
				walk(n.children);
				if (block) parts.push("\n");
			} else if (n.kind === "text") parts.push(decodeEntities(n.raw));
			else if (n.raw.startsWith("<![CDATA[")) parts.push(n.raw.slice(9, -3));
		}
	};
	walk(nodes);
	return parts
		.join("")
		.split("\n")
		.map((l) => l.replace(/\s+/g, " ").trim())
		.filter((l) => l !== "")
		.join("\n");
}

function fieldOf(model: ReqifModel, def: AttributeDefinition, value: AttributeValue): FieldValue {
	switch (value.kind) {
		case "xhtml": {
			const children = value.xhtml?.children ?? [];
			return { kind: "xhtml", value: canonicalXhtml(children).trim(), text: plainText(children) };
		}
		case "enumeration": {
			const datatype = def.datatypeRef ? model.datatypes.get(def.datatypeRef) : undefined;
			const labels = value.refs.map((r) => datatype?.enumValues.get(r)?.longName ?? r);
			return { kind: "enumeration", value: labels };
		}
		default:
			return { kind: value.kind, value: value.value };
	}
}

export function fieldText(field: FieldValue | undefined): string | undefined {
	if (!field) return undefined;
	if (field.kind === "xhtml") return field.text;
	if (field.kind === "enumeration") return field.value.join(", ");
	return field.value;
}

export function contentHash(
	type: string,
	fields: Record<string, FieldValue>,
	ignore: Iterable<string>,
): string {
	const skip = new Set<string>([...ownedAttributes, ...ignore]);
	const entries = Object.keys(fields)
		.filter((name) => !skip.has(name))
		.sort()
		.map((name) => {
			const f = fields[name] as FieldValue;
			return [name, f.kind, f.value];
		});
	const canonical = JSON.stringify({ type, fields: entries });
	return `sha256:${createHash("sha256").update(canonical).digest("hex")}`;
}

export function compileKeyPattern(pattern: string | undefined): RegExp | undefined {
	if (pattern === undefined) return undefined;
	let re: RegExp;
	try {
		re = new RegExp(pattern);
	} catch (e) {
		throw new ReqifError(`The key pattern ${pattern} is not a regular expression: ${(e as Error).message}`);
	}
	if (new RegExp(`${re.source}|`).exec("")?.length !== 2) {
		throw new ReqifError(`The key pattern ${pattern} needs exactly one capturing group, around the key`);
	}
	return re;
}

function keyOf(value: string | undefined, pattern: RegExp | undefined): string | undefined {
	const text = value?.trim();
	if (!text) return undefined;
	if (!pattern) return text;
	return pattern.exec(text)?.[1]?.trim() || undefined;
}

export function extractRequirements(
	model: ReqifModel,
	options: ExtractOptions = defaultExtractOptions,
): Requirement[] {
	const keyPattern = compileKeyPattern(options.keyPattern);
	const placement = new Map(model.hierarchy.map((h) => [h.objectRef, h]));
	const byIdentifier = new Map<string, string>();
	const out: Requirement[] = [];

	for (const object of model.specObjects) {
		const type = model.specObjectTypes.get(object.typeRef);
		if (!type)
			throw new ReqifError(`SPEC-OBJECT ${object.identifier} names an unknown type ${object.typeRef}`);
		const fields: Record<string, FieldValue> = {};
		for (const value of object.values) {
			const def = type.attributes.get(value.definitionRef);
			if (!def) {
				throw new ReqifError(
					`SPEC-OBJECT ${object.identifier} has a value for an unknown attribute ${value.definitionRef}`,
				);
			}
			fields[def.longName] = fieldOf(model, def, value);
		}
		const key = keyOf(fieldText(fields[options.keyAttribute]), keyPattern) ?? object.identifier;
		const first = (names: string[]) =>
			names.map((n) => fieldText(fields[n])).find((t) => t !== undefined && t !== "");
		const at = placement.get(object.identifier);
		out.push({
			key,
			identifier: object.identifier,
			lastChange: object.lastChange,
			type: type.longName,
			title: first(options.titleAttributes) ?? object.longName ?? key,
			text: first(options.textAttributes) ?? "",
			fields,
			hash: contentHash(type.longName, fields, options.hashIgnore),
			specification: at?.specification,
			parentIdentifier: at?.parentRef,
			order: at?.order ?? model.hierarchy.length + out.length,
		});
		byIdentifier.set(object.identifier, key);
	}

	const seen = new Map<string, string>();
	for (const r of out) {
		const other = seen.get(r.key);
		if (other) {
			throw new ReqifError(
				`Two requirements have the key ${r.key} (${other} and ${r.identifier}); check the key attribute "${options.keyAttribute}"`,
			);
		}
		seen.set(r.key, r.identifier);
	}
	return out.sort((a, b) => a.order - b.order);
}
