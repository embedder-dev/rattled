import { createHash } from "node:crypto";
import { type AttributeDefinition, ReqifError, type ReqifModel, type SpecObjectType } from "@/reqif/model";
import { ownedAttributes } from "@/reqif/requirements";
import { escapeAttribute, escapeText, parseXml, type XmlElement, type XmlNode } from "@/reqif/xml";
import type { OwnedAttribute, WriteBackValues } from "./status";

const xhtmlNamespace = "http://www.w3.org/1999/xhtml";
const stringDatatypeId = "_reqproof-string";

export interface WriteBackResult {
	changed: string[];
	definitionsAdded: string[];
}

function fragment(xml: string): XmlElement {
	return parseXml(xml).root;
}

function shortHash(text: string): string {
	return createHash("sha256").update(text).digest("hex").slice(0, 12);
}

function indentBefore(parent: XmlElement, node: XmlNode): string {
	const at = parent.children.indexOf(node);
	const prev = parent.children[at - 1];
	return prev?.kind === "text" && prev.raw.trim() === "" ? prev.raw : "";
}

/** Appends a child after the last element, with the same indentation, keeping the closing tag's layout. */
function appendChild(parent: XmlElement, child: XmlElement): void {
	const last = parent.elements().at(-1);
	if (!last) {
		parent.append(child);
		return;
	}
	const indent = indentBefore(parent, last);
	const at = parent.children.indexOf(last) + 1;
	parent.children.splice(at, 0, ...(indent ? [{ kind: "text" as const, raw: indent }] : []), child);
}

function insertBefore(parent: XmlElement, child: XmlElement, before: XmlElement): void {
	const indent = indentBefore(parent, before);
	const at = parent.children.indexOf(before);
	parent.children.splice(at, 0, child, ...(indent ? [{ kind: "text" as const, raw: indent }] : []));
}

function replaceChild(parent: XmlElement, old: XmlElement, next: XmlElement): void {
	parent.children[parent.children.indexOf(old)] = next;
}

function removeChild(parent: XmlElement, old: XmlElement): void {
	const at = parent.children.indexOf(old);
	const prev = parent.children[at - 1];
	const count = prev?.kind === "text" && prev.raw.trim() === "" ? 2 : 1;
	parent.children.splice(at - count + 1, count);
}

function xhtmlPrefix(model: ReqifModel): string {
	const declared = model.xml.root.attributes.find(
		(a) => a.name.startsWith("xmlns:") && a.value === xhtmlNamespace,
	);
	if (declared) return declared.name.slice("xmlns:".length);
	model.xml.root.setAttr("xmlns:xhtml", xhtmlNamespace);
	return "xhtml";
}

function content(model: ReqifModel): XmlElement {
	const core = model.xml.root.path("CORE-CONTENT", "REQ-IF-CONTENT");
	if (!core) throw new ReqifError("Not a ReqIF document: no REQ-IF-CONTENT");
	return core;
}

function ensureStringDatatype(model: ReqifModel, now: string, result: WriteBackResult): void {
	if (model.datatypes.has(stringDatatypeId)) return;
	const datatypes = content(model).child("DATATYPES");
	if (!datatypes) throw new ReqifError("The document has no DATATYPES");
	appendChild(
		datatypes,
		fragment(
			`<DATATYPE-DEFINITION-STRING IDENTIFIER="${stringDatatypeId}" LAST-CHANGE="${escapeAttribute(now)}" LONG-NAME="reqproof text" MAX-LENGTH="32000"/>`,
		),
	);
	model.datatypes.set(stringDatatypeId, {
		identifier: stringDatatypeId,
		longName: "reqproof text",
		kind: "string",
		enumValues: new Map(),
	});
	result.definitionsAdded.push(stringDatatypeId);
}

/** The type's definition of a reqproof attribute, added as a string attribute if codebeamer didn't export one. */
function definitionFor(
	model: ReqifModel,
	type: SpecObjectType,
	name: OwnedAttribute,
	now: string,
	result: WriteBackResult,
): AttributeDefinition {
	const found = [...type.attributes.values()].filter((a) => a.longName === name);
	if (found.length > 1) throw new ReqifError(`${type.longName} has ${found.length} attributes named ${name}`);
	const existing = found[0];
	if (existing) {
		if (!existing.editable) {
			throw new ReqifError(
				`${type.longName}'s ${name} is read-only (IS-EDITABLE="false"), so codebeamer won't take it`,
			);
		}
		if (!["string", "xhtml", "enumeration", "date"].includes(existing.kind)) {
			throw new ReqifError(
				`${type.longName}'s ${name} is a ${existing.kind} attribute; reqproof writes text, a choice or a date`,
			);
		}
		return existing;
	}
	ensureStringDatatype(model, now, result);
	const identifier = `_reqproof-${shortHash(type.identifier)}-${name}`;
	const element = fragment(
		`<ATTRIBUTE-DEFINITION-STRING IDENTIFIER="${identifier}" LAST-CHANGE="${escapeAttribute(now)}" LONG-NAME="${name}"><TYPE><DATATYPE-DEFINITION-STRING-REF>${stringDatatypeId}</DATATYPE-DEFINITION-STRING-REF></TYPE></ATTRIBUTE-DEFINITION-STRING>`,
	);
	let attributes = type.element.child("SPEC-ATTRIBUTES");
	if (!attributes) {
		attributes = fragment("<SPEC-ATTRIBUTES></SPEC-ATTRIBUTES>");
		appendChild(type.element, attributes);
	}
	appendChild(attributes, element);
	const definition: AttributeDefinition = {
		identifier,
		longName: name,
		kind: "string",
		datatypeRef: stringDatatypeId,
		editable: true,
		multiValued: false,
		element,
	};
	type.attributes.set(identifier, definition);
	result.definitionsAdded.push(identifier);
	return definition;
}

function definitionRef(def: AttributeDefinition): string {
	const kind = def.kind.toUpperCase();
	return `<DEFINITION><ATTRIBUTE-DEFINITION-${kind}-REF>${escapeText(def.identifier)}</ATTRIBUTE-DEFINITION-${kind}-REF></DEFINITION>`;
}

function enumRefs(model: ReqifModel, def: AttributeDefinition, value: string): string[] {
	if (value === "") return [];
	const datatype = def.datatypeRef ? model.datatypes.get(def.datatypeRef) : undefined;
	const options = [...(datatype?.enumValues.values() ?? [])];
	const match = options.find((o) => o.longName.toLowerCase() === value.toLowerCase());
	if (!match) {
		throw new ReqifError(
			`${def.longName} has no choice "${value}"; its choices are ${options.map((o) => o.longName).join(", ") || "none"}. Add it in codebeamer.`,
		);
	}
	return [match.identifier];
}

function dateValue(value: string): string {
	if (value === "" || !Number.isNaN(Date.parse(value))) return value;
	throw new ReqifError(`"${value}" is not a date`);
}

/** The value element for `value`, or undefined to leave the attribute without a value. */
function valueElement(
	model: ReqifModel,
	def: AttributeDefinition,
	value: string,
	prefix: string,
): XmlElement | undefined {
	switch (def.kind) {
		case "string":
			return fragment(
				`<ATTRIBUTE-VALUE-STRING THE-VALUE="${escapeAttribute(value)}">${definitionRef(def)}</ATTRIBUTE-VALUE-STRING>`,
			);
		case "date":
			if (value === "") return undefined;
			return fragment(
				`<ATTRIBUTE-VALUE-DATE THE-VALUE="${escapeAttribute(dateValue(value))}">${definitionRef(def)}</ATTRIBUTE-VALUE-DATE>`,
			);
		case "enumeration": {
			const refs = enumRefs(model, def, value)
				.map((r) => `<ENUM-VALUE-REF>${escapeText(r)}</ENUM-VALUE-REF>`)
				.join("");
			return fragment(
				`<ATTRIBUTE-VALUE-ENUMERATION>${definitionRef(def)}<VALUES>${refs}</VALUES></ATTRIBUTE-VALUE-ENUMERATION>`,
			);
		}
		case "xhtml": {
			const paragraphs = value
				.split("\n")
				.filter((l) => l !== "")
				.map((l) => `<${prefix}:p>${escapeText(l)}</${prefix}:p>`)
				.join("");
			return fragment(
				`<ATTRIBUTE-VALUE-XHTML>${definitionRef(def)}<THE-VALUE><${prefix}:div>${paragraphs}</${prefix}:div></THE-VALUE></ATTRIBUTE-VALUE-XHTML>`,
			);
		}
		default:
			throw new ReqifError(`reqproof can't write a ${def.kind} attribute`);
	}
}

function lines(element: XmlElement): string {
	const out: string[] = [];
	const walk = (e: XmlElement) => {
		if (e.localName === "p" || e.localName === "li") out.push(e.text().replace(/\s+/g, " ").trim());
		else for (const c of e.elements()) walk(c);
	};
	walk(element);
	return out.filter((l) => l !== "").join("\n");
}

/** What a value element says, for comparing with what reqproof would write. */
function currentValue(model: ReqifModel, def: AttributeDefinition, element: XmlElement | undefined): string {
	if (!element) return "";
	switch (def.kind) {
		case "enumeration": {
			const datatype = def.datatypeRef ? model.datatypes.get(def.datatypeRef) : undefined;
			return (element.child("VALUES")?.childrenNamed("ENUM-VALUE-REF") ?? [])
				.map((r) => datatype?.enumValues.get(r.text().trim())?.longName ?? r.text().trim())
				.join("\n");
		}
		case "xhtml":
			return lines(element.child("THE-VALUE") ?? element);
		default:
			return element.attr("THE-VALUE") ?? "";
	}
}

function sameValue(def: AttributeDefinition, a: string, b: string): boolean {
	if (def.kind === "date" && a !== "" && b !== "") return Date.parse(a) === Date.parse(b);
	if (def.kind === "enumeration") return a.toLowerCase() === b.toLowerCase();
	return a === b;
}

/**
 * Writes reqproof's attributes onto the SPEC-OBJECTs named in `values`, by IDENTIFIER, and nothing else.
 * Every other byte of the document stays as codebeamer wrote it. A changed object gets `now` as its LAST-CHANGE.
 */
export function writeBack(
	model: ReqifModel,
	values: Map<string, WriteBackValues>,
	now: string,
): WriteBackResult {
	const result: WriteBackResult = { changed: [], definitionsAdded: [] };
	let prefix: string | undefined;
	for (const object of model.specObjects) {
		const wanted = values.get(object.identifier);
		if (!wanted) continue;
		const type = model.specObjectTypes.get(object.typeRef);
		if (!type)
			throw new ReqifError(`SPEC-OBJECT ${object.identifier} names an unknown type ${object.typeRef}`);
		let container = object.element.child("VALUES");
		let changed = false;
		for (const name of ownedAttributes) {
			const def = definitionFor(model, type, name, now, result);
			const existing = object.values.find((v) => v.definitionRef === def.identifier);
			const value = wanted[name];
			if (existing && sameValue(def, currentValue(model, def, existing.element), value)) continue;
			if (!existing && value === "" && def.kind !== "string") continue;
			if (def.kind === "xhtml") prefix ??= xhtmlPrefix(model);
			const element = valueElement(model, def, value, prefix ?? "xhtml");
			if (!container) {
				container = fragment("<VALUES></VALUES>");
				const typeElement = object.element.child("TYPE");
				if (typeElement) insertBefore(object.element, container, typeElement);
				else appendChild(object.element, container);
			}
			if (existing && element) replaceChild(container, existing.element, element);
			else if (existing) removeChild(container, existing.element);
			else if (element) appendChild(container, element);
			changed = true;
		}
		if (changed) {
			object.element.setAttr("LAST-CHANGE", now);
			result.changed.push(object.identifier);
		}
	}
	return result;
}
