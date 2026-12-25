import { parseXml, serializeElement, serializeXml, type XmlDocument, type XmlElement } from "./xml";

export type AttributeKind = "string" | "xhtml" | "enumeration" | "integer" | "real" | "boolean" | "date";

const kinds: AttributeKind[] = ["string", "xhtml", "enumeration", "integer", "real", "boolean", "date"];

export interface EnumValue {
	identifier: string;
	longName: string;
	key: string | undefined;
}

export interface Datatype {
	identifier: string;
	longName: string | undefined;
	kind: AttributeKind;
	enumValues: Map<string, EnumValue>;
}

export interface AttributeDefinition {
	identifier: string;
	longName: string;
	kind: AttributeKind;
	datatypeRef: string | undefined;
	editable: boolean;
	multiValued: boolean;
	element: XmlElement;
}

export interface SpecObjectType {
	identifier: string;
	longName: string;
	attributes: Map<string, AttributeDefinition>;
	element: XmlElement;
}

export type AttributeValue =
	| {
			kind: "string" | "integer" | "real" | "boolean" | "date";
			definitionRef: string;
			value: string;
			element: XmlElement;
	  }
	| { kind: "enumeration"; definitionRef: string; refs: string[]; element: XmlElement }
	| { kind: "xhtml"; definitionRef: string; xhtml: XmlElement | undefined; element: XmlElement };

export interface SpecObject {
	identifier: string;
	lastChange: string | undefined;
	longName: string | undefined;
	typeRef: string;
	values: AttributeValue[];
	element: XmlElement;
}

export interface HierarchyEntry {
	objectRef: string;
	specification: string;
	parentRef: string | undefined;
	depth: number;
	order: number;
}

export interface ReqifHeader {
	identifier: string | undefined;
	title: string | undefined;
	creationTime: string | undefined;
	sourceToolId: string | undefined;
	reqifToolId: string | undefined;
}

export interface ReqifModel {
	xml: XmlDocument;
	header: ReqifHeader;
	datatypes: Map<string, Datatype>;
	specObjectTypes: Map<string, SpecObjectType>;
	specObjects: SpecObject[];
	hierarchy: HierarchyEntry[];
}

export class ReqifError extends Error {}

function kindOf(localName: string, prefix: string): AttributeKind | undefined {
	if (!localName.startsWith(prefix)) return undefined;
	const rest = localName.slice(prefix.length).toLowerCase();
	return kinds.find((k) => k === rest);
}

function required(element: XmlElement, attr: string): string {
	const value = element.attr(attr);
	if (value === undefined) throw new ReqifError(`<${element.name}> has no ${attr}`);
	return value;
}

function refText(parent: XmlElement | undefined, refName: string): string | undefined {
	return parent
		?.elements()
		.find((e) => e.localName === refName)
		?.text()
		.trim();
}

function content(model: XmlDocument): XmlElement {
	const core = model.root.path("CORE-CONTENT", "REQ-IF-CONTENT");
	if (model.root.localName !== "REQ-IF" || !core)
		throw new ReqifError("Not a ReqIF document: no REQ-IF-CONTENT");
	return core;
}

function readHeader(root: XmlElement): ReqifHeader {
	const header = root.path("THE-HEADER", "REQ-IF-HEADER");
	const field = (name: string) => header?.child(name)?.text().trim();
	return {
		identifier: header?.attr("IDENTIFIER"),
		title: field("TITLE"),
		creationTime: field("CREATION-TIME"),
		sourceToolId: field("SOURCE-TOOL-ID"),
		reqifToolId: field("REQ-IF-TOOL-ID"),
	};
}

function readDatatypes(core: XmlElement): Map<string, Datatype> {
	const out = new Map<string, Datatype>();
	for (const e of core.child("DATATYPES")?.elements() ?? []) {
		const kind = kindOf(e.localName, "DATATYPE-DEFINITION-");
		if (!kind) continue;
		const enumValues = new Map<string, EnumValue>();
		for (const v of e.child("SPECIFIED-VALUES")?.childrenNamed("ENUM-VALUE") ?? []) {
			const identifier = required(v, "IDENTIFIER");
			enumValues.set(identifier, {
				identifier,
				longName: v.attr("LONG-NAME") ?? identifier,
				key: v.path("PROPERTIES", "EMBEDDED-VALUE")?.attr("KEY"),
			});
		}
		const identifier = required(e, "IDENTIFIER");
		out.set(identifier, { identifier, longName: e.attr("LONG-NAME"), kind, enumValues });
	}
	return out;
}

function readSpecObjectTypes(core: XmlElement): Map<string, SpecObjectType> {
	const out = new Map<string, SpecObjectType>();
	for (const t of core.child("SPEC-TYPES")?.childrenNamed("SPEC-OBJECT-TYPE") ?? []) {
		const attributes = new Map<string, AttributeDefinition>();
		for (const a of t.child("SPEC-ATTRIBUTES")?.elements() ?? []) {
			const kind = kindOf(a.localName, "ATTRIBUTE-DEFINITION-");
			if (!kind) continue;
			const identifier = required(a, "IDENTIFIER");
			attributes.set(identifier, {
				identifier,
				longName: a.attr("LONG-NAME") ?? identifier,
				kind,
				datatypeRef: refText(a.child("TYPE"), `DATATYPE-DEFINITION-${kind.toUpperCase()}-REF`),
				editable: a.attr("IS-EDITABLE") !== "false",
				multiValued: a.attr("MULTI-VALUED") === "true",
				element: a,
			});
		}
		const identifier = required(t, "IDENTIFIER");
		out.set(identifier, { identifier, longName: t.attr("LONG-NAME") ?? identifier, attributes, element: t });
	}
	return out;
}

function readValue(v: XmlElement): AttributeValue | undefined {
	const kind = kindOf(v.localName, "ATTRIBUTE-VALUE-");
	if (!kind) return undefined;
	const definitionRef = refText(v.child("DEFINITION"), `ATTRIBUTE-DEFINITION-${kind.toUpperCase()}-REF`);
	if (!definitionRef) throw new ReqifError(`<${v.name}> has no DEFINITION`);
	if (kind === "enumeration") {
		const refs = (v.child("VALUES")?.childrenNamed("ENUM-VALUE-REF") ?? []).map((r) => r.text().trim());
		return { kind, definitionRef, refs, element: v };
	}
	if (kind === "xhtml") {
		const theValue = v.child("THE-VALUE");
		return { kind, definitionRef, xhtml: theValue, element: v };
	}
	return { kind, definitionRef, value: required(v, "THE-VALUE"), element: v };
}

function readSpecObjects(core: XmlElement): SpecObject[] {
	return (core.child("SPEC-OBJECTS")?.childrenNamed("SPEC-OBJECT") ?? []).map((o) => {
		const typeRef = refText(o.child("TYPE"), "SPEC-OBJECT-TYPE-REF");
		if (!typeRef) throw new ReqifError(`SPEC-OBJECT ${o.attr("IDENTIFIER")} has no TYPE`);
		const values = (o.child("VALUES")?.elements() ?? [])
			.map(readValue)
			.filter((v): v is AttributeValue => v !== undefined);
		return {
			identifier: required(o, "IDENTIFIER"),
			lastChange: o.attr("LAST-CHANGE"),
			longName: o.attr("LONG-NAME"),
			typeRef,
			values,
			element: o,
		};
	});
}

function readHierarchy(core: XmlElement): HierarchyEntry[] {
	const out: HierarchyEntry[] = [];
	const walk = (
		parent: XmlElement | undefined,
		specification: string,
		parentRef: string | undefined,
		depth: number,
	) => {
		for (const h of parent?.childrenNamed("SPEC-HIERARCHY") ?? []) {
			const objectRef = refText(h.child("OBJECT"), "SPEC-OBJECT-REF");
			if (objectRef) out.push({ objectRef, specification, parentRef, depth, order: out.length });
			walk(h.child("CHILDREN"), specification, objectRef ?? parentRef, depth + 1);
		}
	};
	for (const s of core.child("SPECIFICATIONS")?.childrenNamed("SPECIFICATION") ?? []) {
		walk(s.child("CHILDREN"), s.attr("LONG-NAME") ?? required(s, "IDENTIFIER"), undefined, 0);
	}
	return out;
}

export function parseReqif(source: string): ReqifModel {
	const xml = parseXml(source);
	const core = content(xml);
	return {
		xml,
		header: readHeader(xml.root),
		datatypes: readDatatypes(core),
		specObjectTypes: readSpecObjectTypes(core),
		specObjects: readSpecObjects(core),
		hierarchy: readHierarchy(core),
	};
}

export function serializeReqif(model: ReqifModel): string {
	return serializeXml(model.xml);
}

export function xhtmlSource(value: AttributeValue & { kind: "xhtml" }): string {
	return value.xhtml
		? value.xhtml.children.map((c) => (c.kind === "element" ? serializeElement(c) : c.raw)).join("")
		: "";
}
