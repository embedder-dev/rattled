export type XmlNode = XmlElement | XmlText | XmlRaw;

export interface XmlText {
	kind: "text";
	raw: string;
}

export interface XmlRaw {
	kind: "raw";
	raw: string;
}

export interface XmlAttribute {
	name: string;
	value: string;
}

export class XmlElement {
	readonly kind = "element";
	readonly children: XmlNode[] = [];
	private rawOpen: string | undefined;
	private rawClose: string | undefined;

	constructor(
		readonly name: string,
		readonly attributes: XmlAttribute[],
		rawOpen?: string,
		public selfClosing = false,
	) {
		this.rawOpen = rawOpen;
	}

	get localName(): string {
		const colon = this.name.indexOf(":");
		return colon < 0 ? this.name : this.name.slice(colon + 1);
	}

	get prefix(): string | undefined {
		const colon = this.name.indexOf(":");
		return colon < 0 ? undefined : this.name.slice(0, colon);
	}

	attr(name: string): string | undefined {
		return this.attributes.find((a) => a.name === name)?.value;
	}

	setAttr(name: string, value: string): void {
		const existing = this.attributes.find((a) => a.name === name);
		if (existing?.value === value) return;
		if (existing) existing.value = value;
		else this.attributes.push({ name, value });
		this.rawOpen = undefined;
	}

	elements(): XmlElement[] {
		return this.children.filter((c): c is XmlElement => c.kind === "element");
	}

	child(localName: string): XmlElement | undefined {
		return this.elements().find((e) => e.localName === localName);
	}

	childrenNamed(localName: string): XmlElement[] {
		return this.elements().filter((e) => e.localName === localName);
	}

	path(...localNames: string[]): XmlElement | undefined {
		let at: XmlElement | undefined = this;
		for (const name of localNames) at = at?.child(name);
		return at;
	}

	text(): string {
		let out = "";
		for (const c of this.children) {
			if (c.kind === "text") out += decodeEntities(c.raw);
			else if (c.kind === "element") out += c.text();
			else if (c.raw.startsWith("<![CDATA[")) out += c.raw.slice(9, -3);
		}
		return out;
	}

	append(node: XmlNode): void {
		this.children.push(node);
		this.selfClosing = false;
		this.rawClose = undefined;
	}

	insertBefore(node: XmlNode, before: XmlNode): void {
		const at = this.children.indexOf(before);
		if (at < 0) throw new Error(`insertBefore: <${this.name}> has no such child`);
		this.children.splice(at, 0, node);
	}

	setCloseRaw(raw: string): void {
		this.rawClose = raw;
	}

	openTag(): string {
		if (this.rawOpen !== undefined) return this.rawOpen;
		const attrs = this.attributes.map((a) => ` ${a.name}="${escapeAttribute(a.value)}"`).join("");
		return `<${this.name}${attrs}${this.selfClosing && this.children.length === 0 ? "/>" : ">"}`;
	}

	closeTag(): string {
		if (this.selfClosing && this.children.length === 0) return "";
		return this.rawClose ?? `</${this.name}>`;
	}
}

export interface XmlDocument {
	prolog: XmlNode[];
	root: XmlElement;
	epilog: XmlNode[];
}

export class XmlParseError extends Error {
	constructor(message: string, offset: number, source: string) {
		const before = source.slice(0, offset);
		const line = before.split("\n").length;
		const column = offset - before.lastIndexOf("\n");
		super(`${message} at line ${line}, column ${column}`);
	}
}

const attributePattern = /\s*([^\s=/>]+)\s*=\s*(?:"([^"]*)"|'([^']*)')/y;

function parseOpenTag(raw: string, offset: number, source: string): XmlElement {
	const selfClosing = raw.endsWith("/>");
	const inner = raw.slice(1, selfClosing ? -2 : -1);
	const nameMatch = /^[^\s/>]+/.exec(inner);
	if (!nameMatch) throw new XmlParseError("Expected an element name", offset, source);
	const name = nameMatch[0];
	const attributes: XmlAttribute[] = [];
	attributePattern.lastIndex = name.length;
	for (;;) {
		const start = attributePattern.lastIndex;
		const m = attributePattern.exec(inner);
		if (!m) {
			if (inner.slice(start).trim() !== "") {
				throw new XmlParseError(`Malformed attributes in <${name}>`, offset, source);
			}
			break;
		}
		attributes.push({ name: m[1] as string, value: decodeEntities(m[2] ?? m[3] ?? "") });
	}
	return new XmlElement(name, attributes, raw, selfClosing);
}

function findTagEnd(source: string, from: number): number {
	let quote: string | undefined;
	for (let i = from; i < source.length; i++) {
		const ch = source[i];
		if (quote) {
			if (ch === quote) quote = undefined;
		} else if (ch === '"' || ch === "'") quote = ch;
		else if (ch === ">") return i;
	}
	return -1;
}

function findDoctypeEnd(source: string, from: number): number {
	let depth = 0;
	for (let i = from; i < source.length; i++) {
		const ch = source[i];
		if (ch === "[") depth++;
		else if (ch === "]") depth--;
		else if (ch === ">" && depth === 0) return i;
	}
	return -1;
}

export function parseXml(source: string): XmlDocument {
	const prolog: XmlNode[] = [];
	const epilog: XmlNode[] = [];
	const stack: XmlElement[] = [];
	let root: XmlElement | undefined;
	let i = 0;

	const emit = (node: XmlNode) => {
		const parent = stack[stack.length - 1];
		if (parent) parent.children.push(node);
		else if (node.kind === "text" && node.raw.trim() !== "") {
			throw new XmlParseError("Text outside the root element", i, source);
		} else (root ? epilog : prolog).push(node);
	};

	const rawUntil = (terminator: string, what: string) => {
		const end = source.indexOf(terminator, i);
		if (end < 0) throw new XmlParseError(`Unterminated ${what}`, i, source);
		const raw = source.slice(i, end + terminator.length);
		i = end + terminator.length;
		emit({ kind: "raw", raw });
	};

	while (i < source.length) {
		if (source[i] !== "<") {
			const next = source.indexOf("<", i);
			const end = next < 0 ? source.length : next;
			emit({ kind: "text", raw: source.slice(i, end) });
			i = end;
			continue;
		}
		if (source.startsWith("<?", i)) rawUntil("?>", "processing instruction");
		else if (source.startsWith("<!--", i)) rawUntil("-->", "comment");
		else if (source.startsWith("<![CDATA[", i)) rawUntil("]]>", "CDATA section");
		else if (source.startsWith("<!", i)) {
			const end = findDoctypeEnd(source, i);
			if (end < 0) throw new XmlParseError("Unterminated declaration", i, source);
			emit({ kind: "raw", raw: source.slice(i, end + 1) });
			i = end + 1;
		} else if (source.startsWith("</", i)) {
			const end = source.indexOf(">", i);
			if (end < 0) throw new XmlParseError("Unterminated closing tag", i, source);
			const raw = source.slice(i, end + 1);
			const name = raw.slice(2, -1).trim();
			const open = stack.pop();
			if (!open || open.name !== name) {
				throw new XmlParseError(`</${name}> does not close <${open?.name ?? "nothing"}>`, i, source);
			}
			open.setCloseRaw(raw);
			i = end + 1;
		} else {
			const end = findTagEnd(source, i);
			if (end < 0) throw new XmlParseError("Unterminated tag", i, source);
			const element = parseOpenTag(source.slice(i, end + 1), i, source);
			if (stack.length === 0) {
				if (root) throw new XmlParseError("A second root element", i, source);
				root = element;
			} else (stack[stack.length - 1] as XmlElement).children.push(element);
			if (!element.selfClosing) stack.push(element);
			i = end + 1;
		}
	}
	const unclosed = stack.pop();
	if (unclosed) throw new XmlParseError(`<${unclosed.name}> is never closed`, source.length, source);
	if (!root) throw new XmlParseError("No root element", 0, source);
	return { prolog, root, epilog };
}

function serializeNode(node: XmlNode, out: string[]): void {
	if (node.kind !== "element") {
		out.push(node.raw);
		return;
	}
	out.push(node.openTag());
	for (const child of node.children) serializeNode(child, out);
	out.push(node.closeTag());
}

export function serializeXml(doc: XmlDocument): string {
	const out: string[] = [];
	for (const node of doc.prolog) serializeNode(node, out);
	serializeNode(doc.root, out);
	for (const node of doc.epilog) serializeNode(node, out);
	return out.join("");
}

export function serializeElement(element: XmlElement): string {
	const out: string[] = [];
	serializeNode(element, out);
	return out.join("");
}

const namedEntities: Record<string, string> = { lt: "<", gt: ">", amp: "&", quot: '"', apos: "'" };

export function decodeEntities(raw: string): string {
	if (!raw.includes("&")) return raw;
	return raw.replace(/&(#x[0-9a-fA-F]+|#[0-9]+|[a-zA-Z]+);/g, (whole, body: string) => {
		if (body.startsWith("#x")) return String.fromCodePoint(Number.parseInt(body.slice(2), 16));
		if (body.startsWith("#")) return String.fromCodePoint(Number.parseInt(body.slice(1), 10));
		return namedEntities[body] ?? whole;
	});
}

export function escapeText(value: string): string {
	return value.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
}

export function escapeAttribute(value: string): string {
	return escapeText(value)
		.replace(/"/g, "&quot;")
		.replace(/\n/g, "&#10;")
		.replace(/\r/g, "&#13;")
		.replace(/\t/g, "&#9;");
}
