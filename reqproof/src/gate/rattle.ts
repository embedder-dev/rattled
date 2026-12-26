export class ExtractError extends Error {}

export type RegionKind = "signature" | "attribute" | "clause" | "ghost-imports" | "inner-attribute";

export interface Region {
	kind: RegionKind;
	owner: string | undefined;
	clause: string | undefined;
	name: string | undefined;
	start: number;
	end: number;
	text: string;
}

const clauseKeywords = new Set([
	"requires",
	"ensures",
	"always",
	"total_if",
	"panics_only_if",
	"canceled",
	"spec",
]);
const scopeKeywords = new Set(["impl", "mod", "trait"]);

interface Token {
	kind: "ident" | "punct" | "literal" | "lifetime";
	text: string;
	start: number;
	end: number;
}

function isIdentStart(ch: string): boolean {
	return /[A-Za-z_]/.test(ch);
}

function isIdentPart(ch: string): boolean {
	return /[A-Za-z0-9_]/.test(ch);
}

class Lexer {
	pos = 0;
	constructor(readonly src: string) {}

	private fail(message: string, at: number): never {
		const line = this.src.slice(0, at).split("\n").length;
		throw new ExtractError(`${message} at line ${line}`);
	}

	private skipTrivia(): void {
		const s = this.src;
		for (;;) {
			while (this.pos < s.length && /\s/.test(s[this.pos] as string)) this.pos++;
			if (s.startsWith("//", this.pos)) {
				const nl = s.indexOf("\n", this.pos);
				this.pos = nl < 0 ? s.length : nl + 1;
			} else if (s.startsWith("/*", this.pos)) {
				const start = this.pos;
				let depth = 0;
				while (this.pos < s.length) {
					if (s.startsWith("/*", this.pos)) {
						depth++;
						this.pos += 2;
					} else if (s.startsWith("*/", this.pos)) {
						depth--;
						this.pos += 2;
						if (depth === 0) break;
					} else this.pos++;
				}
				if (depth !== 0) this.fail("Unterminated block comment", start);
			} else return;
		}
	}

	private quoted(start: number, from: number): Token {
		const s = this.src;
		let i = from + 1;
		while (i < s.length && s[i] !== '"') i += s[i] === "\\" ? 2 : 1;
		if (i >= s.length) this.fail("Unterminated string", start);
		this.pos = i + 1;
		return { kind: "literal", text: s.slice(start, this.pos), start, end: this.pos };
	}

	next(): Token | undefined {
		this.skipTrivia();
		const s = this.src;
		const start = this.pos;
		if (start >= s.length) return undefined;
		const ch = s[start] as string;

		const raw = /^(b?r)(#*)"/.exec(s.slice(start, start + 260));
		if (raw) {
			const close = `"${raw[2]}`;
			const end = s.indexOf(close, start + raw[0].length);
			if (end < 0) this.fail("Unterminated raw string", start);
			this.pos = end + close.length;
			return { kind: "literal", text: s.slice(start, this.pos), start, end: this.pos };
		}
		if (ch === '"') return this.quoted(start, start);
		if (ch === "b" && s[start + 1] === '"') return this.quoted(start, start + 1);
		if (ch === "b" && s[start + 1] === "'") {
			this.pos = start + 1;
			const lit = this.next();
			if (lit?.kind !== "literal") this.fail("Malformed byte literal", start);
			return { ...lit, start, text: s.slice(start, lit.end) };
		}
		if (ch === "'") {
			const m = /^'(\\(x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'/u.exec(s.slice(start, start + 16));
			if (m) {
				this.pos = start + m[0].length;
				return { kind: "literal", text: m[0], start, end: this.pos };
			}
			let i = start + 1;
			while (i < s.length && isIdentPart(s[i] as string)) i++;
			if (i === start + 1) {
				this.pos = start + 1;
				return { kind: "punct", text: "'", start, end: this.pos };
			}
			this.pos = i;
			return { kind: "lifetime", text: s.slice(start, i), start, end: i };
		}
		if (isIdentStart(ch)) {
			let i = start + 1;
			while (i < s.length && isIdentPart(s[i] as string)) i++;
			this.pos = i;
			return { kind: "ident", text: s.slice(start, i), start, end: i };
		}
		if (/[0-9]/.test(ch)) {
			let i = start + 1;
			while (i < s.length && /[0-9A-Za-z_.]/.test(s[i] as string)) {
				if (s[i] === "." && !/[0-9]/.test(s[i + 1] ?? "")) break;
				i++;
			}
			this.pos = i;
			return { kind: "literal", text: s.slice(start, i), start, end: i };
		}
		const cp = s.codePointAt(start) as number;
		this.pos = start + (cp > 0xffff ? 2 : 1);
		return { kind: "punct", text: s.slice(start, this.pos), start, end: this.pos };
	}

	peek(): Token | undefined {
		const save = this.pos;
		const t = this.next();
		this.pos = save;
		return t;
	}

	anttBlock(open: number): number {
		const s = this.src;
		if (s[open] !== "{") this.fail("Expected {", open);
		let depth = 0;
		let i = open;
		while (i < s.length) {
			if (s.startsWith("{-", i)) {
				const end = s.indexOf("-}", i + 2);
				if (end < 0) this.fail("Unterminated {- comment", i);
				i = end + 2;
			} else if (s.startsWith("--", i)) {
				const nl = s.indexOf("\n", i);
				i = nl < 0 ? s.length : nl + 1;
			} else if (s[i] === '"') {
				let j = i + 1;
				while (j < s.length && s[j] !== '"') j += s[j] === "\\" ? 2 : 1;
				if (j >= s.length) this.fail("Unterminated string", i);
				i = j + 1;
			} else {
				if (s[i] === "{") depth++;
				else if (s[i] === "}") {
					depth--;
					if (depth === 0) {
						this.pos = i + 1;
						return this.pos;
					}
				}
				i++;
			}
		}
		this.fail("Unbalanced { in a clause", open);
	}

	bracketed(open: Token): number {
		const pairs: Record<string, string> = { "[": "]", "(": ")", "{": "}" };
		const stack = [pairs[open.text] as string];
		for (;;) {
			const t = this.next();
			if (!t) this.fail(`Unclosed ${open.text}`, open.start);
			if (t.kind !== "punct") continue;
			if (pairs[t.text]) stack.push(pairs[t.text] as string);
			else if (t.text === "]" || t.text === ")" || t.text === "}") {
				if (stack.pop() !== t.text) this.fail(`Mismatched ${t.text}`, t.start);
				if (stack.length === 0) return t.end;
			}
		}
	}
}

function isShift(source: string, at: number): boolean {
	const first = source[at - 1] === "<" ? at - 1 : source[at + 1] === "<" ? at : -1;
	if (first < 0) return false;
	return /\s/.test(source[first + 2] ?? "");
}

interface Scope {
	label: string | undefined;
	fn: boolean;
}

function collapse(text: string): string {
	return text.replace(/\s+/g, " ").trim();
}

export function extractRegions(source: string): Region[] {
	const lx = new Lexer(source);
	const regions: Region[] = [];
	const scopes: Scope[] = [];
	let pendingAttributes: Region[] = [];
	let pendingScopeLabel: string | undefined;

	const owner = () => {
		const labels = scopes.filter((s) => s.label !== undefined).map((s) => s.label);
		return labels.length > 0 ? labels.join("::") : undefined;
	};
	const inFn = () => scopes.some((s) => s.fn);
	const add = (r: Omit<Region, "text">) => {
		const region = { ...r, text: source.slice(r.start, r.end) };
		regions.push(region);
		return region;
	};
	const flushAttributes = (to: string | undefined) => {
		for (const a of pendingAttributes) {
			a.owner = to;
			regions.push(a);
		}
		pendingAttributes = [];
	};

	const clause = (keyword: Token, fnOwner: string | undefined): boolean => {
		const save = lx.pos;
		let name: string | undefined;
		let t = lx.next();
		let label = keyword.text;
		if (
			t?.text === "*" &&
			t.start === keyword.end &&
			(keyword.text === "requires" || keyword.text === "ensures")
		) {
			label += "*";
			t = lx.next();
		}
		if (t?.kind === "ident") {
			name = t.text;
			t = lx.next();
		}
		if (t?.text !== "{") {
			lx.pos = save;
			return false;
		}
		const end = lx.anttBlock(t.start);
		add({ kind: "clause", owner: fnOwner, clause: label, name, start: keyword.start, end });
		return true;
	};

	const ghost = (keyword: Token, fnOwner: string | undefined): boolean => {
		const save = lx.pos;
		const t = lx.next();
		if (t?.text === "{") {
			const end = lx.anttBlock(t.start);
			let stop = end;
			const semi = lx.peek();
			if (semi?.text === ";") {
				lx.next();
				stop = semi.end;
			}
			add({
				kind: "ghost-imports",
				owner: fnOwner,
				clause: undefined,
				name: undefined,
				start: keyword.start,
				end: stop,
			});
			return true;
		}
		const sep = lx.peek()?.text;
		if (t?.kind === "ident" && (sep === ":" || sep === "=")) {
			lx.next();
			const open = lx.next();
			if (open?.text === "{") {
				const end = lx.anttBlock(open.start);
				let stop = end;
				if (lx.peek()?.text === "=") {
					const save2 = lx.pos;
					lx.next();
					const value = lx.next();
					if (value?.text === "{") stop = lx.anttBlock(value.start);
					else lx.pos = save2;
				}
				if (lx.peek()?.text === ";") stop = lx.next()?.end ?? stop;
				add({
					kind: "clause",
					owner: fnOwner,
					clause: "ghost",
					name: t.text,
					start: keyword.start,
					end: stop,
				});
				return true;
			}
		}
		lx.pos = save;
		return false;
	};

	const fn = (keyword: Token) => {
		const nameTok = lx.next();
		if (nameTok?.kind !== "ident") throw new ExtractError(`Expected a function name after fn`);
		const parent = owner();
		const path = parent ? `${parent}::${nameTok.text}` : nameTok.text;
		flushAttributes(path);
		const before = /(?:(?:pub(?:\s*\([^)]*\))?|async|unsafe|const|default|extern(?:\s*"[^"]*")?)\s+)*$/.exec(
			source.slice(Math.max(0, keyword.start - 200), keyword.start),
		);
		const sigStart = keyword.start - (before?.[0].length ?? 0);
		let sigEnd = nameTok.end;
		let depth = 0;
		for (;;) {
			const t = lx.next();
			if (!t) throw new ExtractError(`fn ${path} has no body or ;`);
			if (t.kind === "ident" && depth === 0 && clauseKeywords.has(t.text) && clause(t, path)) continue;
			if (t.kind === "ident" && depth === 0 && t.text === "ghost" && ghost(t, path)) continue;
			if (t.kind === "punct") {
				if (t.text === "{" && depth > 0) {
					lx.bracketed(t);
					sigEnd = lx.pos;
					continue;
				}
				const angle =
					source[t.end] !== "=" &&
					!/[-=]/.test(source[t.start - 1] ?? "") &&
					!(t.text === "<" && isShift(source, t.start));
				if (t.text === "(" || t.text === "[" || (t.text === "<" && angle)) depth++;
				else if (t.text === ")" || t.text === "]" || (t.text === ">" && angle)) depth--;
				if (depth < 0 || (t.text === "}" && depth === 0)) {
					lx.pos = t.start;
					regions.push({
						kind: "signature",
						owner: path,
						clause: undefined,
						name: undefined,
						start: sigStart,
						end: sigEnd,
						text: collapse(source.slice(sigStart, sigEnd)),
					});
					return;
				} else if (depth === 0 && (t.text === "{" || t.text === ";")) {
					const sig = collapse(source.slice(sigStart, sigEnd));
					regions.push({
						kind: "signature",
						owner: path,
						clause: undefined,
						name: undefined,
						start: sigStart,
						end: sigEnd,
						text: sig,
					});
					if (t.text === "{") scopes.push({ label: nameTok.text, fn: true });
					return;
				}
			}
			if (!(t.kind === "ident" && clauseKeywords.has(t.text))) sigEnd = t.end;
		}
	};

	for (;;) {
		const t = lx.next();
		if (!t) break;
		if (t.kind === "punct" && t.text === "#") {
			const bang = lx.peek()?.text === "!";
			if (bang) lx.next();
			const open = lx.next();
			if (open?.text !== "[") continue;
			const end = lx.bracketed(open);
			const region: Region = {
				kind: bang ? "inner-attribute" : "attribute",
				owner: owner(),
				clause: undefined,
				name: undefined,
				start: t.start,
				end,
				text: source.slice(t.start, end),
			};
			if (bang) regions.push(region);
			else pendingAttributes.push(region);
			continue;
		}
		if (t.kind === "ident") {
			if (t.text === "fn" && lx.peek()?.kind === "ident") {
				fn(t);
				continue;
			}
			if (clauseKeywords.has(t.text) && inFn() && clause(t, owner())) continue;
			if (t.text === "ghost" && ghost(t, owner())) continue;
			if (t.text === "prove" && lx.peek()?.text === "!") {
				const save = lx.pos;
				lx.next();
				const open = lx.next();
				if (open?.text === "{") {
					lx.anttBlock(open.start);
					continue;
				}
				lx.pos = save;
			}
			if (scopeKeywords.has(t.text) && !inFn()) {
				const start = t.start;
				let end = t.end;
				for (;;) {
					const p = lx.peek();
					if (!p || p.text === "{" || p.text === ";") break;
					end = lx.next()?.end ?? end;
				}
				pendingScopeLabel = collapse(source.slice(start, end));
				flushAttributes(pendingScopeLabel);
				continue;
			}
			continue;
		}
		if (t.kind === "punct") {
			if (t.text === "{") {
				scopes.push({ label: pendingScopeLabel, fn: false });
				pendingScopeLabel = undefined;
			} else if (t.text === "}") {
				if (!scopes.pop()) throw new ExtractError(`Unbalanced } at offset ${t.start}`);
				flushAttributes(owner());
			} else if (t.text === ";") {
				pendingScopeLabel = undefined;
				flushAttributes(owner());
			}
		}
	}
	if (scopes.length > 0) throw new ExtractError("Unclosed { at the end of the file");
	flushAttributes(owner());
	return regions;
}

export function clauseNameForKey(key: string): string {
	return key
		.toLowerCase()
		.replace(/[^a-z0-9]+/g, "_")
		.replace(/^_+|_+$/g, "");
}
