import { createHash } from "node:crypto";
import { existsSync } from "node:fs";
import { readdir, readFile, stat } from "node:fs/promises";
import { join, relative, sep } from "node:path";
import type { Config } from "@/schemas/store";
import { clauseNameForKey, ExtractError, extractRegions, type Region } from "./rattle";

export function sha256(text: string): string {
	return `sha256:${createHash("sha256").update(text).digest("hex")}`;
}

export function configHash(config: Config): string {
	return sha256(JSON.stringify(config.source));
}

export interface ScannedFile {
	crate: string;
	path: string;
	kind: "rattle" | "whole";
	text: string;
	regions: Region[];
	error: string | undefined;
}

export interface Scan {
	files: Map<string, ScannedFile>;
}

const skipDirs = new Set([".git", "node_modules", ".reqproof"]);

async function walk(root: string, dir: string, out: string[]): Promise<void> {
	for (const entry of await readdir(dir, { withFileTypes: true })) {
		if (entry.isDirectory()) {
			if (skipDirs.has(entry.name) || entry.name.startsWith("bazel-")) continue;
			await walk(root, join(dir, entry.name), out);
		} else if (entry.isFile()) out.push(relative(root, join(dir, entry.name)).split(sep).join("/"));
	}
}

export function crateOf(config: Config, path: string): string | undefined {
	return config.crates
		.map((c) => c.replace(/\/+$/, ""))
		.filter((c) => path === c || path.startsWith(`${c}/`))
		.sort((a, b) => b.length - a.length)[0];
}

export function classify(crate: string, path: string): "rattle" | "whole" | undefined {
	const inCrate = path.slice(crate.length + 1);
	if (inCrate.startsWith("specs/")) return "whole";
	if (!inCrate.includes("/") && /^(BUILD|BUILD\.bazel|.*\.bzl)$/.test(inCrate)) return "whole";
	if (path.endsWith(".rt")) return "rattle";
	return undefined;
}

export function scanText(crate: string, path: string, kind: "rattle" | "whole", text: string): ScannedFile {
	if (kind === "whole") return { crate, path, kind, text, regions: [], error: undefined };
	try {
		return { crate, path, kind, text, regions: extractRegions(text), error: undefined };
	} catch (e) {
		if (!(e instanceof ExtractError)) throw e;
		return { crate, path, kind, text, regions: [], error: e.message };
	}
}

export async function scanCrates(root: string, config: Config): Promise<Scan> {
	const files = new Map<string, ScannedFile>();
	for (const crate of config.crates.map((c) => c.replace(/\/+$/, ""))) {
		const dir = join(root, crate);
		if (!existsSync(dir) || !(await stat(dir)).isDirectory()) {
			throw new ExtractError(`The crate ${crate} in .reqproof/config.json is not a folder`);
		}
		const paths: string[] = [];
		await walk(root, dir, paths);
		for (const path of paths.sort()) {
			if (crateOf(config, path) !== crate) continue;
			const kind = classify(crate, path);
			if (kind) files.set(path, scanText(crate, path, kind, await readFile(join(root, path), "utf8")));
		}
	}
	return { files };
}

export interface Chain {
	clause: string;
	regions: Record<string, string>;
	texts: Record<string, string>;
	errors: string[];
}

function regionLabel(r: Region): string {
	return `${r.kind}${r.clause ? `:${r.clause}` : ""}${r.name ? ` ${r.name}` : ""}`;
}

export interface ClauseOwner {
	crate: string;
	file: string;
	owner: string;
}

export function clauseOwners(scan: Scan, key: string): ClauseOwner[] {
	const clause = clauseNameForKey(key);
	const out = new Map<string, ClauseOwner>();
	for (const f of scan.files.values()) {
		for (const r of f.regions) {
			if (r.kind === "clause" && r.name === clause && r.owner !== undefined) {
				out.set(`${f.path}#${r.owner}`, { crate: f.crate, file: f.path, owner: r.owner });
			}
		}
	}
	return [...out.values()];
}

export function chainFor(scan: Scan, key: string): Chain {
	const clause = clauseNameForKey(key);
	const chain: Chain = { clause, regions: {}, texts: {}, errors: [] };
	const found = clauseOwners(scan, key);
	const owners = new Set(found.map((o) => `${o.file}#${o.owner}`));
	const crates = new Set(found.map((o) => o.crate));
	for (const f of scan.files.values()) {
		if (f.error && (crates.size === 0 || crates.has(f.crate))) chain.errors.push(`${f.path}: ${f.error}`);
	}
	if (owners.size === 0) {
		chain.errors.push(`No function has a clause named ${clause} (write ensures ${clause} { .. } for ${key})`);
		return chain;
	}
	const add = (id: string, text: string) => {
		let unique = id;
		for (let n = 2; unique in chain.regions; n++) unique = `${id} @${n}`;
		chain.regions[unique] = sha256(text);
		chain.texts[unique] = text;
	};
	for (const f of scan.files.values()) {
		if (!crates.has(f.crate)) continue;
		if (f.kind === "whole") {
			add(f.path, f.text);
			continue;
		}
		for (const r of f.regions) {
			const owned =
				r.owner !== undefined &&
				[...owners].some((o) => o === `${f.path}#${r.owner}` || `${f.path}#${r.owner}`.startsWith(`${o}::`));
			const fileWide = r.kind === "inner-attribute" || r.kind === "ghost-imports";
			if (owned || fileWide) add(`${f.path}#${r.owner ?? ""}#${regionLabel(r)}`, r.text);
		}
	}
	return chain;
}

export function chainHash(regions: Record<string, string>): string {
	return sha256(
		JSON.stringify(
			Object.keys(regions)
				.sort()
				.map((k) => [k, regions[k]]),
		),
	);
}

export interface Drift {
	changed: string[];
	added: string[];
	removed: string[];
}

export function diffRegions(signed: Record<string, string>, now: Record<string, string>): Drift {
	const drift: Drift = { changed: [], added: [], removed: [] };
	for (const [id, hash] of Object.entries(now)) {
		if (!(id in signed)) drift.added.push(id);
		else if (signed[id] !== hash) drift.changed.push(id);
	}
	for (const id of Object.keys(signed)) if (!(id in now)) drift.removed.push(id);
	return drift;
}
