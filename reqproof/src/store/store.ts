import { existsSync } from "node:fs";
import { appendFile, copyFile, mkdir, readdir, readFile, rename, rm, writeFile } from "node:fs/promises";
import { basename, dirname, join, resolve } from "node:path";
import type { z } from "zod";
import { defaultExtractOptions, type ExtractOptions } from "@/reqif/requirements";
import {
	type Config,
	configSchema,
	type HistoryEvent,
	historyEventSchema,
	type Signoff,
	type StoredRequirement,
	signoffSchema,
	storedRequirementSchema,
	storeSchemaVersion,
	type Triage,
	triageSchema,
} from "@/schemas/store";

export const storeDirName = ".reqproof";

export class StoreError extends Error {}

export function fileNameForKey(key: string): string {
	if (!/^[A-Za-z0-9][A-Za-z0-9._-]*$/.test(key) || key.includes("..")) {
		throw new StoreError(
			`The key "${key}" can't name a file. Keys may use letters, digits, ".", "_" and "-".`,
		);
	}
	return `${key}.json`;
}

async function readJson<S extends z.ZodType>(path: string, schema: S): Promise<z.infer<S>> {
	const text = await readFile(path, "utf8");
	const parsed = schema.safeParse(JSON.parse(text));
	if (!parsed.success) throw new StoreError(`${path} is not valid: ${parsed.error.message}`);
	return parsed.data;
}

async function writeJson(path: string, value: unknown): Promise<void> {
	await mkdir(dirname(path), { recursive: true });
	const tmp = `${path}.tmp`;
	await writeFile(tmp, `${JSON.stringify(value, null, 2)}\n`);
	await rename(tmp, path);
}

export function findStoreRoot(cwd: string): string | undefined {
	let dir = resolve(cwd);
	for (;;) {
		if (existsSync(join(dir, storeDirName, "config.json"))) return dir;
		const parent = dirname(dir);
		if (parent === dir) return undefined;
		dir = parent;
	}
}

export class Store {
	private constructor(
		readonly root: string,
		readonly config: Config,
	) {}

	get dir(): string {
		return join(this.root, storeDirName);
	}

	static async init(root: string, config: Partial<Config["source"]> = {}): Promise<Store> {
		const path = join(root, storeDirName, "config.json");
		if (existsSync(path)) throw new StoreError(`${path} already exists`);
		const full: Config = {
			schemaVersion: storeSchemaVersion,
			source: { ...defaultExtractOptions, ...config },
			signers: [],
			crates: [],
		};
		await writeJson(path, configSchema.parse(full));
		return new Store(root, full);
	}

	static async open(cwd: string): Promise<Store> {
		const root = findStoreRoot(cwd);
		if (!root) throw new StoreError(`No ${storeDirName}/ here or above. Run reqproof init first.`);
		const config = await readJson(join(root, storeDirName, "config.json"), configSchema);
		return new Store(root, config);
	}

	async writeConfig(config: Config): Promise<void> {
		await writeJson(join(this.dir, "config.json"), configSchema.parse(config));
		(this as { config: Config }).config = config;
	}

	private signoffPath(key: string): string {
		return join(this.dir, "signoffs", fileNameForKey(key));
	}

	async signoff(key: string): Promise<Signoff | undefined> {
		const path = this.signoffPath(key);
		return existsSync(path) ? readJson(path, signoffSchema) : undefined;
	}

	async signoffs(): Promise<Signoff[]> {
		const dir = join(this.dir, "signoffs");
		if (!existsSync(dir)) return [];
		const names = (await readdir(dir)).filter((n) => n.endsWith(".json")).sort();
		return Promise.all(names.map((n) => readJson(join(dir, n), signoffSchema)));
	}

	async writeSignoff(s: Signoff): Promise<void> {
		await writeJson(this.signoffPath(s.key), signoffSchema.parse(s));
	}

	extractOptions(): ExtractOptions {
		return this.config.source;
	}

	private requirementPath(key: string): string {
		return join(this.dir, "requirements", fileNameForKey(key));
	}

	private triagePath(key: string): string {
		return join(this.dir, "triage", fileNameForKey(key));
	}

	async requirements(): Promise<StoredRequirement[]> {
		const dir = join(this.dir, "requirements");
		if (!existsSync(dir)) return [];
		const names = (await readdir(dir)).filter((n) => n.endsWith(".json")).sort();
		const out = await Promise.all(names.map((n) => readJson(join(dir, n), storedRequirementSchema)));
		return out.sort((a, b) => a.order - b.order || (a.key < b.key ? -1 : 1));
	}

	async requirement(key: string): Promise<StoredRequirement | undefined> {
		const path = this.requirementPath(key);
		return existsSync(path) ? readJson(path, storedRequirementSchema) : undefined;
	}

	async writeRequirement(r: StoredRequirement): Promise<void> {
		await writeJson(this.requirementPath(r.key), storedRequirementSchema.parse(r));
	}

	async triage(key: string): Promise<Triage | undefined> {
		const path = this.triagePath(key);
		return existsSync(path) ? readJson(path, triageSchema) : undefined;
	}

	async writeTriage(t: Triage): Promise<void> {
		await writeJson(this.triagePath(t.key), triageSchema.parse(t));
	}

	async history(): Promise<HistoryEvent[]> {
		const path = join(this.dir, "history.jsonl");
		if (!existsSync(path)) return [];
		const lines = (await readFile(path, "utf8")).split("\n").filter((l) => l.trim() !== "");
		return lines.map((l, i) => {
			const parsed = historyEventSchema.safeParse(JSON.parse(l));
			if (!parsed.success)
				throw new StoreError(`history.jsonl line ${i + 1} is not valid: ${parsed.error.message}`);
			return parsed.data;
		});
	}

	async record(event: HistoryEvent): Promise<void> {
		await mkdir(this.dir, { recursive: true });
		await appendFile(join(this.dir, "history.jsonl"), `${JSON.stringify(historyEventSchema.parse(event))}\n`);
	}

	async saveSource(file: string): Promise<string> {
		const dir = join(this.dir, "source");
		await rm(dir, { recursive: true, force: true });
		await mkdir(dir, { recursive: true });
		const target = join(dir, basename(file));
		await copyFile(file, target);
		return target;
	}
}
