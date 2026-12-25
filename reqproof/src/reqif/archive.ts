import { readFile, writeFile } from "node:fs/promises";
import { strFromU8, strToU8, unzipSync, zipSync } from "fflate";

export interface ReqifSource {
	name: string;
	text: string;
}

export interface ReqifContainer {
	path: string;
	zipped: boolean;
	documents: ReqifSource[];
	others: Record<string, Uint8Array>;
}

export async function readReqifContainer(path: string): Promise<ReqifContainer> {
	const bytes = new Uint8Array(await readFile(path));
	const zipped = bytes[0] === 0x50 && bytes[1] === 0x4b;
	if (!zipped) {
		return {
			path,
			zipped,
			documents: [{ name: path.split("/").pop() ?? path, text: strFromU8(bytes) }],
			others: {},
		};
	}
	const entries = unzipSync(bytes);
	const documents: ReqifSource[] = [];
	const others: Record<string, Uint8Array> = {};
	for (const [name, data] of Object.entries(entries)) {
		if (name.toLowerCase().endsWith(".reqif")) documents.push({ name, text: strFromU8(data) });
		else others[name] = data;
	}
	if (documents.length === 0) throw new Error(`${path} is a ZIP archive with no .reqif file in it`);
	documents.sort((a, b) => (a.name < b.name ? -1 : 1));
	return { path, zipped, documents, others };
}

export async function writeReqifContainer(
	path: string,
	container: Omit<ReqifContainer, "path">,
): Promise<void> {
	if (!container.zipped) {
		const [only, ...rest] = container.documents;
		if (!only || rest.length > 0) throw new Error("A plain .reqif file holds exactly one document");
		await writeFile(path, only.text);
		return;
	}
	const files: Record<string, Uint8Array> = { ...container.others };
	for (const d of container.documents) files[d.name] = strToU8(d.text);
	await writeFile(path, zipSync(files, { level: 6, mtime: new Date("2000-01-01T00:00:00Z") }));
}
