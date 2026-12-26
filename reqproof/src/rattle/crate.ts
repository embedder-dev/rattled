import { existsSync } from "node:fs";
import { readFile } from "node:fs/promises";
import { dirname, join, relative, sep } from "node:path";

export interface BazelCrate {
	path: string;
	workspace: string;
	package: string;
	name: string;
}

export class CrateError extends Error {}

export async function bazelCrate(root: string, crate: string): Promise<BazelCrate> {
	const dir = join(root, crate);
	let workspace = dir;
	while (!existsSync(join(workspace, "MODULE.bazel")) && !existsSync(join(workspace, "WORKSPACE"))) {
		const parent = dirname(workspace);
		if (parent === workspace) throw new CrateError(`No Bazel module (MODULE.bazel) contains ${crate}`);
		workspace = parent;
	}
	const build = ["BUILD.bazel", "BUILD"].map((b) => join(dir, b)).find((b) => existsSync(b));
	if (!build) throw new CrateError(`${crate} has no BUILD.bazel`);
	const names = [
		...(await readFile(build, "utf8")).matchAll(/rattle_(?:library|binary)\(\s*name\s*=\s*"([^"]+)"/g),
	].map((m) => m[1] as string);
	if (names.length !== 1) {
		throw new CrateError(
			`${crate}/BUILD.bazel should have one rattle_library or rattle_binary, and has ${names.length}`,
		);
	}
	return {
		path: crate,
		workspace,
		package: relative(workspace, dir).split(sep).join("/"),
		name: names[0] as string,
	};
}

export function label(crate: BazelCrate, suffix = ""): string {
	return `//${crate.package}:${crate.name}${suffix}`;
}

export function rattleName(owner: string): string | undefined {
	const parts = owner.split("::");
	const out: string[] = [];
	for (const part of parts) {
		const impl = /^impl(?:<.*>)?\s+(.+)$/.exec(part);
		if (impl) {
			const target = (impl[1] as string).trim();
			if (/\bfor\b/.test(target)) return undefined;
			const type = /^([A-Za-z_][A-Za-z0-9_]*)/.exec(target)?.[1];
			if (!type) return undefined;
			out.push("impl", type);
			continue;
		}
		const mod = /^(?:pub(?:\([^)]*\))?\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)$/.exec(part);
		if (mod) {
			out.push(mod[1] as string);
			continue;
		}
		if (/^[A-Za-z_][A-Za-z0-9_]*$/.test(part)) {
			out.push(part);
			continue;
		}
		return undefined;
	}
	return out.join("-");
}
