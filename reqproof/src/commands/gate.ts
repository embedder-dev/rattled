import { existsSync } from "node:fs";
import { chmod, mkdir, readFile, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { decideEdit, parseHookInput, proposedWrite } from "@/gate/edit";
import { findStoreRoot, Store } from "@/store/store";
import { type Command, CommandFailed, UsageError } from "./types";

export const hookMatcher = "Edit|MultiEdit|Write|NotebookEdit";
const hookMarker = "# reqproof pre-commit hook";

async function checkEdit({ cwd, out, host }: Parameters<Command["run"]>[0]): Promise<void> {
	try {
		const input = parseHookInput(await host.readStdin());
		const write = await proposedWrite(input, cwd);
		if (!write) return;
		const root = findStoreRoot(dirname(write.path)) ?? findStoreRoot(input.cwd ?? cwd);
		if (!root) return;
		const decision = await decideEdit(await Store.open(root), write);
		if (out.json) out.data(decision);
		if (!decision.allow) throw new CommandFailed(decision.reason, 2);
	} catch (e) {
		if (e instanceof CommandFailed) throw e;
		throw new CommandFailed(
			`reqproof couldn't check this edit, so it refuses it: ${(e as Error).message}`,
			2,
		);
	}
}

async function install({ cwd, args, out }: Parameters<Command["run"]>[0]): Promise<void> {
	const { values } = parseArgs({ args, options: { command: { type: "string" } }, allowPositionals: true });
	const command = values.command ?? "reqproof";
	const store = await Store.open(cwd);

	const settingsPath = join(store.root, ".claude", "settings.json");
	const settings = existsSync(settingsPath) ? JSON.parse(await readFile(settingsPath, "utf8")) : {};
	settings.hooks ??= {};
	settings.hooks.PreToolUse ??= [];
	// Claude Code blocks an edit only on exit 2. Any other failure, such as reqproof missing from PATH, would let it through.
	const hookCommand = `${command} gate check-edit || exit 2`;
	const failsOpen = `${command} gate check-edit`;
	let present = false;
	let changed = false;
	for (const entry of settings.hooks.PreToolUse) {
		for (const hook of entry?.hooks ?? []) {
			if (hook?.command === failsOpen) {
				hook.command = hookCommand;
				changed = true;
			}
			if (hook?.command === hookCommand) present = true;
		}
	}
	if (!present) {
		settings.hooks.PreToolUse.push({
			matcher: hookMatcher,
			hooks: [{ type: "command", command: hookCommand }],
		});
		changed = true;
	}
	if (changed) {
		await mkdir(dirname(settingsPath), { recursive: true });
		await writeFile(settingsPath, `${JSON.stringify(settings, null, 2)}\n`);
	}

	const proc = Bun.spawn(["git", "rev-parse", "--git-path", "hooks"], {
		cwd: store.root,
		stdout: "pipe",
		stderr: "ignore",
	});
	const hooksDir = (await new Response(proc.stdout).text()).trim();
	let preCommit: string | undefined;
	if ((await proc.exited) === 0 && hooksDir) {
		preCommit = resolve(store.root, hooksDir, "pre-commit");
		if (existsSync(preCommit) && !(await readFile(preCommit, "utf8")).includes(hookMarker)) {
			throw new CommandFailed(
				`${preCommit} exists and isn't reqproof's. Add "${command} verify" to it by hand.`,
			);
		}
		await mkdir(dirname(preCommit), { recursive: true });
		await writeFile(preCommit, `#!/bin/sh\n${hookMarker}\nexec ${command} verify\n`);
		await chmod(preCommit, 0o755);
	}
	if (out.json) out.data({ ok: true, settings: settingsPath, preCommit: preCommit ?? null });
	else {
		out.print(`${changed ? "Added the edit hook to" : "Already in"} ${settingsPath}`);
		out.print(preCommit ? `Wrote ${preCommit}` : "Not a git repository, so no pre-commit hook");
	}
}

export const gateCommand: Command = {
	name: "gate",
	summary: "The edit gate: check-edit for Claude Code's PreToolUse hook, install to set up the hooks",
	usage: "reqproof gate check-edit < hook-input.json | reqproof gate install [--command CMD]",
	async run(ctx) {
		const [verb, ...rest] = ctx.args;
		if (verb === "check-edit") return checkEdit({ ...ctx, args: rest });
		if (verb === "install") return install({ ...ctx, args: rest });
		throw new UsageError("gate takes check-edit or install");
	},
};
