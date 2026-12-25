#!/usr/bin/env bun
import { checkCommand } from "@/commands/check";
import { cratesCommand } from "@/commands/crates";
import { evidenceCommand, exportCommand } from "@/commands/export";
import { gateCommand } from "@/commands/gate";
import { importCommand } from "@/commands/import";
import { initCommand } from "@/commands/init";
import { inspectCommand } from "@/commands/inspect";
import { nextCommand } from "@/commands/next";
import { scaffoldCommand } from "@/commands/scaffold";
import { showCommand } from "@/commands/show";
import { signersCommand } from "@/commands/signers";
import { signoffCommand } from "@/commands/signoff";
import { statusCommand } from "@/commands/status";
import { triageCommand } from "@/commands/triage";
import { type Command, CommandFailed, type Output, UsageError } from "@/commands/types";
import { verifyCommand } from "@/commands/verify";
import { type Host, realHost } from "@/host";
import { version } from "@/version";

const commands: Command[] = [
	initCommand,
	importCommand,
	statusCommand,
	showCommand,
	triageCommand,
	nextCommand,
	scaffoldCommand,
	checkCommand,
	cratesCommand,
	signersCommand,
	signoffCommand,
	verifyCommand,
	gateCommand,
	evidenceCommand,
	exportCommand,
	inspectCommand,
];

function makeOutput(json: boolean): Output {
	return {
		json,
		print: (text) => process.stdout.write(`${text}\n`),
		error: (text) => process.stderr.write(`${text}\n`),
		data: (value) => process.stdout.write(`${JSON.stringify(value, null, 2)}\n`),
	};
}

function help(): string {
	const width = Math.max(...commands.map((c) => c.name.length));
	return [
		`reqproof ${version}: requirements to Rattle proofs`,
		"",
		"Commands:",
		...commands.map((c) => `  ${c.name.padEnd(width)}  ${c.summary}`),
		"",
		"Every command takes --json for machine-readable output. reqproof help COMMAND shows its usage.",
	].join("\n");
}

export async function main(
	argv: string[],
	cwd = process.cwd(),
	now = () => new Date(),
	host: Host = realHost,
): Promise<number> {
	const json = argv.includes("--json");
	const args = argv.filter((a) => a !== "--json");
	const out = makeOutput(json);
	const [name, ...rest] = args;

	if (name === "--version" || name === "-V") {
		out.print(version);
		return 0;
	}
	if (!name || name === "help" || name === "--help" || name === "-h") {
		const topic = commands.find((c) => c.name === rest[0]);
		out.print(topic ? `${topic.summary}\n\nUsage: ${topic.usage}` : help());
		return 0;
	}
	const command = commands.find((c) => c.name === name);
	if (!command) {
		out.error(`reqproof: no command "${name}". Run reqproof help.`);
		return 2;
	}
	try {
		await command.run({ cwd, args: rest, out, now, host });
		return 0;
	} catch (e) {
		if (e instanceof CommandFailed && e.reported) return e.exitCode;
		const message = e instanceof Error ? e.message : String(e);
		if (json) out.data({ ok: false, error: message });
		else out.error(`reqproof ${name}: ${message}`);
		if (e instanceof UsageError) {
			out.error(`Usage: ${command.usage}`);
			return 2;
		}
		return e instanceof CommandFailed ? e.exitCode : 1;
	}
}

if (import.meta.main) {
	process.exit(await main(process.argv.slice(2)));
}
