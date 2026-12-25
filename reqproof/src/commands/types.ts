export interface Output {
	json: boolean;
	print(text: string): void;
	error(text: string): void;
	data(value: unknown): void;
}

export class UsageError extends Error {}

export class CommandFailed extends Error {
	constructor(
		message: string,
		readonly exitCode = 1,
		readonly reported = false,
	) {
		super(message);
	}
}

import type { Host } from "@/host";

export interface CommandContext {
	cwd: string;
	args: string[];
	out: Output;
	now: () => Date;
	host: Host;
}

export interface Command {
	name: string;
	summary: string;
	usage: string;
	run(ctx: CommandContext): Promise<void>;
}
