import { createInterface } from "node:readline/promises";
import type { Signer } from "@/schemas/store";

export interface Host {
	interactive(): boolean;
	ask(question: string): Promise<string>;
	gitIdentity(cwd: string): Promise<Signer | undefined>;
	gitHead(cwd: string): Promise<string | undefined>;
	readStdin(): Promise<string>;
	exec(command: string[], cwd: string): Promise<ExecResult>;
}

export interface ExecResult {
	code: number;
	stdout: string;
	stderr: string;
}

async function git(cwd: string, ...args: string[]): Promise<string | undefined> {
	try {
		const proc = Bun.spawn(["git", ...args], { cwd, stdout: "pipe", stderr: "ignore" });
		const text = (await new Response(proc.stdout).text()).trim();
		return (await proc.exited) === 0 && text !== "" ? text : undefined;
	} catch {
		return undefined;
	}
}

export const agentEnvironmentVariables = ["CI", "CLAUDECODE", "CLAUDE_CODE_ENTRYPOINT", "GITHUB_ACTIONS"];

export const realHost: Host = {
	interactive() {
		if (agentEnvironmentVariables.some((v) => process.env[v])) return false;
		return Boolean(process.stdin.isTTY && process.stdout.isTTY);
	},
	async ask(question) {
		const rl = createInterface({ input: process.stdin, output: process.stdout });
		try {
			return await rl.question(question);
		} finally {
			rl.close();
		}
	},
	async gitIdentity(cwd) {
		const email = await git(cwd, "config", "user.email");
		const name = await git(cwd, "config", "user.name");
		return email ? { name: name ?? email, email } : undefined;
	},
	gitHead: (cwd) => git(cwd, "rev-parse", "HEAD"),
	async readStdin() {
		return await new Response(Bun.stdin.stream()).text();
	},
	async exec(command, cwd) {
		const proc = Bun.spawn(command, { cwd, stdout: "pipe", stderr: "pipe", stdin: "ignore" });
		const [stdout, stderr, code] = await Promise.all([
			new Response(proc.stdout).text(),
			new Response(proc.stderr).text(),
			proc.exited,
		]);
		return { code, stdout, stderr };
	},
};
