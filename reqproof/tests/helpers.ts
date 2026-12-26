import { spyOn } from "bun:test";
import { mkdtemp } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { main } from "@/cli";
import type { ExecResult, Host } from "@/host";

export const fixtures = join(import.meta.dir, "fixtures");

export interface Run {
	code: number;
	stdout: string;
	stderr: string;
}

export interface FakeHost extends Host {
	tty: boolean;
	answers: string[];
	stdin: string;
	identity: { name: string; email: string } | undefined;
	asked: string[];
	commands: { command: string[]; cwd: string }[];
	onExec: (command: string[], cwd: string) => ExecResult | Promise<ExecResult>;
}

export function fakeHost(overrides: Partial<FakeHost> = {}): FakeHost {
	const host: FakeHost = {
		tty: false,
		answers: [],
		stdin: "",
		identity: { name: "Bob Wei", email: "bob@example.com" },
		asked: [],
		interactive: () => host.tty,
		ask: async (q) => {
			host.asked.push(q);
			return host.answers.shift() ?? "";
		},
		gitIdentity: async () => host.identity,
		gitHead: async () => "0123456789abcdef0123456789abcdef01234567",
		readStdin: async () => host.stdin,
		commands: [],
		onExec: () => ({ code: 127, stdout: "", stderr: "no bazel in tests" }),
		exec: async (command, cwd) => {
			host.commands.push({ command, cwd });
			return host.onExec(command, cwd);
		},
		...overrides,
	};
	return host;
}

export async function runIn(
	cwd: string,
	argv: string[],
	now = new Date("2026-12-20T12:00:00Z"),
	host: Host = fakeHost(),
): Promise<Run> {
	let stdout = "";
	let stderr = "";
	const out = spyOn(process.stdout, "write").mockImplementation((s) => {
		stdout += String(s);
		return true;
	});
	const err = spyOn(process.stderr, "write").mockImplementation((s) => {
		stderr += String(s);
		return true;
	});
	try {
		const code = await main(argv, cwd, () => now, host);
		return { code, stdout, stderr };
	} finally {
		out.mockRestore();
		err.mockRestore();
	}
}

export async function tempDir(): Promise<string> {
	return mkdtemp(join(tmpdir(), "reqproof-"));
}
