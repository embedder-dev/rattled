import { existsSync } from "node:fs";
import { readFile } from "node:fs/promises";
import { join } from "node:path";
import type { Host } from "@/host";
import { type BazelCrate, label } from "./crate";
import { clausesInGoal, type DevOutput, type Diagnostic, type Goal, parseDevOutput } from "./output";

export interface DevRun {
	command: string[];
	exitCode: number;
	output: DevOutput;
	raw: string;
}

export async function runDev(host: Host, crate: BazelCrate, only: string[] | undefined): Promise<DevRun> {
	const command = ["bazel", "run", label(crate, ".dev")];
	if (only && only.length > 0) command.push("--", ...only.flatMap((o) => ["--only", o]));
	const result = await host.exec(command, crate.workspace);
	const raw = `${result.stdout}${result.stderr}`;
	return { command, exitCode: result.code, output: parseDevOutput(raw), raw };
}

export interface VerdictRun {
	command: string[];
	exitCode: number;
	axioms: string[] | undefined;
	raw: string;
}

export async function runVerdict(host: Host, crate: BazelCrate): Promise<VerdictRun> {
	const command = ["bazel", "build", label(crate)];
	const result = await host.exec(command, crate.workspace);
	const axiomsPath = join(crate.workspace, "bazel-bin", crate.package, `${crate.name}.verdict.axioms`);
	const axioms =
		result.code === 0 && existsSync(axiomsPath)
			? (await readFile(axiomsPath, "utf8"))
					.split("\n")
					.map((l) => l.trim())
					.filter((l) => l !== "")
			: undefined;
	return { command, exitCode: result.code, axioms, raw: `${result.stdout}${result.stderr}` };
}

export interface RequirementGoals {
	goals: (Goal & { function: string | undefined; file: string | undefined })[];
	others: Diagnostic[];
	unrelated: number;
}

function sameFunction(reported: string | undefined, owners: string[]): boolean {
	if (!reported) return false;
	const plain = reported.replace(/::/g, "-");
	return owners.some((o) => {
		const last = o.split("::").pop() ?? o;
		return reported === o || reported === last || plain === o || plain.endsWith(`-${last}`);
	});
}

export function goalsFor(output: DevOutput, clause: string, owners: string[]): RequirementGoals {
	const result: RequirementGoals = { goals: [], others: [], unrelated: 0 };
	for (const d of output.diagnostics) {
		if (d.kind === "other") {
			result.others.push(d);
			continue;
		}
		const mine = sameFunction(d.function, owners);
		for (const g of d.goals) {
			if (mine || clausesInGoal(g.name).includes(clause))
				result.goals.push({ ...g, function: d.function, file: d.file });
			else result.unrelated++;
		}
		if (d.goals.length === 0) {
			if (mine) result.others.push(d);
			else result.unrelated++;
		}
	}
	return result;
}
