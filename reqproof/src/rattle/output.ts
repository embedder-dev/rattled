export interface Goal {
	name: string;
	line: number | undefined;
	claim: string;
	text: string;
}

export interface Diagnostic {
	message: string;
	file: string | undefined;
	line: number | undefined;
	function: string | undefined;
	kind: "unanswered" | "tactic" | "other";
	goals: Goal[];
	text: string;
}

export interface DevOutput {
	passed: boolean;
	diagnostics: Diagnostic[];
}

const locationPattern = /^\s*-->\s+(.+?):(\d+):(\d+)\s*$/;
const goalPattern = /^ {4}goal (\S+?)(?:, line (\d+))? : (.*)$/;

export function parseDevOutput(text: string): DevOutput {
	const lines = text.split("\n");
	const diagnostics: Diagnostic[] = [];
	let current: Diagnostic | undefined;
	let goal: Goal | undefined;
	let passed = false;

	const finish = () => {
		if (current) {
			current.text = current.text.trimEnd();
			for (const g of current.goals) g.text = g.text.trimEnd();
			diagnostics.push(current);
		}
		current = undefined;
		goal = undefined;
	};

	for (const line of lines) {
		if (/ passes its trial/.test(line) || / has no tests to prove\.$/.test(line)) passed = true;
		if (line.startsWith("error: ") || line.startsWith("compiler bug: ")) {
			finish();
			const message = line.replace(/^error: /, "");
			const fn = /^`([^`]+)` has goals that (proofs\/ doesn't answer|its tactic doesn't prove)/.exec(message);
			current = {
				message,
				file: undefined,
				line: undefined,
				function: fn?.[1],
				kind: fn ? (fn[2] === "its tactic doesn't prove" ? "tactic" : "unanswered") : "other",
				goals: [],
				text: `${line}\n`,
			};
			continue;
		}
		if (!current) continue;
		current.text += `${line}\n`;
		const at = locationPattern.exec(line);
		if (at && current.file === undefined) {
			current.file = at[1];
			current.line = Number(at[2]);
			continue;
		}
		const g = goalPattern.exec(line);
		if (g) {
			goal = {
				name: g[1] as string,
				line: g[2] ? Number(g[2]) : undefined,
				claim: g[3] as string,
				text: `${line}\n`,
			};
			current.goals.push(goal);
			continue;
		}
		if (goal && line.startsWith("    ") && !line.startsWith("    goal ")) goal.text += `${line}\n`;
		else if (line.trim() === "") goal = undefined;
	}
	finish();
	return { passed: passed && diagnostics.length === 0, diagnostics };
}

export function clausesInGoal(goal: string): string[] {
	const out: string[] = [];
	const re = /clause-([A-Za-z0-9_]+)/g;
	for (let m = re.exec(goal); m; m = re.exec(goal)) out.push(m[1] as string);
	return out;
}
