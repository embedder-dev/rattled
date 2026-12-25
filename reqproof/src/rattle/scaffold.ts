import { clauseNameForKey } from "@/gate/rattle";
import type { StoredRequirement } from "@/schemas/store";

export const specImports = `from Prim.Native.Nat use suc, zero
from RattleGenerated.Prelude use
    Bool, Err, List, None, Ok, Option, Result, Some, [], bit_and, bit_or, bit_xor, cond, drop, eqb, false,
    inl, inr, leb, length, ltb, max, min, not, pos, refl, take, true, ℕ, ℤ, ⊤, ◌%◌, ◌&&◌, ◌*◌, ◌*ℤ◌, ◌++◌,
    ◌+◌, ◌+ℤ◌, ◌-◌, ◌-ℤ◌, ◌/◌, ◌<◌, ◌<ℤ◌, ◌>◌, ◌^◌, ◌||◌, ◌↔◌, ◌∷◌, ◌≡◌, ◌≢◌, ◌≤◌, ◌≤ℤ◌, ◌≥◌, ◌⊎◌
from native.List use get_elem?, get_or, length
from std.List use map`;

export function specModuleName(key: string): string {
	const name = key.replace(/[^A-Za-z0-9]/g, "");
	return /^[A-Za-z]/.test(name) ? name : `R${name}`;
}

export function specFile(requirement: StoredRequirement): string {
	const clause = clauseNameForKey(requirement.key);
	const text = requirement.text
		.split("\n")
		.map((l) => `-- ${l}`.trimEnd())
		.join("\n");
	return `-- ${requirement.key}: ${requirement.title}
-- codebeamer item ${requirement.identifier}, content ${requirement.hash.slice(0, 19)}
--
${text}
--
-- Written by reqproof scaffold. State the requirement as computable \`abbrev pub\` definitions that
-- return Bool, so test vectors can run on them, and define the clause's claim from those (plan
-- decision 5). The function's contract then says \`ensures ${clause} { .. }\` in their terms.
-- Once signed, this file can't change without a new sign-off.

${specImports}

abbrev pub ${clause}_holds : ℕ → Bool
${clause}_holds _ = true
`;
}

export function libLines(module: string): string[] {
	return [`pub mod ${module}`, `pub from ${module} use *`];
}

export function addToLib(lib: string, module: string): string {
	const wanted = libLines(module).filter((l) => !lib.split("\n").some((have) => have.trim() === l));
	if (wanted.length === 0) return lib;
	const lines = lib === "" ? [] : lib.split("\n");
	let at = 0;
	while (at < lines.length && ((lines[at] as string).startsWith("--") || (lines[at] as string).trim() === ""))
		at++;
	while (at < lines.length && /^pub (mod|from) /.test(lines[at] as string)) at++;
	lines.splice(at, 0, ...wanted, ...(at < lines.length && (lines[at] as string).trim() !== "" ? [""] : []));
	const out = lines.join("\n");
	return out.endsWith("\n") ? out : `${out}\n`;
}
