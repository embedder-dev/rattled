import { describe, expect, test } from "bun:test";
import { cp, mkdir, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { strFromU8, unzipSync, zipSync } from "fflate";
import { recordEvidence } from "@/evidence/records";
import { chainHash } from "@/gate/chain";
import { parseReqif } from "@/reqif/model";
import { extractRequirements } from "@/reqif/requirements";
import type { EvidenceRecord } from "@/schemas/evidence";
import { Store } from "@/store/store";
import { type FakeHost, fakeHost, fixtures, runIn, tempDir } from "./helpers";

const source = await readFile(join(fixtures, "safety-monitor.reqif"), "utf8");

interface Project {
	dir: string;
	host: FakeHost;
	run: (...argv: string[]) => ReturnType<typeof runIn>;
	ok: (...argv: string[]) => Promise<string>;
	edit: (path: string, from: string, to: string) => Promise<void>;
}

async function project(file = "v1.reqif", text: string | Uint8Array = source): Promise<Project> {
	const dir = await tempDir();
	await writeFile(join(dir, file), text);
	await cp(join(fixtures, "monitor"), join(dir, "monitor"), { recursive: true });
	await writeFile(join(dir, "MODULE.bazel"), 'module(name = "demo")\n');
	const host = fakeHost();
	let tick = 0;
	const run = (...argv: string[]) => runIn(dir, argv, new Date(Date.UTC(2026, 11, 20, 12, tick++)), host);
	const ok = async (...argv: string[]) => {
		const r = await run(...argv);
		if (r.code !== 0) throw new Error(`${argv.join(" ")}: ${r.stderr}`);
		return r.stdout;
	};
	const edit = async (path: string, from: string, to: string) => {
		const t = await readFile(join(dir, path), "utf8");
		await writeFile(join(dir, path), t.replace(from, to));
	};
	await ok("init", "--key", "Requirement ID");
	await ok("import", file);
	await ok("crates", "add", "monitor");
	return { dir, host, run, ok, edit };
}

async function signed(text?: string): Promise<Project> {
	const p = await project("v1.reqif", text);
	await p.ok("triage", "set", "SR-042", "--class", "provable-now", "--rationale", "A range check");
	p.host.tty = true;
	p.host.answers = ["yes", "SR-042"];
	await p.ok("signers", "add", "Bob Wei", "bob@example.com");
	await p.ok("signoff", "SR-042");
	p.host.tty = false;
	return p;
}

async function prove(p: Project, overrides: Partial<EvidenceRecord> = {}): Promise<void> {
	const store = await Store.open(p.dir);
	const signoff = await store.signoff("SR-042");
	const requirement = await store.requirement("SR-042");
	if (!signoff || !requirement) throw new Error("not signed");
	const { files: _, ...rest } = overrides;
	await recordEvidence(store, "SR-042", {
		kind: "proof",
		result: "passed",
		at: "2026-12-20T13:00:00.000Z",
		target: "x86_64-linux (host)",
		label: "//monitor:monitor",
		artifactSha256: `sha256:${"ab".repeat(32)}`,
		axioms: [],
		notes: [],
		toolVersions: { rattle: "3354bcb8", bazel: "8.4.2" },
		gitHead: "0123456789abcdef0123456789abcdef01234567",
		requirementHash: requirement.hash,
		chainHash: chainHash(signoff.regions),
		files: [{ name: "verdict.log", content: "monitor: proved\n" }],
		...rest,
	});
}

async function exported(p: Project, ...flags: string[]) {
	const result = JSON.parse(await p.ok("export", "--json", ...flags));
	const text = await readFile(result.out, "utf8");
	return { result, text, model: parseReqif(text) };
}

function owned(text: string, key: string): Record<string, string> {
	const reqs = extractRequirements(parseReqif(text), {
		keyAttribute: "Requirement ID",
		titleAttributes: ["ReqIF.Name"],
		textAttributes: ["ReqIF.Text"],
		hashIgnore: [],
	});
	const r = reqs.find((q) => q.key === key);
	if (!r) throw new Error(`no ${key}`);
	return Object.fromEntries(
		Object.entries(r.fields).map(([name, f]) => [
			name,
			Array.isArray(f.value) ? f.value.join(", ") : f.kind === "xhtml" ? f.text : f.value,
		]),
	);
}

describe("export", () => {
	test("writes every reqproof attribute and leaves codebeamer's content alone", async () => {
		const p = await project();
		const { result, text } = await exported(p);
		expect(result.changed).toHaveLength(6);
		expect(result.definitionsAdded).toHaveLength(12);
		expect(owned(text, "SR-042").VerificationStatus).toBe("Not verified");

		const outLines = text.split("\n");
		let at = 0;
		for (const line of source.split("\n")) {
			if (line.includes("<SPEC-OBJECT ")) continue;
			const found = outLines.indexOf(line, at);
			expect(found).toBeGreaterThanOrEqual(at);
			at = found + 1;
		}

		await p.ok("import", "reqproof-export.reqif");
		const status = JSON.parse(await p.ok("status", "--json")).requirements;
		expect(status.every((r: { state: string }) => r.state === "untriaged")).toBe(true);
		const history = (await readFile(join(p.dir, ".reqproof/history.jsonl"), "utf8")).trim().split("\n");
		expect(JSON.parse(history.at(-1) ?? "{}").changed).toEqual([]);
	});

	test("a second export of an unchanged store changes nothing", async () => {
		const p = await project();
		await exported(p);
		await p.ok("import", "reqproof-export.reqif");
		const again = await exported(p, "--out", "second.reqif");
		expect(again.result.changed).toEqual([]);
		expect(again.result.definitionsAdded).toEqual([]);
		expect(again.text).toBe(await readFile(join(p.dir, "reqproof-export.reqif"), "utf8"));
	});

	test("triage and open questions go back to the owner", async () => {
		const p = await project();
		await p.ok(
			"triage",
			"set",
			"SR-043",
			"--class",
			"needs-clarification",
			"--rationale",
			"Unclear",
			"--question",
			"Is the 10 ms measured from the sample or the edge?",
			"--question",
			"Which reset clears it?",
		);
		const { text } = await exported(p);
		const v = owned(text, "SR-043");
		expect(v.TriageClass).toBe("needs-clarification");
		expect(v.OpenQuestions).toBe(
			"Is the 10 ms measured from the sample or the edge?\nWhich reset clears it?",
		);
		expect(v.VerificationStatus).toBe("Not verified");

		await writeFile(join(p.dir, "v2.reqif"), source.replace("Trip on overcurrent", "Trip on over-current"));
		await p.ok("triage", "set", "SR-040", "--class", "needs-chip-model", "--rationale", "Needs the ADC");
		await p.ok("import", "v2.reqif");
		expect(owned((await exported(p)).text, "SR-040").VerificationStatus).toBe("Changed since triage");
	});

	test("a signed spec with no verdict is reviewed, not proved", async () => {
		const p = await signed();
		const v = owned((await exported(p)).text, "SR-042");
		expect(v.VerificationStatus).toBe("Reviewed");
		expect(v.SpecSignedBy).toBe("Bob Wei <bob@example.com>");
		expect(v.VerdictId).toBe("");
	});

	test("a verdict on the signed chain is proved, and lists its axioms", async () => {
		const p = await signed();
		await prove(p);
		let v = owned((await exported(p)).text, "SR-042");
		expect(v).toMatchObject({
			VerificationStatus: "Proved",
			VerdictId: "//monitor:monitor@abababababababab",
			Axioms: "none",
			Target: "x86_64-linux (host)",
			ToolVersions: "bazel 8.4.2, rattle 3354bcb8",
			LastVerified: "2026-12-20T13:00:00.000Z",
		});
		await prove(p, { axioms: ["monitor::adc_read : fn() -> u16"] });
		v = owned((await exported(p)).text, "SR-042");
		expect(v.VerificationStatus).toBe("Proved with axioms");
		expect(v.Axioms).toBe("monitor::adc_read : fn() -> u16");
		await prove(p, { result: "failed", at: "2026-12-20T14:00:00.000Z" });
		expect(owned((await exported(p)).text, "SR-042").VerificationStatus).toBe("Proof failed");
	});

	test("check --verdict records what export writes back", async () => {
		const p = await signed();
		p.host.onExec = async () => {
			await mkdir(join(p.dir, "bazel-bin/monitor"), { recursive: true });
			await writeFile(join(p.dir, "bazel-bin/monitor/monitor.verdict.axioms"), "Prim.Axiom.lem\n");
			return { code: 0, stdout: "", stderr: "" };
		};
		await p.ok("check", "SR-042", "--verdict");
		const v = owned((await exported(p)).text, "SR-042");
		expect(v).toMatchObject({
			VerificationStatus: "Proved with axioms",
			VerdictId: "//monitor:monitor",
			Axioms: "Prim.Axiom.lem",
			Target: "x86_64-linux",
			ToolVersions: "rattled 0123456789ab, reqproof 0.1.0",
		});
	});

	test("a verdict on another chain doesn't count", async () => {
		const p = await signed();
		await prove(p, { chainHash: `sha256:${"0".repeat(64)}` });
		expect(owned((await exported(p)).text, "SR-042").VerificationStatus).toBe("Reviewed");
	});

	test("a changed contract revokes the status and clears the sign-off and verdict", async () => {
		const p = await signed();
		await prove(p);
		await p.edit(
			"monitor/src/lib.rt",
			"ensures sr_042 { result ≡ in_range limit }",
			"ensures sr_042 { true }",
		);
		const v = owned((await exported(p)).text, "SR-042");
		expect(v.VerificationStatus).toBe("Sign-off revoked");
		expect(v.SpecSignedBy).toBe("");
		expect(v.VerdictId).toBe("");
		expect(v.Axioms).toBe("");
	});

	test("a requirement edited in codebeamer loses its status", async () => {
		const p = await signed();
		await prove(p);
		await writeFile(join(p.dir, "v2.reqif"), source.replace("12.0 A &#177;", "12.5 A &#177;"));
		await p.ok("import", "v2.reqif");
		expect(owned((await exported(p)).text, "SR-042").VerificationStatus).toBe("Sign-off revoked");
		await p.ok("triage", "set", "SR-042", "--class", "provable-now", "--rationale", "Still a range check");
		const v = owned((await exported(p)).text, "SR-042");
		expect(v.VerificationStatus).toBe("Sign-off revoked");
		expect(v["ReqIF.Text"]).toContain("12.5 A");
	});

	test("bundles hold the record and its files, and the URL points at them", async () => {
		const p = await signed();
		await prove(p);
		const { result, text } = await exported(
			p,
			"--bundles",
			"bundles",
			"--evidence-url",
			"https://evidence.example.com/{key}/{file}",
		);
		expect(owned(text, "SR-042").EvidenceURL).toBe("https://evidence.example.com/SR-042/SR-042-evidence.zip");
		expect(owned(text, "SR-040").EvidenceURL).toBe("");
		const entry = result.requirements.find((r: { key: string }) => r.key === "SR-042");
		const zip = unzipSync(new Uint8Array(await readFile(entry.bundle)));
		expect(Object.keys(zip).sort()).toEqual(["README.txt", "evidence.json", "files/verdict.log"]);
		const manifest = JSON.parse(strFromU8(zip["evidence.json"] as Uint8Array));
		expect(manifest.status).toBe("Proved");
		expect(manifest.signoff.signer.email).toBe("bob@example.com");
		expect(strFromU8(zip["files/verdict.log"] as Uint8Array)).toBe("monitor: proved\n");
		const first = await readFile(entry.bundle);
		await exported(p, "--bundles", "bundles", "--evidence-url", "https://evidence.example.com/{key}/{file}");
		expect(await readFile(entry.bundle)).toEqual(first);
	});

	test("uses codebeamer's own fields when it exports them, choices included", async () => {
		const withField = source
			.replace(
				"</DATATYPES>",
				`  <DATATYPE-DEFINITION-ENUMERATION IDENTIFIER="dt-vs" LAST-CHANGE="2026-12-01T00:00:00.000+01:00" LONG-NAME="Verification status">
          <SPECIFIED-VALUES>
            <ENUM-VALUE IDENTIFIER="vs-none" LAST-CHANGE="2026-12-01T00:00:00.000+01:00" LONG-NAME="Not verified"/>
            <ENUM-VALUE IDENTIFIER="vs-reviewed" LAST-CHANGE="2026-12-01T00:00:00.000+01:00" LONG-NAME="Reviewed"/>
          </SPECIFIED-VALUES>
        </DATATYPE-DEFINITION-ENUMERATION>
      </DATATYPES>`,
			)
			.replace(
				"          </SPEC-ATTRIBUTES>",
				`            <ATTRIBUTE-DEFINITION-ENUMERATION IDENTIFIER="cb-vs" LAST-CHANGE="2026-12-01T00:00:00.000+01:00" LONG-NAME="VerificationStatus" MULTI-VALUED="false">
              <TYPE><DATATYPE-DEFINITION-ENUMERATION-REF>dt-vs</DATATYPE-DEFINITION-ENUMERATION-REF></TYPE>
            </ATTRIBUTE-DEFINITION-ENUMERATION>
            <ATTRIBUTE-DEFINITION-XHTML IDENTIFIER="cb-oq" LAST-CHANGE="2026-12-01T00:00:00.000+01:00" LONG-NAME="OpenQuestions">
              <TYPE><DATATYPE-DEFINITION-XHTML-REF>CB-7f3e9c2a-1b4d-4e8f-9a6c-2d5b8e1f0a37-dt-xhtml</DATATYPE-DEFINITION-XHTML-REF></TYPE>
            </ATTRIBUTE-DEFINITION-XHTML>
          </SPEC-ATTRIBUTES>`,
			);
		const p = await signed(withField);
		await p.ok(
			"triage",
			"set",
			"SR-043",
			"--class",
			"needs-clarification",
			"--rationale",
			"?",
			"--question",
			"A < B?",
		);
		const { text, result } = await exported(p);
		expect(result.definitionsAdded).toHaveLength(10);
		expect(text).toContain("<VALUES><ENUM-VALUE-REF>vs-reviewed</ENUM-VALUE-REF></VALUES>");
		expect(text).toContain("<xhtml:div><xhtml:p>A &lt; B?</xhtml:p></xhtml:div>");
		expect(owned(text, "SR-042").VerificationStatus).toBe("Reviewed");
		expect(owned(text, "SR-043").OpenQuestions).toBe("A < B?");

		await prove(p);
		const r = await p.run("export");
		expect(r.code).toBe(1);
		expect(r.stderr).toContain(
			'VerificationStatus has no choice "Proved"; its choices are Not verified, Reviewed',
		);
	});

	test("refuses a read-only field", async () => {
		const p = await project(
			"v1.reqif",
			source.replace(
				"          </SPEC-ATTRIBUTES>",
				`            <ATTRIBUTE-DEFINITION-STRING IDENTIFIER="cb-t" IS-EDITABLE="false" LAST-CHANGE="2026-12-01T00:00:00.000+01:00" LONG-NAME="Target">
              <TYPE><DATATYPE-DEFINITION-STRING-REF>CB-7f3e9c2a-1b4d-4e8f-9a6c-2d5b8e1f0a37-dt-string</DATATYPE-DEFINITION-STRING-REF></TYPE>
            </ATTRIBUTE-DEFINITION-STRING>
          </SPEC-ATTRIBUTES>`,
			),
		);
		const r = await p.run("export");
		expect(r.code).toBe(1);
		expect(r.stderr).toContain("Target is read-only");
	});

	test("a .reqifz import exports as .reqifz, with its other files kept", async () => {
		const zip = zipSync({
			"export.reqif": new TextEncoder().encode(source),
			"attachments/diagram.png": new Uint8Array([1, 2, 3]),
		});
		const p = await project("v1.reqifz", zip);
		const r = JSON.parse(await p.ok("export", "--json"));
		expect(r.out.endsWith("reqproof-export.reqifz")).toBe(true);
		const files = unzipSync(new Uint8Array(await readFile(r.out)));
		expect(files["attachments/diagram.png"]).toEqual(new Uint8Array([1, 2, 3]));
		expect(strFromU8(files["export.reqif"] as Uint8Array)).toContain('LONG-NAME="VerificationStatus"');
		expect((await p.run("export", "--out", "x.reqif")).code).toBe(2);
	});

	test("evidence shows what export would write", async () => {
		const p = await signed();
		await prove(p);
		const all = JSON.parse(await p.ok("evidence", "--json")).requirements;
		expect(all.map((s: { key: string; status: string }) => [s.key, s.status])).toEqual([
			["SR-040", "Not verified"],
			["SR-041", "Not verified"],
			["SR-042", "Proved"],
			["SR-043", "Not verified"],
			["SR-044", "Not verified"],
			["SR-045", "Not verified"],
		]);
		const one = await p.ok("evidence", "SR-042");
		expect(one).toContain("SR-042  Proved. verdict passed on x86_64-linux (host)");
		expect(one).toContain("SpecSignedBy       Bob Wei <bob@example.com>");
	});
});
