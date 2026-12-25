import { describe, expect, test } from "bun:test";
import { mkdtemp, readFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { readReqifContainer, writeReqifContainer } from "@/reqif/archive";
import { parseReqif, serializeReqif } from "@/reqif/model";
import { defaultExtractOptions, extractRequirements } from "@/reqif/requirements";

const fixture = join(import.meta.dir, "fixtures/safety-monitor.reqif");
const source = await readFile(fixture, "utf8");
const options = { ...defaultExtractOptions, keyAttribute: "Requirement ID" };

describe("ReqIF model", () => {
	test("serializes an unchanged document byte for byte", () => {
		expect(serializeReqif(parseReqif(source))).toBe(source);
	});

	test("reads the header, types and objects", () => {
		const model = parseReqif(source);
		expect(model.header.sourceToolId).toBe("codebeamer");
		expect(model.header.title).toBe("Safety Monitor - System Requirements");
		expect(model.specObjects).toHaveLength(6);
		const type = [...model.specObjectTypes.values()][0];
		expect([...(type?.attributes.values() ?? [])].map((a) => a.longName)).toEqual([
			"ReqIF.ForeignID",
			"ReqIF.Name",
			"ReqIF.Text",
			"Status",
			"Priority",
			"Requirement ID",
			"Modified at",
		]);
		expect(model.hierarchy.map((h) => h.depth)).toEqual([0, 1, 1, 0, 0, 0]);
	});

	test("refuses a document that isn't ReqIF", () => {
		expect(() => parseReqif("<html/>")).toThrow("Not a ReqIF document");
	});
});

describe("requirements", () => {
	test("keys, titles and text come from the configured attributes", () => {
		const reqs = extractRequirements(parseReqif(source), options);
		expect(reqs.map((r) => r.key)).toEqual(["SR-040", "SR-041", "SR-042", "SR-043", "SR-044", "SR-045"]);
		const sr042 = reqs[2];
		expect(sr042?.title).toBe("Trip threshold");
		expect(sr042?.text).toBe(
			"I_trip shall be 12.0 A ± 0.5 A, configurable at build time within 5 A <= I_trip <= 20 A.",
		);
		expect(sr042?.fields.Status).toEqual({ kind: "enumeration", value: ["Approved"] });
		expect(sr042?.fields["ReqIF.Text"]?.value).toBe(
			"<div><p>I_trip shall be 12.0 A ± 0.5 A, configurable at build time within 5 A &lt;= I_trip &lt;= 20 A.</p></div>",
		);
		expect(sr042?.parentIdentifier).toBe(reqs[0]?.identifier);
	});

	test("the default key is codebeamer's item ID", () => {
		const reqs = extractRequirements(parseReqif(source));
		expect(reqs[0]?.key).toBe("1040");
	});

	const hashes = (text: string) =>
		Object.fromEntries(extractRequirements(parseReqif(text), options).map((r) => [r.key, r.hash]));
	const base = hashes(source);

	test("a text edit changes only that requirement's hash", () => {
		const edited = hashes(source.replace("12.0 A &#177; 0.5 A", "11.0 A &#177; 0.5 A"));
		for (const key of Object.keys(base)) {
			if (key === "SR-042") expect(edited[key]).not.toBe(base[key]);
			else expect(edited[key]).toBe(base[key]);
		}
	});

	test("LAST-CHANGE, ignored fields, XHTML prefixes and layout don't change the hash", () => {
		const touched = source
			.replace(/LAST-CHANGE="2026-12-1\dT/g, 'LAST-CHANGE="2027-01-01T')
			.replace(
				/<ATTRIBUTE-VALUE-DATE THE-VALUE="[^"]*"/g,
				'<ATTRIBUTE-VALUE-DATE THE-VALUE="2027-01-01T00:00:00Z"',
			)
			.replace(/xhtml:/g, "reqif-xhtml:")
			.replace('xmlns:xhtml="', 'xmlns:reqif-xhtml="')
			.replace(/<reqif-xhtml:div><reqif-xhtml:p>/g, "<reqif-xhtml:div>\n  <reqif-xhtml:p>");
		expect(hashes(touched)).toEqual(base);
	});

	test("an enumeration change changes the hash", () => {
		const edited = hashes(
			source.replace("-status-draft</ENUM-VALUE-REF>", "-status-approved</ENUM-VALUE-REF>"),
		);
		expect(edited["SR-043"]).not.toBe(base["SR-043"]);
	});

	test("duplicate keys are an error", () => {
		const dup = source.replace('THE-VALUE="SR-041"', 'THE-VALUE="SR-040"');
		expect(() => extractRequirements(parseReqif(dup), options)).toThrow(
			"Two requirements have the key SR-040",
		);
	});
});

describe("containers", () => {
	test(".reqifz round-trips its documents and other files", async () => {
		const dir = await mkdtemp(join(tmpdir(), "reqproof-"));
		const path = join(dir, "export.reqifz");
		const others = { "attachments/a.png": new Uint8Array([1, 2, 3]) };
		await writeReqifContainer(path, {
			zipped: true,
			documents: [{ name: "export.reqif", text: source }],
			others,
		});
		const back = await readReqifContainer(path);
		expect(back.zipped).toBe(true);
		expect(back.documents).toEqual([{ name: "export.reqif", text: source }]);
		expect(back.others).toEqual(others);
	});

	test("a plain .reqif file is one document", async () => {
		const back = await readReqifContainer(fixture);
		expect(back.zipped).toBe(false);
		expect(back.documents[0]?.text).toBe(source);
	});
});

describe("key patterns", () => {
	let n = 0;
	const named = source.replace(
		/(<ATTRIBUTE-VALUE-STRING) THE-VALUE="(Trip|Status|Sample|Flash)/g,
		(_m, tag, w) => {
			n++;
			return `${tag} THE-VALUE="SWR-00${n} ${w}`;
		},
	);

	test("a pattern takes the key from the start of the name", () => {
		const reqs = extractRequirements(parseReqif(named), {
			...defaultExtractOptions,
			keyAttribute: "ReqIF.Name",
			keyPattern: "^([A-Z]+-\\d+)\\s",
		});
		expect(reqs.map((r) => r.key)).toEqual([
			"SWR-001",
			"SWR-002",
			"SWR-003",
			"SWR-004",
			"SWR-005",
			"SWR-006",
		]);
		expect(reqs.find((r) => r.key === "SWR-004")?.title).toBe("SWR-004 Status report");
	});

	test("a pattern needs one capturing group", () => {
		const opts = { ...defaultExtractOptions, keyPattern: "^[A-Z]+-\\d+" };
		expect(() => extractRequirements(parseReqif(source), opts)).toThrow("exactly one capturing group");
	});
});
