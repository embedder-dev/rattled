import { describe, expect, test } from "bun:test";
import { decodeEntities, parseXml, serializeXml } from "@/reqif/xml";

describe("xml", () => {
	test("round-trips every byte it doesn't change", () => {
		const source = `<?xml version="1.0"?>\n<!DOCTYPE x [ <!ENTITY a "b"> ]>\n<!-- c -->\n<a  x = 'y&amp;z'  b="2"><b/><![CDATA[<raw>]]>t &lt; u<c\n  k="v"\n>text</c ></a>\n`;
		expect(serializeXml(parseXml(source))).toBe(source);
	});

	test("decodes attribute values and text", () => {
		const doc = parseXml(`<a v="&lt;&#65;&#x42;&quot;">x &amp; y<b>z</b><![CDATA[&w]]></a>`);
		expect(doc.root.attr("v")).toBe('<AB"');
		expect(doc.root.text()).toBe("x & yz&w");
	});

	test("rewrites only the tag whose attribute changed", () => {
		const doc = parseXml(`<a  q='1'><b  k="v" /></a>`);
		doc.root.elements()[0]?.setAttr("k", 'a"b');
		expect(serializeXml(doc)).toBe(`<a  q='1'><b k="a&quot;b"/></a>`);
	});

	test("rejects malformed documents", () => {
		expect(() => parseXml("<a><b></a>")).toThrow("</a> does not close <b>");
		expect(() => parseXml("<a>")).toThrow("never closed");
		expect(() => parseXml("<a/><b/>")).toThrow("second root");
		expect(() => parseXml("text<a/>")).toThrow("outside the root");
	});

	test("leaves unknown entities alone", () => {
		expect(decodeEntities("&nbsp;&amp;")).toBe("&nbsp;&");
	});
});
