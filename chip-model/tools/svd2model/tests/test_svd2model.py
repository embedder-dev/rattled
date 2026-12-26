"""Tests of svd2model on a fixture with one of each feature, and of the generated Lean."""

import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

import svd2model  # noqa: E402


class Svd2Model(unittest.TestCase):
    def setUp(self):
        self.desc = svd2model.read_device(HERE / "fixture.svd", values=True)
        self.p = {p["name"]: p for p in self.desc["peripherals"]}

    def regs(self, name):
        return {r["name"]: r for r in self.p[name]["registers"]}

    def test_device(self):
        self.assertEqual(self.desc["cpu"]["nvicPrioBits"], 3)
        self.assertFalse(self.desc["cpu"]["fpu"])

    def test_field_positions(self):
        sr = self.regs("UART0")["SR"]
        self.assertEqual([(f["name"], f["lsb"], f["width"]) for f in sr["fields"]],
                         [("RXNE", 5, 1), ("TC", 6, 1), ("TXE", 7, 1)])
        self.assertEqual(sr["reset"], 0xC0)
        self.assertEqual(sr["fields"][0]["read"], "clear")
        self.assertEqual(sr["fields"][1]["access"], "read-only")

    def test_write_action(self):
        self.assertEqual(self.regs("UART0")["ICR"]["fields"][0]["write"], "oneToClear")

    def test_dim(self):
        r = self.regs("UART0")
        self.assertEqual([(n, r[n]["offset"], r[n]["size"]) for n in ("DR0", "DR1", "DR2", "DR3")],
                         [("DR0", 0x10, 16), ("DR1", 0x14, 16), ("DR2", 0x18, 16), ("DR3", 0x1C, 16)])

    def test_cluster_and_derived_register(self):
        r = self.regs("UART0")
        self.assertEqual(r["CHA_CFG"]["offset"], 0x20)
        self.assertEqual(r["CHB_CFG"]["offset"], 0x28)
        self.assertEqual(r["CHB_CFG2"]["offset"], 0x2C)
        self.assertEqual(r["CHB_CFG2"]["reset"], 1)
        self.assertEqual(r["CHA_CFG"]["fields"][0]["values"], [{"name": "Off", "value": 0}, {"name": "On", "value": 1}])

    def test_derived_peripheral(self):
        u1 = self.p["UART1"]
        self.assertEqual(u1["base"], 0x40000400)
        self.assertEqual(u1["interrupts"], [{"name": "UART1", "line": 6}])
        self.assertEqual(len(u1["registers"]), len(self.p["UART0"]["registers"]))

    def test_select_and_overrides(self):
        d = svd2model.select(self.desc, ["UART1"])
        svd2model.apply_overrides(d, {"UART1": {"SR": {"TC": {"write": "oneToClear"}}}})
        tc = next(f for f in d["peripherals"][0]["registers"][0]["fields"] if f["name"] == "TC")
        self.assertEqual(tc["write"], "oneToClear")
        with self.assertRaises(svd2model.SvdError):
            svd2model.select(self.desc, ["UART9"])

    def test_dump_round_trips(self):
        import json
        self.assertEqual(json.loads(svd2model.dump(self.desc)), self.desc)

    def test_lean(self):
        text = svd2model.to_lean(svd2model.select(self.desc, ["UART0"]), "Toy.Desc")
        self.assertIn("def uart0 : Peripheral where", text)
        self.assertIn('name := "TCCF", lsb := 6, width := 1, access := .writeOnly, write := .oneToClear', text)
        self.assertIn("def ICR.addr : Nat := 0x40000004", text)
        self.assertIn("def SR.RXNE : Field :=", text)
        self.assertIn("  fields := [SR.RXNE, SR.TC, SR.TXE]", text)

    MODEL = {"UART0": {
        "_peripheral": {"widths": [32]},
        "SR": {"_register": {"model": "owned"}},
        "ICR": {"_register": {"model": "owned"},
                "TCCF": {"readsAs": 0, "effects": [{"register": "SR", "field": "TC", "does": "clear"}]}},
    }}

    def test_model(self):
        import copy
        d = svd2model.select(self.desc, ["UART0"])
        model = self.MODEL
        svd2model.apply_model(d, model)
        once = copy.deepcopy(d)
        svd2model.apply_model(d, model)
        self.assertEqual(d, once)
        r = {x["name"]: x for x in d["peripherals"][0]["registers"]}
        self.assertEqual(d["peripherals"][0]["widths"], [32])
        self.assertEqual(r["SR"]["model"], "owned")
        tccf = r["ICR"]["fields"][0]
        self.assertEqual(tccf["effects"], [{"register": "SR", "field": "TC", "does": "clear"}])
        text = svd2model.to_claims(d, "Toy.Desc")
        self.assertIn("  .owned 0x40000000,", text)
        self.assertIn("  .readsAs 0x40000004 6 1 0,", text)
        self.assertIn("  .effect 0x40000004 6 0x40000000 6 .clear []", text)
        self.assertIn("  .widths 0x40000010 [32],", text)

    def test_model_numbered_fields(self):
        def reg(name, offset, fields):
            return {"name": name, "offset": offset, "fields": [
                {"name": f, "lsb": i, "width": 1, "access": "read-write"} for i, f in enumerate(fields)]}
        d = {"device": "T", "peripherals": [{"name": "P", "group": "P", "base": 0, "registers": [
            reg("P_R", 0, ["B0", "B1"]), reg("P_T", 4, ["T0", "T1"])]}]}
        svd2model.apply_model(d, {"P": {"R": {"B{n}": {"effects": [
            {"register": "T", "field": "T{n}", "does": "set"}]}}}})
        b1 = d["peripherals"][0]["registers"][0]["fields"][1]
        self.assertEqual(b1["effects"], [{"register": "P_T", "field": "T1", "does": "set"}])
        with self.assertRaises(svd2model.SvdError):
            svd2model.apply_model(d, {"P": {"R": {"C{n}": {"readsAs": 0}}}})

    def test_model_rcc(self):
        def reg(name, offset, fields, access="read-write"):
            return {"name": name, "offset": offset, "fields": [
                {"name": f, "lsb": i, "width": 1, "access": access} for i, f in enumerate(fields)]}
        d = {"device": "T", "peripherals": [
            {"name": "RCC", "group": "RCC", "base": 0x100, "size": 0x400, "registers": [
                reg("RCC_ENR", 0, ["AEN", "BEN"]), reg("RCC_SR", 4, ["RDY"], "read-only")]},
            {"name": "A", "group": "A", "base": 0x1000, "size": 0x400, "registers": []}]}
        svd2model.apply_model(d, {"RCC": {
            "ENR": {"_register": {"model": "owned", "latches": True}, "AEN": {"clocks": ["A"]}},
            "SR": {"_register": {"model": "readonly"}}}})
        text = svd2model.to_claims(d, "Toy.Desc")
        self.assertIn("  .owned 0x00000100,", text)
        self.assertIn("  .latches 0x00000100 0x00000003,", text)
        self.assertIn("  .gates 0x00000100 0 0x00001000 0x00001400,", text)
        self.assertIn("  .readOnly 0x00000104", text)
        for bad in ({"RCC": {"ENR": {"AEN": {"clocks": ["B"]}}}},
                    {"RCC": {"SR": {"_register": {"latches": True}}}},
                    {"RCC": {"SR": {"_register": {"model": "maybe"}}}}):
            with self.assertRaises(svd2model.SvdError, msg=str(bad)):
                svd2model.apply_model(d, bad)

    def test_model_errors(self):
        d = svd2model.select(self.desc, ["UART0"])
        for bad in ({"UART9": {}},
                    {"UART0": {"XR": {}}},
                    {"UART0": {"SR": {"NOPE": {"readsAs": 0}}}},
                    {"UART0": {"SR": {"TC": {"colour": "red"}}}},
                    {"UART0": {"SR": {"TC": {"values": [{"name": "Two", "value": 2}]}}}},
                    {"UART0": {"ICR": {"TCCF": {"effects": [{"register": "XR", "field": "TC", "does": "set"}]}}}}):
            with self.assertRaises(svd2model.SvdError, msg=str(bad)):
                svd2model.apply_model(d, bad)


if __name__ == "__main__":
    unittest.main()
