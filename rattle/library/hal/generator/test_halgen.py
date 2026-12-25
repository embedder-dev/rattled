import unittest

from halgen import Group, families, lsb_of, short


def fields(prefix, count, width, step, start=0, **extra):
    return [{"name": f"{prefix}{n}", "lsb": start + step * n, "width": width, "access": "read-write", **extra}
            for n in range(count)]


class Families(unittest.TestCase):
    def test_short_names(self):
        self.assertEqual(short("GPIOA_MODER", "GPIO"), "MODER")
        self.assertEqual(short("GPIO_MODER", "GPIO"), "MODER")

    def test_even_family(self):
        [family] = families({"name": "GPIOA_MODER", "fields": fields("MODE", 16, 2, 2)}, "GPIO")
        self.assertEqual((family.prefix, family.count, family.step, family.width), ("MODE", 16, 2, 2))
        self.assertEqual(lsb_of(family, "pin"), "2 * pin")
        self.assertEqual(lsb_of(family), "2 * n")

    def test_family_from_eight(self):
        register = {"name": "GPIOA_AFRH", "fields": [dict(f, name=f"AFSEL{int(f['name'][5:]) + 8}")
                                                     for f in fields("AFSEL", 8, 4, 4)]}
        [family] = families(register, "GPIO")
        self.assertEqual(lsb_of(family, "pin"), "4 * (pin - 8)")

    def test_uneven_layout_is_left_out(self):
        uneven = fields("X", 3, 1, 1)
        uneven[2]["lsb"] = 5
        self.assertEqual(families({"name": "P_R", "fields": uneven}, "P"), [])

    def test_overlap_is_left_out(self):
        self.assertEqual(families({"name": "P_R", "fields": fields("X", 4, 2, 1)}, "P"), [])

    def test_effect_on_another_pin_is_left_out(self):
        bad = fields("BS", 2, 1, 1, access="write-only")
        bad[0]["effects"] = [{"register": "ODR", "field": "OD1", "does": "set"}]
        bad[1]["effects"] = [{"register": "ODR", "field": "OD0", "does": "set"}]
        self.assertEqual(families({"name": "P_BSRR", "fields": bad}, "P"), [])

    def test_unowned_registers_get_nothing(self):
        peripheral = {"name": "PA", "group": "P", "base": 0, "widths": [32], "registers": [
            {"name": "PA_ODR", "offset": 0, "model": "owned", "fields": fields("OD", 2, 1, 1)},
            {"name": "PA_LCKR", "offset": 4, "model": "stuck", "fields": fields("LCK", 2, 1, 1)},
            {"name": "PA_NEW", "offset": 8, "fields": fields("N", 2, 1, 1)},
        ]}
        group = Group("P", {"module": "p"}, [peripheral])
        self.assertEqual([f.prefix for f in group.families], ["OD"])
        self.assertEqual(group.skipped, ["LCKR", "NEW"])


def peripheral(name, registers, group="P"):
    return {"name": name, "group": group, "base": 0, "widths": [32], "registers": registers}


def flag(name, lsb, **extra):
    return {"name": name, "lsb": lsb, "width": 1, "access": "read-write", **extra}


class Groups(unittest.TestCase):
    def test_selection_takes_only_the_listed_fields(self):
        p = peripheral("PA", [
            {"name": "PA_CR", "offset": 0, "model": "owned", "fields": [flag("ON", 0), flag("OFF", 1)]},
            {"name": "PA_SR", "offset": 4, "model": "readonly", "fields": [flag("RDY", 0)]},
        ])
        group = Group("P", {"module": "p", "registers": {"CR": ["ON"]}}, [p])
        self.assertEqual([f.prefix for f in group.families], ["ON"])
        self.assertEqual([r["name"] for r in group.registers], ["PA_CR"])

    def test_unknown_register_or_field_stops(self):
        p = peripheral("PA", [{"name": "PA_CR", "offset": 0, "model": "owned", "fields": [flag("ON", 0)]}])
        with self.assertRaises(SystemExit):
            Group("P", {"module": "p", "registers": {"SR": "*"}}, [p])
        with self.assertRaises(SystemExit):
            Group("P", {"module": "p", "registers": {"CR": ["OFF"]}}, [p])

    def test_rename_reaches_effects(self):
        p = peripheral("PA", [
            {"name": "PA_SR_x", "offset": 0, "model": "readonly", "fields": [flag("F", 0, access="read-only")]},
            {"name": "PA_CLR", "offset": 4, "model": "writeonly", "fields": [
                flag("FC", 0, access="write-only", effects=[{"register": "PA_SR_x", "field": "F", "does": "clear"}])]},
        ])
        group = Group("P", {"module": "p", "rename": {"SR_x": "SR"}}, [p])
        self.assertEqual([f.register for f in group.families], ["SR", "CLR"])
        self.assertEqual(group.families[1].effects[0]["register"], "SR")
        text = group.rattle({"device": "D", "version": "1", "sha256": "0" * 16})
        self.assertIn("pub const SR: u32 = 0x00;", text)
        self.assertIn("whose write clears SR's F.", text)
        self.assertNotIn("pub fn with_sr_f", text)

    def test_an_instance_may_lack_a_register_but_not_move_one(self):
        full = peripheral("PA", [{"name": "PA_A", "offset": 0, "model": "owned", "fields": [flag("X", 0)]},
                                 {"name": "PA_B", "offset": 4, "model": "owned", "fields": [flag("Y", 0)]}])
        short_one = peripheral("PB", [{"name": "PB_A", "offset": 0, "model": "owned", "fields": [flag("X", 0)]}])
        moved = peripheral("PC", [{"name": "PC_B", "offset": 8, "model": "owned", "fields": [flag("Y", 0)]}])
        group = Group("P", {"module": "p"}, [full, short_one])
        self.assertIn("/// PB has no B.", group.rattle({"device": "D", "version": "1", "sha256": "0" * 16}))
        with self.assertRaises(SystemExit):
            Group("P", {"module": "p"}, [full, moved])

    def test_a_flag_that_clears_itself_gets_no_read_modify_write(self):
        p = peripheral("PA", [{"name": "PA_ISR", "offset": 0, "model": "owned", "fields": [
            flag("EOC", 2, effects=[{"register": "PA_ISR", "field": "EOC", "does": "clear"}])]}])
        text = Group("P", {"module": "p"}, [p]).rattle({"device": "D", "version": "1", "sha256": "0" * 16})
        self.assertIn("pub fn isr_eoc(isr: u32) -> bool", text)
        self.assertIn("pub fn isr_eoc_of() -> u32", text)
        self.assertNotIn("with_isr_eoc", text)

    def test_no_read_modify_write_beside_such_a_flag(self):
        p = peripheral("PA", [{"name": "PA_ISR", "offset": 0, "model": "owned", "fields": [
            flag("EOC", 2, effects=[{"register": "PA_ISR", "field": "EOC", "does": "clear"}]), flag("JEOC", 5)]}])
        text = Group("P", {"module": "p"}, [p]).rattle({"device": "D", "version": "1", "sha256": "0" * 16})
        self.assertIn("pub fn isr_jeoc(isr: u32) -> bool", text)
        self.assertNotIn("with_isr_jeoc", text)

    def test_index_names_the_family_parameter(self):
        p = peripheral("PA", [{"name": "PA_SQR", "offset": 0, "model": "owned", "fields": fields("SQ", 3, 5, 6)}])
        default = Group("P", {"module": "p"}, [p]).rattle({"device": "D", "version": "1", "sha256": "0" * 16})
        named = Group("P", {"module": "p", "index": "k"}, [p]).rattle({"device": "D", "version": "1", "sha256": "0" * 16})
        self.assertIn("pub fn sq(sqr: u32, n: u32) -> u32", default)
        self.assertIn("pub fn sq(sqr: u32, k: u32) -> u32", named)


    def test_accessors_follow_the_model(self):
        p = peripheral("PA", [
            {"name": "PA_CR", "offset": 0, "model": "owned", "fields": [flag("ON", 0)]},
            {"name": "PA_SR", "offset": 4, "model": "readonly", "fields": [flag("RDY", 0, access="read-only")]},
            {"name": "PA_SET", "offset": 8, "model": "owned", "fields": [flag("S", 0, access="write-only")]},
        ])
        group = Group("P", {"module": "p"}, [p])
        self.assertEqual([(n, o, r) for n, _, o, r in group.accessors()],
                         [("read_cr", 0, True), ("write_cr", 0, False), ("read_sr", 4, True), ("write_set", 8, False)])
        text = group.access_rattle({"device": "D", "version": "1", "sha256": "0" * 16}, "numbers")
        self.assertIn("use numbers::p;", text)
        self.assertIn("ensures io { specs.Does io.old io.new [ specs.device_read (base + 4) 4 result ] }", text)
        self.assertIn("device::write((base + p::SET) as usize, 4, value as usize);", text)
        self.assertNotIn("device::", group.rattle({"device": "D", "version": "1", "sha256": "0" * 16}))
        proofs, goals = group.proofs("c")
        self.assertEqual(goals, ["p-read_cr-returns", "p-write_cr-returns", "p-read_sr-returns", "p-write_set-returns"])
        self.assertIn("p-read_sr-returns it = let (made, gave) = it.read-word.ensures.io", proofs)

    def test_assume_stands_in_for_the_description(self):
        p = peripheral("PT", [
            {"name": "PT_CR", "offset": 0, "fields": [flag("ON", 0)]},
            {"name": "PT_SR", "offset": 4, "fields": [flag("RDY", 0)]},
            {"name": "PT_DR", "offset": 8, "model": "readonly", "fields": [flag("D", 0)]},
        ])
        p.pop("widths", None)
        group = Group("P", {"module": "p", "assume": {"_peripheral": {"widths": [32]}, "CR": "owned", "DR": "owned"}}, [p])
        self.assertEqual([(n, o, r) for n, _, o, r in group.accessors()],
                         [("read_cr", 0, True), ("write_cr", 0, False), ("read_dr", 8, True)])
        with self.assertRaises(SystemExit):
            Group("P", {"module": "p", "assume": {"_peripheral": {"widths": [32]}, "XR": "owned"}}, [p])


if __name__ == "__main__":
    unittest.main()
