import Armv8m.Generated
open ASL Armv8m.Generated

/-! Run encodings generated from the real DDI0553 on a machine configured
like the STM32H563 core: Main Extension, no Security Extension in use, no FPU. -/

structure M33 where
  arrays : List ((String × List Val) × Val) := []
  fields : List ((String × String) × Val) := []

abbrev M33M := StateT M33 (Except Fault)

private def look {κ} [BEq κ] (xs : List (κ × Val)) (k : κ) : Val :=
  (xs.find? (·.1 == k)).map (·.2) |>.getD .undef

def prims : String → Option Val
  | "HaveMainExt" => some (.bool true)
  | "HaveSecurityExt" => some (.bool false)
  | "HaveFPExt" => some (.bool false)
  | "HaveDSPExt" => some (.bool true)
  | "CurrentCond" => some (.bits 4 0b1110)
  | _ => none

instance : ArmSem M33M where
  getArr n a := do return look (← get).arrays (n, a)
  setArr n a v := modify fun s => { s with arrays := ((n, a), v) :: s.arrays.filter (·.1 != (n, a)) }
  getVar n := pure (.enum n)
  setVar n _ := throwThe Fault (.stuck s!"write to {n}")
  getFld r f := do return look (← get).fields (r, f)
  setFld r f v := modify fun s => { s with fields := ((r, f), v) :: s.fields.filter (·.1 != (r, f)) }
  callPrim n _ := match prims n with
    | some v => pure v
    | none => throwThe Fault (.stuck s!"no definition of {n}")
  unknown _ w := pure (.bits w 0)

def regs (xs : List (Nat × Nat)) : M33 :=
  { arrays := xs.map fun (n, v) => (("_R", [Val.enum s!"RName{n}"]), Val.bits 32 v),
    fields := [(("EPSR", "IT"), Val.bits 8 0), (("APSR", "C"), Val.bits 1 0),
               (("CCR", "DIV_0_TRP"), Val.bits 1 0)] }

def reg (s : M33) (n : Nat) : Val := look s.arrays ("_R", [Val.enum s!"RName{n}"])
def fld (s : M33) (r f : String) : Val := look s.fields (r, f)

def enc (xs : List (String × Nat × Nat)) (name : String) : Val :=
  match xs.find? (·.1 == name) with
  | some (_, w, v) => .bits w v
  | none => .undef

def run (x : (String → Val) → M33M Val) (fs : List (String × Nat × Nat)) (st : M33) : Except Fault M33 :=
  (x (enc fs)).run st |>.map (·.2)

def check (label : String) (r : Except Fault M33) (f : M33 → Bool) : IO Bool := do
  match r with
  | .ok s => IO.println s!"{if f s then "pass" else "FAIL"}: {label}"; pure (f s)
  | .error e => IO.println s!"FAIL: {label}: fault {repr e}"; pure false

def neg (n : Nat) : Nat := 2 ^ 32 - n

def main : IO UInt32 := do
  let rs ← [
    check "ADDS r2, r0, r1: 0x7FFFFFFF + 1 sets N and V"
      (run exec_ADD_register_T1 [("Rd", 3, 2), ("Rn", 3, 0), ("Rm", 3, 1)] (regs [(0, 0x7FFFFFFF), (1, 1)]))
      fun s => reg s 2 == .bits 32 0x80000000 && fld s "APSR" "N" == .bits 1 1
        && fld s "APSR" "V" == .bits 1 1 && fld s "APSR" "C" == .bits 1 0,
    check "ADDS: 0xFFFFFFFF + 1 sets Z and C"
      (run exec_ADD_register_T1 [("Rd", 3, 2), ("Rn", 3, 0), ("Rm", 3, 1)] (regs [(0, 0xFFFFFFFF), (1, 1)]))
      fun s => reg s 2 == .bits 32 0 && fld s "APSR" "Z" == .bits 1 1 && fld s "APSR" "C" == .bits 1 1,
    check "SDIV r0, r1, r2: -7 / 2 = -3"
      (run exec_SDIV_T1 [("Rd", 4, 0), ("Rn", 4, 1), ("Rm", 4, 2)] (regs [(1, neg 7), (2, 2)]))
      fun s => reg s 0 == .bits 32 (neg 3),
    check "SDIV by zero gives 0 when DIV_0_TRP = 0"
      (run exec_SDIV_T1 [("Rd", 4, 0), ("Rn", 4, 1), ("Rm", 4, 2)] (regs [(0, 9), (1, 5), (2, 0)]))
      fun s => reg s 0 == .bits 32 0,
    check "UDIV r0, r1, r2: 0xFFFFFFFF / 16"
      (run exec_UDIV_T1 [("Rd", 4, 0), ("Rn", 4, 1), ("Rm", 4, 2)] (regs [(1, 0xFFFFFFFF), (2, 16)]))
      fun s => reg s 0 == .bits 32 0x0FFFFFFF,
    check "SDIV with Rd = SP is UNPREDICTABLE"
      (match run exec_SDIV_T1 [("Rd", 4, 13), ("Rn", 4, 1), ("Rm", 4, 2)] (regs []) with
       | .error .unpredictable => .ok {} | _ => .error (.stuck "expected UNPREDICTABLE"))
      fun _ => true
  ].mapM id
  let ok := rs.all id
  IO.println s!"{rs.countP id} of {rs.length} passed"
  return if ok then 0 else 1
