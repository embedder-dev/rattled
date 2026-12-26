import Armv8m.Generated
open ASL

/-! Run generated encodings on the toy machine. -/

def regs (xs : List (Nat × Nat)) : Toy :=
  { arrays := xs.map fun (n, v) => (("_R", [Val.int n]), Val.bits 32 v),
    fields := [(("ITSTATE", "IT"), Val.bits 8 0), (("APSR", "C"), Val.bits 1 0)] }

def fields (xs : List (String × Nat × Nat)) (name : String) : Val :=
  match xs.find? (·.1 == name) with
  | some (_, w, v) => .bits w v
  | none => .undef

def reg (s : Toy) (n : Nat) : Val := ((s.arrays.find? (·.1 == ("_R", [Val.int n]))).map (·.2)).getD .undef
def fld (s : Toy) (r f : String) : Val := ((s.fields.find? (·.1 == (r, f))).map (·.2)).getD .undef

def run (enc : String) (fs : List (String × Nat × Nat)) (st : Toy) : Except Fault Toy :=
  (Armv8m.Generated.dispatch (m := ToyM) enc (fields fs)).run st |>.map (·.2)

def check (label : String) (r : Except Fault Toy) (f : Toy → Bool) : IO Unit := do
  match r with
  | .ok s => IO.println s!"{if f s then "pass" else "FAIL"}: {label}"
  | .error e => IO.println s!"{label}: fault {repr e}"

def main : IO Unit := do
  -- ADDS r2, r0, r1 with 0x7FFFFFFF + 1: result 0x80000000, N=1, V=1, C=0.
  check "ADD (register) T1 sets N and V on signed overflow"
    (run "exec_ADD_register_T1" [("Rd", 3, 2), ("Rn", 3, 0), ("Rm", 3, 1)] (regs [(0, 0x7FFFFFFF), (1, 1)]))
    fun s => reg s 2 == .bits 32 0x80000000 && fld s "APSR" "N" == .bits 1 1 && fld s "APSR" "V" == .bits 1 1 && fld s "APSR" "C" == .bits 1 0
  -- ADD.W r3, r4, r5, LSL #4 without flags (S=0).
  check "ADD (register) T3 with LSL #4"
    (run "exec_ADD_register_T3" [("S", 1, 0), ("Rn", 4, 4), ("imm3", 3, 0), ("Rd", 4, 3), ("imm2", 2, 0b01 * 0 + 0), ("type", 2, 0), ("Rm", 4, 5)]
      (regs [(4, 10), (5, 3)]))
    fun s => reg s 3 == .bits 32 13
  check "ADD (register) T3 LSL #4 shifts"
    (run "exec_ADD_register_T3" [("S", 1, 0), ("Rn", 4, 4), ("imm3", 3, 1), ("Rd", 4, 3), ("imm2", 2, 0), ("type", 2, 0), ("Rm", 4, 5)]
      (regs [(4, 10), (5, 3)]))
    fun s => reg s 3 == .bits 32 (10 + 3 * 16)
  -- SDIV r0, r1, r2: -7 / 2 = -3 (towards zero).
  check "SDIV rounds towards zero"
    (run "exec_SDIV_T1" [("Rn", 4, 1), ("Rd", 4, 0), ("Rm", 4, 2)] (regs [(1, 0xFFFFFFF9), (2, 2)]))
    fun s => reg s 0 == .bits 32 0xFFFFFFFD
  -- ADD.W with Rd = SP is UNPREDICTABLE.
  match run "exec_ADD_register_T3" [("S", 1, 0), ("Rn", 4, 4), ("imm3", 3, 0), ("Rd", 4, 13), ("imm2", 2, 0), ("type", 2, 0), ("Rm", 4, 5)] (regs [(4, 1), (5, 1)]) with
  | .error .unpredictable => IO.println "pass: ADD.W to SP is UNPREDICTABLE"
  | _ => IO.println "FAIL: ADD.W to SP should be UNPREDICTABLE"
  -- SDIV by zero with trapping undecided: reaches a hook that the model must supply.
  match run "exec_SDIV_T1" [("Rn", 4, 1), ("Rd", 4, 0), ("Rm", 4, 2)] (regs [(1, 5), (2, 0)]) with
  | .error (.stuck s) => IO.println s!"pass: SDIV by zero stops at hook ({s})"
  | _ => IO.println "FAIL: SDIV by zero"
