import Test.M33

/-! Runs test cases that `tests/difftest.py` writes, one per line on stdin, on the M33 test machine
over flat RAM, and prints each outcome on a line of stdout, for comparison with QEMU.

    exec_ADD_register_T1 2 1842 Rd=2,Rn=0,Rm=1 r0 r1 ... r14 pc xpsr     (numbers in hex)

The second number is the encoding's length in bytes, the third the instruction. RAM is
`ramSize` bytes at `ramBase`, byte `k` starting as `ramByte k`, except the instruction's own
bytes at its address. The answer is
`ok r0 ... r14 pc xpsr k=b,... u control primask faultmask basepri msplim psplim psp` (the RAM bytes
that changed, how many UNKNOWN values the run made, and the special registers, which start at zero)
or `fault <what stopped the run>`. -/

open ASL M33

def ramBase : Nat := 0x38000000
def ramSize : Nat := 0x2000
def ramByte (k : Nat) : UInt8 := UInt8.ofNat ((k * 167 + 13) % 256)

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun a =>
    if c.isDigit then some (16 * a + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * a + (c.toNat - 'a'.toNat + 10))
    else if 'A' ≤ c && c ≤ 'F' then some (16 * a + (c.toNat - 'A'.toNat + 10))
    else none) (some 0)

/-- The instruction's bytes at `pc`, first halfword first, each little-endian. -/
def code (pc len instr : Nat) (ram : Array UInt8) : Array UInt8 :=
  let hws := if len == 2 then [instr] else [instr / 2 ^ 16, instr % 2 ^ 16]
  let bytes := hws.flatMap fun h => [h % 256, h / 256]
  (List.range bytes.length).foldl (fun r k =>
    if pc + k ≥ ramBase && pc + k < ramBase + ramSize then r.set! (pc + k - ramBase) (UInt8.ofNat bytes[k]!) else r) ram

set_option maxHeartbeats 0 in
def runCase (line : String) : String := Id.run do
  let ws := (line.splitOn " ").filter (· ≠ "")
  let some name := ws[0]? | return "fault bad line"
  let nums := (ws.drop 4).filterMap parseHex
  let some len := ws[1]?.bind parseHex | return "fault bad line"
  let some instr := ws[2]?.bind parseHex | return "fault bad line"
  if nums.length != 17 then return "fault bad line"
  let fields := ((ws[3]?.getD "").splitOn ",").filterMap fun kv =>
    match kv.splitOn "=" with
    | [k, v] => (parseHex v).map fun n => (k, n)
    | _ => none
  let widths := (Armv8m.Generated.encodings.find? (·.1 == name)).map (·.2.2) |>.getD []
  let f (n : String) : Val :=
    match fields.find? (·.1 == n), widths.find? (·.1 == n) with
    | some (_, v), some (_, hi, lo) => .bits (hi - lo + 1) v
    | _, _ => .undef
  let pc := nums[15]!
  let st0 : State Empty Empty Empty Ram := {
    plat := ram
    mem := { base := ramBase, bytes := code pc len instr (Array.ofFn (n := ramSize) fun k => ramByte k) }
    regs := (List.range 15).map (fun k => (regName k, Val.bits 32 nums[k]!)) ++
      [("PC", .bits 32 pc), ("SP_Process", .bits 32 0)]
    words := [("XPSR", nums[16]!)]
    vars := [("_PCChanged", .bool false), ("_ITStateChanged", .bool false),
             ("CurrentState", .enum "SecurityState_NonSecure"), ("_InstID", .int 0),
             ("Halted", .bool false), ("DBGEN", .enum "LOW"), ("NIDEN", .enum "LOW"),
             ("SPIDEN", .enum "LOW"), ("SPNIDEN", .enum "LOW")]
    instr, len }
  match (Armv8m.Generated.dispatch (m := Run Empty Empty Empty Ram) name f).run st0 with
  | .error e => return s!"fault {repr e}"
  | .ok (_, st) =>
    let reg (k : String) : String := match look st.regs k with
      | some (.bits _ v) => hex v
      | some v => s!"?{repr v}"
      | none => "?"
    let next := match look st.vars "_PCChanged", look st.vars "_NextInstrAddr" with
      | some (.bool true), some (.bits _ a) => hex a
      | _, _ => hex ((pc + len) % 2 ^ 32)
    let regs := (List.range 15).map (fun k => reg (regName k))
    let start := code pc len instr (Array.ofFn (n := ramSize) fun k => ramByte k)
    let changed := (List.range ramSize).filterMap fun k =>
      let b := st.mem.bytes[k]!
      if b != start[k]! then some s!"{hex k}={hex b.toNat}" else none
    let special := ["CONTROL", "PRIMASK", "FAULTMASK", "BASEPRI", "MSPLIM", "PSPLIM"].map (hex <| word st ·)
    return " ".intercalate (["ok"] ++ regs ++ [next, hex (word st "XPSR"), ",".intercalate changed, hex st.unknowns]
      ++ special ++ [reg "SP_Process"])

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (runCase line.trimAsciiEnd.toString)
    stdout.flush
