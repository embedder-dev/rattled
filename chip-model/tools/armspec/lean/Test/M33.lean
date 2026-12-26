import Armv8m.Generated
import Chip.Machine.Device

/-! A test machine for code generated from Arm's pseudocode, set up like a Cortex-M33 without the
Security Extension in use and without an FPU, as on the STM32H563. Memory is a `Chip.Platform`,
so the same core runs on flat RAM here and on a chip's platform (`chip-model/chips/`).

The core's registers live by the names the pseudocode uses (`_RName[RNames0]`). System registers
are words with a hand-written table of the fields that the integer subset reads; a field missing
from the table stops the run with its name instead of reading as some value. Banked copies
(`CONTROL_S`, `CONTROL_NS`) are one register, since only one Security state runs. -/

open ASL

namespace M33

/-- Where a field sits: register word, low bit, width. -/
def fieldTable : List ((String × String) × (String × Nat × Nat)) := [
  (("APSR", "N"), ("XPSR", 31, 1)), (("APSR", "Z"), ("XPSR", 30, 1)),
  (("APSR", "C"), ("XPSR", 29, 1)), (("APSR", "V"), ("XPSR", 28, 1)),
  (("APSR", "Q"), ("XPSR", 27, 1)), (("APSR", "GE"), ("XPSR", 16, 4)),
  (("EPSR", "T"), ("XPSR", 24, 1)), (("EPSR", "B"), ("XPSR", 21, 1)),
  (("EPSR", "IT"), ("XPSR", 10, 8)),
  (("IPSR", "Exception"), ("XPSR", 0, 9)),
  (("CONTROL", "nPRIV"), ("CONTROL", 0, 1)), (("CONTROL", "SPSEL"), ("CONTROL", 1, 1)),
  (("CONTROL", "FPCA"), ("CONTROL", 2, 1)), (("CONTROL", "SFPA"), ("CONTROL", 3, 1)),
  (("PRIMASK", "PM"), ("PRIMASK", 0, 1)), (("FAULTMASK", "FM"), ("FAULTMASK", 0, 1)),
  (("BASEPRI", "BASEPRI"), ("BASEPRI", 0, 8)),
  (("MSPLIM", "LIMIT"), ("MSPLIM", 3, 29)), (("PSPLIM", "LIMIT"), ("PSPLIM", 3, 29)),
  (("CCR", "DIV_0_TRP"), ("CCR", 4, 1)), (("CCR", "UNALIGN_TRP"), ("CCR", 3, 1)),
  (("CCR", "BFHFNMIGN"), ("CCR", 8, 1)), (("CCR", "STKOFHFNMIGN"), ("CCR", 10, 1)),
  (("AIRCR", "ENDIANNESS"), ("AIRCR", 15, 1)), (("AIRCR", "PRIGROUP"), ("AIRCR", 8, 3)),
  (("AIRCR", "BFHFNMINS"), ("AIRCR", 13, 1)), (("AIRCR", "PRIS"), ("AIRCR", 14, 1)),
  (("AIRCR", "IESB"), ("AIRCR", 5, 1)),
  (("MPU_CTRL", "ENABLE"), ("MPU_CTRL", 0, 1)), (("MPU_CTRL", "HFNMIENA"), ("MPU_CTRL", 1, 1)),
  (("MPU_CTRL", "PRIVDEFENA"), ("MPU_CTRL", 2, 1)),
  (("MPU_TYPE", "DREGION"), ("MPU_TYPE", 8, 8)),
  (("SAU_CTRL", "ENABLE"), ("SAU_CTRL", 0, 1)), (("SAU_CTRL", "ALLNS"), ("SAU_CTRL", 1, 1)),
  (("DHCSR", "C_DEBUGEN"), ("DHCSR", 0, 1)), (("DHCSR", "C_HALT"), ("DHCSR", 1, 1)),
  (("DHCSR", "S_SDE"), ("DHCSR", 20, 1)), (("DHCSR", "S_NSUIDE"), ("DHCSR", 22, 1)),
  (("DHCSR", "S_SUIDE"), ("DHCSR", 23, 1)),
  (("DEMCR", "MON_EN"), ("DEMCR", 16, 1)), (("DEMCR", "SDME"), ("DEMCR", 20, 1)),
  (("DEMCR", "TRCENA"), ("DEMCR", 24, 1)), (("DEMCR", "UMON_EN"), ("DEMCR", 21, 1)),
  (("DWT_CTRL", "NUMCOMP"), ("DWT_CTRL", 28, 4)), (("DWT_CTRL", "NOCYCCNT"), ("DWT_CTRL", 25, 1)),
  (("DWT_CTRL", "NOTRCPKT"), ("DWT_CTRL", 27, 1)),
  (("NSACR", "CP10"), ("NSACR", 10, 1)),
  (("FPCCR", "HFRDY"), ("FPCCR", 4, 1)), (("FPCCR", "MONRDY"), ("FPCCR", 8, 1)),
  (("SHCSR", "MEMFAULTENA"), ("SHCSR", 16, 1)), (("SHCSR", "USGFAULTENA"), ("SHCSR", 18, 1)),
  (("SHCSR", "BUSFAULTENA"), ("SHCSR", 17, 1)), (("SHCSR", "SECUREFAULTENA"), ("SHCSR", 19, 1)),
  (("UFSR", "DIVBYZERO"), ("CFSR", 25, 1)), (("UFSR", "UNALIGNED"), ("CFSR", 24, 1)),
  (("UFSR", "STKOF"), ("CFSR", 20, 1)), (("UFSR", "INVPC"), ("CFSR", 18, 1)),
  (("UFSR", "INVSTATE"), ("CFSR", 17, 1)), (("UFSR", "UNDEFINSTR"), ("CFSR", 16, 1)),
  (("UFSR", "NOCP"), ("CFSR", 19, 1)),
  (("SHPR1", "PRI_4"), ("SHPR1", 0, 8)), (("SHPR1", "PRI_5"), ("SHPR1", 8, 8)), (("SHPR1", "PRI_6"), ("SHPR1", 16, 8)), (("SHPR1", "PRI_7"), ("SHPR1", 24, 8)), (("SHPR2", "PRI_8"), ("SHPR2", 0, 8)), (("SHPR2", "PRI_9"), ("SHPR2", 8, 8)), (("SHPR2", "PRI_10"), ("SHPR2", 16, 8)), (("SHPR2", "PRI_11"), ("SHPR2", 24, 8)), (("SHPR3", "PRI_12"), ("SHPR3", 0, 8)), (("SHPR3", "PRI_13"), ("SHPR3", 8, 8)), (("SHPR3", "PRI_14"), ("SHPR3", 16, 8)), (("SHPR3", "PRI_15"), ("SHPR3", 24, 8)),
  (("DAUTHCTRL", "UIDEN"), ("DAUTHCTRL", 4, 1)),
  (("DAUTHCTRL", "INTSPNIDEN"), ("DAUTHCTRL", 3, 1)),
  (("DAUTHCTRL", "SPNIDENSEL"), ("DAUTHCTRL", 2, 1))
]

/-- Writing one of these means the instruction takes an exception, which the test machine leaves
to the model of exception entry. -/
def faultStatus : List String := ["UFSR", "BFSR", "MMFSR", "HFSR", "SFSR", "CFSR", "DFSR"]

/-- Whole registers that `getVar` reads, as bits of the word they live in. -/
def wordTable : List (String × (String × Nat)) := [
  ("APSR", ("XPSR", 0xF80F0000)), ("EPSR", ("XPSR", 0x0700FC00)), ("IPSR", ("XPSR", 0x000001FF)),
  ("XPSR", ("XPSR", 0xFFFFFFFF)), ("CONTROL", ("CONTROL", 0xFFFFFFFF)),
  ("BASEPRI", ("BASEPRI", 0xFFFFFFFF))
]

/-- `CONTROL_S` and `CONTROL_NS` are `CONTROL`. -/
def unbank (r : String) : String :=
  if r.endsWith "_NS" then (r.dropEnd 3).toString
  else if r.endsWith "_S" then (r.dropEnd 2).toString
  else r

def look {κ} [BEq κ] (xs : List (κ × Val)) (k : κ) : Option Val := (xs.find? (·.1 == k)).map (·.2)

def put {κ} [BEq κ] (xs : List (κ × Val)) (k : κ) (v : Val) : List (κ × Val) :=
  (k, v) :: xs.filter (·.1 != k)

/-- The machine's state, with the platform `plat` behind memory. -/
structure State (C E P S : Type) where
  plat : Chip.Platform C E P S
  mem : S
  /-- `_RName[...]`, by the enum name with any Security state dropped. -/
  regs : List (String × Val) := []
  words : List (String × Nat) := []
  vars : List (String × Val) := []
  /-- Arrays other than the register file, such as `ExceptionActive`. -/
  arrays : List ((String × List Val) × Val) := []
  /-- The instruction being run and its length in bytes, for `_InstInfo[0]`. -/
  instr : Nat := 0
  len : Nat := 0
  /-- The address that the local exclusive monitor holds, if any. -/
  exclusive : Option Nat := none
  /-- How many UNKNOWN values the run made (each one zero here; hardware may differ). -/
  unknowns : Nat := 0

abbrev Run (C E P S : Type) := StateT (State C E P S) (Except Fault)

variable {C E P S : Type}

/-- Follow a platform's answer. Events pass; a question that needs a profile stops the run. -/
partial def resolve {α} : Chip.DevTree C E α → Except Fault α
  | .ret a => .ok a
  | .stuck w => .error (.stuck s!"platform: {repr w}")
  | .ask q k => match q, k with
    | .emit _, k => resolve (k ())
    | .any _, _ => .error (.stuck "platform asks for a number")
    | .choice _, _ => .error (.stuck "platform asks a choice")

/-- The key of core register `k` (0 to 15) in `State.regs`. -/
def regName (k : Nat) : String :=
  if k == 13 then "SP_Main" else if k == 14 then "LR" else if k == 15 then "PC" else toString k

def regKey (v : Val) : String :=
  match v with
  | .int k => regName k.toNat
  | .enum s =>
    let s := if s.startsWith "RNames" then (s.drop 6).toString else s
    if s.startsWith "SP_Main" then "SP_Main" else if s.startsWith "SP_Process" then "SP_Process" else s
  | v => s!"{repr v}"

def word (st : State C E P S) (w : String) : Nat := ((st.words.find? (·.1 == w)).map (·.2)).getD 0

/-- The physical address in an `AddressDescriptor`. -/
def paddress : Val → Option Nat
  | .record fs => match fs.find? (·.1 == "paddress") with
    | some (_, .bits _ a) => some a
    | _ => none
  | _ => none

def size? : Nat → Option Chip.Size
  | 1 => some .byte | 2 => some .half | 4 => some .word | _ => none

def prims (st : State C E P S) : String → List Val → Option Val
  | "HaveMainExt", _ => some (.bool true)
  | "HaveDSPExt", _ => some (.bool true)
  | "HaveSecurityExt", _ => some (.bool false)
  | "HaveFPExt", _ => some (.bool false)
  | "HaveMve", _ => some (.bool false)
  | "HaveLOBExt", _ => some (.bool false)
  | "HaveDWT", _ => some (.bool false)
  | "HaveITM", _ => some (.bool false)
  | "HaveFPB", _ => some (.bool false)
  | "HaveHaltingDebug", _ => some (.bool false)
  | "HaveSysTick", _ => some (.int 1)
  | "HaveAlgorithmPAC", _ => some (.enum "AlgorithmPAC_None")
  | "CurrentCond", _ => some (.bits 4 0xE)  -- outside IT blocks
  | "ProcessorID", _ => some (.int 0)
  | "IMPLEMENTATION_DEFINED Architecture version", _ => some (.bool false)  -- only Armv8.0-M
  | "IMPLEMENTATION_DEFINED IDAU present", _ => some (.bool false)
  | "IMPLEMENTATION_DEFINED SPLim check UNPRED instructions", _ => some (.bool true)
  | "IMPLEMENTATION_DEFINED Push non-violating locations", _ => some (.bool false)
  | "IMPLEMENTATION_DEFINED SPLIM exception on invalid memory access", _ => some (.bool false)
  | "EndOfInstruction", _ => some .undef
  | "DataMemoryBarrier", _ => some .undef
  | "DataSynchronizationBarrier", _ => some .undef
  | "InstructionSynchronizationBarrier", _ => some .undef
  | "BusFaultBarrier", _ => some (.bool false)
  | "SendEvent", _ => some .undef
  | "ClearExclusiveByAddress", _ => some .undef  -- one core: no other monitor to clear
  | "IsExclusiveGlobal", _ => some (.bool true)
  | "MarkExclusiveGlobal", _ => some .undef
  | "IsExclusiveLocal", [.bits _ a, _, _] => some (.bool (st.exclusive == some a))
  | _, _ => none

/-- Arrays that start as zeros: one entry per exception, a bit per Security state. -/
def zeroArrays : List (String × Val) := [("ExceptionActive", .bits 2 0), ("ExceptionPending", .bits 2 0)]

instance : ArmSem (Run C E P S) where
  getArr n a := do
    let st ← get
    match n, a with
    | "_RName", [r] => match look st.regs (regKey r) with
      | some v => pure v
      | none => throwThe Fault (.stuck s!"register {regKey r} not set")
    | "_InstInfo", [.int 0] =>
      pure (.record [("Valid", .bool true), ("Length", .int st.len), ("Opcode", .bits 32 st.instr)])
    | _, _ => match look st.arrays (n, a), zeroArrays.lookup n with
      | some v, _ | none, some v => pure v
      | none, none => throwThe Fault (.stuck s!"array {n}")
  setArr n a v := do
    match n, a with
    | "_RName", [r] => modify fun st => { st with regs := put st.regs (regKey r) v }
    | _, _ => match zeroArrays.lookup n with
      | some _ => modify fun st => { st with arrays := put st.arrays (n, a) v }
      | none => throwThe Fault (.stuck s!"write to array {n}")
  getVar n := do
    let st ← get
    match wordTable.lookup (unbank n) with
    | some (w, mask) => pure (.bits 32 (word st w &&& mask))
    | none =>
      -- A register read whole, to take fields of it later (`val = SHCSR_S; val.USGFAULTENA`).
      let fs := fieldTable.filter (·.1.1 == unbank n)
      if !fs.isEmpty then
        pure (.record (fs.map fun ((_, f), (w, lsb, width)) => (f, .bits width (word st w / 2 ^ lsb % 2 ^ width))))
      else match look st.vars n with
      | some v => pure v
      | none => pure (.enum n)
  setVar n v := do
    match wordTable.lookup (unbank n), v with
    | some (w, mask), .bits 32 x =>
      modify fun st => { st with words := (w, (word st w &&& (0xFFFFFFFF - mask)) ||| (x &&& mask)) :: st.words.filter (·.1 != w) }
    | some _, v => throwThe Fault (.typeError s!"write to {n}: {repr v}")
    | none, v => modify fun st => { st with vars := put st.vars n v }
  getFld r f := do
    let st ← get
    match fieldTable.lookup (unbank r, f) with
    | some (w, lsb, width) => pure (.bits width (word st w / 2 ^ lsb % 2 ^ width))
    | none => match r, f with
      | "_CurrentInstrExecState", "FetchAddr" => getArr' st
      | "_CurrentInstrExecState", "ITState" => pure (.bits 8 (word st "XPSR" / 2 ^ 10 % 2 ^ 8))
      | _, _ => throwThe Fault (.stuck s!"field {r}.{f} is not in the test machine's table")
  setFld r f v := do
    if faultStatus.contains (unbank r) then
      throwThe Fault (.stuck s!"takes an exception: {unbank r}.{f}")
    match fieldTable.lookup (unbank r, f), v with
    | some (w, lsb, width), .bits width' x =>
      if width != width' then throwThe Fault (.typeError s!"{r}.{f} is {width} bits, written {width'}")
      else modify fun st =>
        let old := word st w
        let cleared := old - (old / 2 ^ lsb % 2 ^ width) * 2 ^ lsb
        { st with words := (w, cleared + x * 2 ^ lsb) :: st.words.filter (·.1 != w) }
    | some _, v => throwThe Fault (.typeError s!"write to {r}.{f}: {repr v}")
    | none, _ => throwThe Fault (.stuck s!"field {r}.{f} is not in the test machine's table")
  callPrim n args := do
    let st ← get
    match n, args with
    | "_Mem", [desc, .int sz] => do
      let some addr := paddress desc | throwThe Fault (.typeError "_Mem address")
      let some s := size? sz.toNat | throwThe Fault (.typeError "_Mem size")
      match resolve (st.plat.load st.mem (BitVec.ofNat 32 addr) s) with
      | .ok (v, mem) => set { st with mem } ; pure (.tuple [.bool false, .bits (8 * s.bytes) v.toNat])
      | .error e => throwThe Fault e
    | "_Mem", [desc, .int sz, .bits _ v] => do
      let some addr := paddress desc | throwThe Fault (.typeError "_Mem address")
      let some s := size? sz.toNat | throwThe Fault (.typeError "_Mem size")
      match resolve (st.plat.store st.mem (BitVec.ofNat 32 addr) s (BitVec.ofNat 32 v)) with
      | .ok mem => set { st with mem } ; pure (.bool false)
      | .error e => throwThe Fault e
    | "MarkExclusiveLocal", [.bits _ a, _, _] => modify (fun st => { st with exclusive := some a }) ; pure .undef
    | "ClearExclusiveLocal", _ => modify (fun st => { st with exclusive := none }) ; pure .undef
    | _, _ => match prims st n args with
      | some v => pure v
      | none => throwThe Fault (.stuck s!"no definition of {n}")
  unknown _ w := do
    modify fun st => { st with unknowns := st.unknowns + 1 }
    pure (.bits w 0)
where
  getArr' (st : State C E P S) : Run C E P S Val :=
    match look st.regs "PC" with
    | some v => pure v
    | none => throwThe Fault (.stuck "PC not set")

/-! Flat RAM as a platform: `size` bytes from `base`; anything else is an address the test machine
doesn't model. -/

structure Ram where
  base : Nat
  bytes : Array UInt8

def ram : Chip.Platform Empty Empty Empty Ram where
  load s a z :=
    let off := a.toNat - s.base
    if a.toNat < s.base || off + z.bytes > s.bytes.size then .stuck .address else
    let v := (List.range z.bytes).foldr (fun k acc => acc * 256 + (s.bytes[off + k]!).toNat) 0
    .ret (BitVec.ofNat 32 v, s)
  store s a z v :=
    let off := a.toNat - s.base
    if a.toNat < s.base || off + z.bytes > s.bytes.size then .stuck .address else
    let put (b : Array UInt8) (k : Nat) := b.set! (off + k) (UInt8.ofNat (v.toNat / 2 ^ (8 * k) % 256))
    .ret { s with bytes := (List.range z.bytes).foldl put s.bytes }
  step s := .ret s
  irq _ _ := false
  input s _ := .ret s
  device _ := false
  block _ := 0

end M33
