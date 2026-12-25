module

public import Chip.Base.Word

/-! Register descriptions, as `tools/svd2model` generates them from a chip's CMSIS-SVD file and
its reviewed corrections: where each register sits, its reset value, and what a write does to each
field. Peripheral models use them for the plain part of a register's behaviour. -/

@[expose] public section
namespace Chip.Desc

inductive Access | readOnly | writeOnly | readWrite | writeOnce | readWriteOnce
  deriving DecidableEq, Repr

/-- What a write of a 1 or a 0 does to a field (CMSIS-SVD `modifiedWriteValues`). -/
inductive WriteAction
  | modify | oneToClear | oneToSet | oneToToggle | zeroToClear | zeroToSet | zeroToToggle
  | clear | set
  deriving DecidableEq, Repr

/-- What a read does to a field (CMSIS-SVD `readAction`). The peripheral model carries it out. -/
inductive ReadAction | clear | set | modify | modifyExternal
  deriving DecidableEq, Repr

structure Field where
  name : String
  lsb : Nat
  width : Nat
  access : Access := .readWrite
  write : WriteAction := .modify
  read : Option ReadAction := none
  deriving Repr

structure Register where
  name : String
  offset : Nat
  size : Nat := 32
  access : Access := .readWrite
  reset : Nat
  resetMask : Nat := 0xFFFFFFFF
  fields : List Field
  deriving Repr

structure Peripheral where
  name : String
  base : Nat
  size : Nat
  interrupts : List (String × Nat)
  registers : List Register
  deriving Repr

namespace Field

def mask (f : Field) : Word := BitVec.ofNat 32 ((2 ^ f.width - 1) <<< f.lsb)

def get (f : Field) (v : Word) : Nat := (v.toNat >>> f.lsb) % 2 ^ f.width

def set (f : Field) (v : Word) (x : Nat) : Word :=
  (v &&& ~~~f.mask) ||| (BitVec.ofNat 32 (x <<< f.lsb) &&& f.mask)

/-- The field's bits after software writes `w` over `old`. -/
def written (f : Field) (old w : Word) : Word :=
  let m := f.mask
  let bits : Word := match f.access, f.write with
    | .readOnly, _ => old
    | _, .modify => w
    | _, .oneToClear => old &&& ~~~w
    | _, .oneToSet => old ||| w
    | _, .oneToToggle => old ^^^ w
    | _, .zeroToClear => old &&& w
    | _, .zeroToSet => old ||| ~~~w
    | _, .zeroToToggle => old ^^^ ~~~w
    | _, .clear => 0
    | _, .set => m
  bits &&& m

end Field

namespace Register

/-- The bits that belong to some field. The rest are reserved and keep their value. -/
def fieldMask (r : Register) : Word := r.fields.foldl (fun m f => m ||| f.mask) 0

def resetValue (r : Register) : Word := BitVec.ofNat 32 r.reset

/-- The register after software writes `w`: each field as its write action says, reserved bits
unchanged. -/
def write (r : Register) (old w : Word) : Word :=
  r.fields.foldl (fun acc f => (acc &&& ~~~f.mask) ||| f.written old w) old

def field? (r : Register) (name : String) : Option Field := r.fields.find? (·.name == name)

end Register

namespace Peripheral

def register? (p : Peripheral) (name : String) : Option Register :=
  p.registers.find? (·.name == name)

/-- The register at an offset. -/
def at? (p : Peripheral) (offset : Nat) : Option Register :=
  p.registers.find? (·.offset == offset)

def resetValues (p : Peripheral) : List (Nat × Word) :=
  p.registers.map fun r => (r.offset, r.resetValue)

end Peripheral
end Chip.Desc
