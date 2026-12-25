module

/-! Words, addresses and access sizes of a 32-bit bus. -/

@[expose] public section
namespace Chip

abbrev Word := BitVec 32
abbrev Addr := BitVec 32

/-- The width of one bus access. A value of a narrower access sits in the low bits of a `Word`,
and the rest are zero. -/
inductive Size | byte | half | word
  deriving DecidableEq, Repr

namespace Size

def bytes : Size → Nat
  | .byte => 1
  | .half => 2
  | .word => 4

def bits (s : Size) : Nat := 8 * s.bytes

/-- `v` cut to the width, as the bus carries it. -/
def trunc (s : Size) (v : Word) : Word := v &&& BitVec.ofNat 32 (2 ^ s.bits - 1)

/-- Whether `a` is a multiple of the width. -/
def aligned (s : Size) (a : Addr) : Bool := a.toNat % s.bytes == 0

end Size
end Chip
