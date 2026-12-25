/-! Runtime for Lean code that `asl2lean.py` generates from Arm pseudocode (ASL).

Values are dynamically checked: an ASL `bits(N)` is `Val.bits N v`, and a width mismatch raises
`Fault.typeError` instead of failing to compile. This keeps the translation mechanical, so that a
reviewer can compare each generated definition with the manual line by line. The generated model is
a reference oracle and a first draft. Proofs use a hand-refined model that is tested against it.

State lives behind `ArmSem`, so the same code runs on the toy machine below or on the chip model's
request trees. -/

namespace ASL

inductive Val where
  | int (i : Int)
  | bits (w : Nat) (v : Nat)
  | bool (b : Bool)
  | enum (s : String)
  | str (s : String)
  /-- A bitstring pattern with `x` for any bit, only in `case` and `IN`. -/
  | mask (s : String)
  | tuple (xs : List Val)
  /-- A record such as `ExcInfo`, by field name. -/
  | record (fs : List (String × Val))
  /-- `-` in a `case` pattern such as `when (1, -)`: matches anything. -/
  | any
  | undef
  deriving Repr, BEq, Inhabited

inductive Fault where
  | unpredictable
  | undefined
  | see (s : String)
  | implDefined (s : String)
  | typeError (s : String)
  | assertFailed
  /-- Reached something the model leaves out. -/
  | stuck (s : String)
  deriving Repr, BEq, Inhabited

/-- Machine state and the parts of the architecture that are not pseudocode. -/
class ArmSem (m : Type → Type) extends Monad m, MonadExceptOf Fault m where
  /-- `name[args]` for arrays that no translated getter defines, such as `_R` or `_Mem`. -/
  getArr : String → List Val → m Val
  setArr : String → List Val → Val → m Unit
  /-- Global variables, such as `_PC` or `EventRegistered`. -/
  getVar : String → m Val
  setVar : String → Val → m Unit
  /-- Fields of system registers, such as `APSR.N`. -/
  getFld : String → String → m Val
  setFld : String → String → Val → m Unit
  /-- Functions that the manual leaves to the implementation or describes only in prose. -/
  callPrim : String → List Val → m Val
  /-- An UNKNOWN value of the given type; a model may choose any. -/
  unknown : String → Nat → m Val

variable {m : Type → Type} [ArmSem m]

instance : Inhabited (m Val) := ⟨pure .undef⟩

def fail {α} (f : Fault) : m α := throwThe Fault f

def mask (w : Nat) (v : Int) : Nat := (v % (2 ^ w : Int)).toNat

def bitsOfInt (w : Nat) (v : Int) : Val := .bits w (mask w v)

def signed (w v : Nat) : Int := if w > 0 && v ≥ 2 ^ (w - 1) then (v : Int) - 2 ^ w else v

def toInt : Val → m Int
  | .int i => pure i
  | .bits _ v => pure v
  | v => fail (.typeError s!"integer expected, got {repr v}")

def toNat (v : Val) : m Nat := do
  let i ← toInt v
  if i < 0 then fail (.typeError "negative width or index") else pure i.toNat

def truthy : Val → m Bool
  | .bool b => pure b
  | .bits 1 v => pure (v == 1)
  | v => fail (.typeError s!"boolean expected, got {repr v}")

def lit (s : String) : Val :=
  .bits s.length (s.foldl (fun acc c => 2 * acc + (if c == '1' then 1 else 0)) 0)

def arith (name : String) (fi : Int → Int → Int) : Val → Val → m Val
  | .int a, .int b => pure (.int (fi a b))
  | .bits w a, .bits w' b =>
    if w == w' then pure (bitsOfInt w (fi a b)) else fail (.typeError s!"{name}: widths {w} and {w'}")
  | .bits w a, .int b => pure (bitsOfInt w (fi a b))
  | a, b => fail (.typeError s!"{name}: {repr a} and {repr b}")

def add := arith (m := m) "+" (· + ·)
def sub := arith (m := m) "-" (· - ·)
def mul := arith (m := m) "*" (· * ·)

def divInt (a b : Val) : m Val := do
  let a ← toInt a; let b ← toInt b
  if b == 0 then fail (.typeError "DIV by zero") else pure (.int (Int.fdiv a b))

def modInt (a b : Val) : m Val := do
  let a ← toInt a; let b ← toInt b
  if b == 0 then fail (.typeError "MOD by zero") else pure (.int (Int.fmod a b))

def bitwise (name : String) (f : Nat → Nat → Nat) : Val → Val → m Val
  | .bits w a, .bits w' b =>
    if w == w' then pure (.bits w (f a b)) else fail (.typeError s!"{name}: widths {w} and {w'}")
  | .bool a, .bool b => pure (.bool (f (if a then 1 else 0) (if b then 1 else 0) == 1))
  | a, b => fail (.typeError s!"{name}: {repr a} and {repr b}")

def band := bitwise (m := m) "AND" Nat.land
def bor := bitwise (m := m) "OR" Nat.lor
def beor := bitwise (m := m) "EOR" Nat.xor

def shl : Val → Val → m Val
  | .int a, b => do pure (.int (a * 2 ^ (← toNat b)))
  | .bits w a, b => do pure (.bits w (mask w (a * 2 ^ (← toNat b))))
  | a, _ => fail (.typeError s!"<<: {repr a}")

def shr : Val → Val → m Val
  | .int a, b => do pure (.int (Int.fdiv a (2 ^ (← toNat b))))
  | .bits w a, b => do pure (.bits w (a / 2 ^ (← toNat b)))
  | a, _ => fail (.typeError s!">>: {repr a}")

def pow (a b : Val) : m Val := do pure (.int ((← toInt a) ^ (← toNat b)))

def concat : Val → Val → m Val
  | .bits w a, .bits w' b => pure (.bits (w + w') (a * 2 ^ w' + b))
  | a, b => fail (.typeError s!":: {repr a} and {repr b}")

def cmp (_name : String) (f : Int → Int → Bool) (a b : Val) : m Val := do
  pure (.bool (f (← toInt a) (← toInt b)))

def lt := cmp (m := m) "<" (· < ·)
def le := cmp (m := m) "<=" (· ≤ ·)
def gt := cmp (m := m) ">" (· > ·)
def ge := cmp (m := m) ">=" (· ≥ ·)

def matchesMask (p : String) (w v : Nat) : Bool :=
  p.length == w && (List.range w).all fun i =>
    let c := p.toList[w - 1 - i]!
    c == 'x' || c == 'X' || (c == '1') == (v / 2 ^ i % 2 == 1)

partial def eqv : Val → Val → m Bool
  | .any, _ | _, .any => pure true
  | .tuple xs, .tuple ys =>
    if xs.length != ys.length then pure false
    else (xs.zip ys).allM fun (a, b) => eqv a b
  | .mask p, .bits w v | .bits w v, .mask p => pure (matchesMask p w v)
  | .bits w a, .bits w' b =>
    if w == w' then pure (a == b) else fail (.typeError s!"==: widths {w} and {w'}")
  | .int a, .bits _ b | .bits _ b, .int a => pure (a == b)
  | a, b => pure (a == b)

def eq (a b : Val) : m Val := do pure (.bool (← eqv a b))
def ne (a b : Val) : m Val := do pure (.bool !(← eqv a b))

def inSet (a : Val) (xs : List Val) : m Val := do
  for x in xs do
    if ← eqv a x then return .bool true
  return .bool false

/-- `a IN {xs, lo..hi, ...}`. -/
def inRanges (a : Val) (xs : List Val) (rs : List (Val × Val)) : m Val := do
  if ← truthy (← inSet a xs) then return .bool true
  let i ← toInt a
  for (lo, hi) in rs do
    if (← toInt lo) ≤ i && i ≤ (← toInt hi) then return .bool true
  return .bool false

/-- `RoundTowardsZero(Real(a) / Real(b))`, the only use of reals in the integer subset. -/
def quotTowardsZero (a b : Val) : m Val := do
  let a ← toInt a; let b ← toInt b
  if b == 0 then fail (.typeError "division by zero") else pure (.int (Int.tdiv a b))

def quotDown (a b : Val) : m Val := do
  let a ← toInt a; let b ← toInt b
  if b == 0 then fail (.typeError "division by zero") else pure (.int (Int.fdiv a b))

def neg (a : Val) : m Val := do pure (.int (- (← toInt a)))

def lnot : Val → m Val
  | .bool b => pure (.bool !b)
  | .bits w v => pure (.bits w (2 ^ w - 1 - v))
  | a => fail (.typeError s!"NOT: {repr a}")

def slice (x hi lo : Val) : m Val := do
  let hiI ← toInt hi; let lo ← toNat lo
  if hiI + 1 == (lo : Int) then pure (.bits 0 0) else
  let hi ← toNat hi
  if hi < lo then fail (.typeError "slice hi < lo") else
  match x with
  | .bits w v =>
    if hi ≥ w then fail (.typeError s!"slice <{hi}:{lo}> of bits({w})")
    else pure (.bits (hi - lo + 1) (v / 2 ^ lo % 2 ^ (hi - lo + 1)))
  | .int i => pure (.bits (hi - lo + 1) (mask (hi - lo + 1) (Int.fdiv i (2 ^ lo))))
  | a => fail (.typeError s!"slice of {repr a}")

def setSlice (x hi lo y : Val) : m Val := do
  let hi ← toNat hi; let lo ← toNat lo
  match x, y with
  | .bits w v, .bits w' u =>
    if w' != hi - lo + 1 || hi ≥ w then fail (.typeError "slice assignment width") else
    let field := 2 ^ (hi - lo + 1) - 1
    let cleared := v - (v / 2 ^ lo % 2 ^ (hi - lo + 1)) * 2 ^ lo
    pure (.bits w (cleared + (u &&& field) * 2 ^ lo))
  | a, _ => fail (.typeError s!"slice assignment to {repr a}")

def nth (t : Val) (i : Nat) : m Val :=
  match t with
  | .tuple xs => match xs[i]? with
    | some v => pure v
    | none => fail (.typeError "tuple index")
  | _ => fail (.typeError "tuple expected")

/-- A field not yet written, of a record declared without a value, is `undef` (UNKNOWN in ASL):
using it as a value is a type error, but writing a field inside it builds the record. -/
def getField (r : Val) (f : String) : m Val :=
  match r with
  | .record fs => match fs.find? (·.1 == f) with
    | some (_, v) => pure v
    | none => pure .undef
  | .undef => pure .undef
  | _ => fail (.typeError s!"field {f} of a non-record")

def setField (r : Val) (f : String) (v : Val) : m Val :=
  match r with
  | .record fs => pure (.record ((f, v) :: fs.filter (·.1 != f)))
  | .undef => pure (.record [(f, v)])
  | _ => fail (.typeError s!"field {f} of a non-record")

def range (lo hi : Val) (down : Bool) : m (List Val) := do
  let lo ← toInt lo; let hi ← toInt hi
  let n := (if down then lo - hi else hi - lo) + 1
  if n ≤ 0 then return []
  let xs := List.range n.toNat |>.map fun (k : Nat) => Val.int (if down then lo - (k : Int) else lo + (k : Int))
  return xs

def assert (b : Bool) : m Unit := if b then pure () else fail .assertFailed

/-! Functions that ASL treats as built in. -/

def prim_UInt (x : Val) : m Val := do pure (.int (← toInt x))
def prim_SInt : Val → m Val
  | .bits w v => pure (.int (signed w v))
  | v => fail (.typeError s!"SInt: {repr v}")
def prim_ZeroExtend (x n : Val) : m Val := do
  match x with
  | .bits w v => let n ← toNat n; if n < w then fail (.typeError "ZeroExtend shrinks") else pure (.bits n v)
  | v => fail (.typeError s!"ZeroExtend: {repr v}")
def prim_SignExtend (x n : Val) : m Val := do
  match x with
  | .bits w v => let n ← toNat n; if n < w then fail (.typeError "SignExtend shrinks") else pure (bitsOfInt n (signed w v))
  | v => fail (.typeError s!"SignExtend: {repr v}")
def prim_Zeros (n : Val) : m Val := do pure (.bits (← toNat n) 0)
def prim_Ones (n : Val) : m Val := do let n ← toNat n; pure (.bits n (2 ^ n - 1))
def prim_IsZero : Val → m Val
  | .bits _ v => pure (.bool (v == 0))
  | v => fail (.typeError s!"IsZero: {repr v}")
def prim_IsZeroBit (x : Val) : m Val := do pure (if ← truthy (← prim_IsZero x) then .bits 1 1 else .bits 1 0)
def prim_IsOnes : Val → m Val
  | .bits w v => pure (.bool (v == 2 ^ w - 1))
  | v => fail (.typeError s!"IsOnes: {repr v}")
def prim_NOT (x : Val) : m Val := lnot x
def prim_Align (x n : Val) : m Val := do
  let n ← toNat n
  match x with
  | .bits w v => pure (.bits w (v / n * n))
  | .int i => pure (.int (Int.fdiv i n * n))
  | v => fail (.typeError s!"Align: {repr v}")
def prim_BitCount : Val → m Val
  | .bits w v => pure (.int ((List.range w).countP fun i => v / 2 ^ i % 2 == 1))
  | v => fail (.typeError s!"BitCount: {repr v}")
def prim_CountLeadingZeroBits : Val → m Val
  | .bits w v => pure (.int (w - Nat.log2 v - (if v == 0 then 0 else 1)))
  | v => fail (.typeError s!"CountLeadingZeroBits: {repr v}")
def prim_Len : Val → m Val
  | .bits w _ => pure (.int w)
  | v => fail (.typeError s!"Len: {repr v}")
def prim_Min (a b : Val) : m Val := do pure (.int (min (← toInt a) (← toInt b)))
def prim_Max (a b : Val) : m Val := do pure (.int (max (← toInt a) (← toInt b)))
def prim_Abs (a : Val) : m Val := do pure (.int (← toInt a).natAbs)
def prim_Replicate (x n : Val) : m Val := do
  match x with
  | .bits w v =>
    let n ← toNat n
    pure (.bits (w * n) ((List.range n).foldl (fun acc _ => acc * 2 ^ w + v) 0))
  | v => fail (.typeError s!"Replicate: {repr v}")

/-! A toy machine, for running generated code in tests. -/

structure Toy where
  arrays : List ((String × List Val) × Val) := []
  vars : List (String × Val) := []
  fields : List ((String × String) × Val) := []
  deriving Inhabited

abbrev ToyM := StateT Toy (Except Fault)

private def look {κ} [BEq κ] (xs : List (κ × Val)) (k : κ) : Val :=
  (xs.find? (·.1 == k)).map (·.2) |>.getD .undef

instance : ArmSem ToyM where
  getArr n a := do return look (← get).arrays (n, a)
  setArr n a v := modify fun s => { s with arrays := ((n, a), v) :: s.arrays.filter (·.1 != (n, a)) }
  getVar n := do return look (← get).vars n
  setVar n v := modify fun s => { s with vars := (n, v) :: s.vars.filter (·.1 != n) }
  getFld r f := do return look (← get).fields (r, f)
  setFld r f v := modify fun s => { s with fields := ((r, f), v) :: s.fields.filter (·.1 != (r, f)) }
  callPrim n _ := throwThe Fault (.stuck s!"no definition of {n}")
  unknown _ w := pure (.bits w 0)

end ASL
