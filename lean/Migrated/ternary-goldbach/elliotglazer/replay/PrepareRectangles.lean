import Lean
open Lean
namespace FastRect
inductive OpCode where
  | lit (r : Rat) | input (i : Nat) | pi | add | neg | mul | inv | min | max | sqrt | atan | exp | log
  deriving DecidableEq
structure TemplateStep where
  code : OpCode
  left : Nat
  right : Nat
  deriving DecidableEq
inductive MathExpr where
  | rational (x : Rat) | varRef (i : Nat) | pi
  | unary (code : OpCode) (a : MathExpr)
  | binary (code : OpCode) (a b : MathExpr)
namespace MathExpr
def C (q : Rat) := rational q

def plus := binary OpCode.add

def times := binary OpCode.mul

def minus (a b : MathExpr) := plus a (unary .neg b)

def divide (a b : MathExpr) := times a (unary .inv b)

def minimum := binary OpCode.min

def maximum := binary OpCode.max

def abs' (a : MathExpr) := maximum a (unary .neg a)

def power (a : MathExpr) (n : Nat) : MathExpr :=
  if h : n < 2 then if n=0 then C 1 else a
  else
    let half := power a (n/2)
    let sq := times half half
    if n%2=0 then sq else times sq a
termination_by n
decreasing_by omega

def sqrt' := unary OpCode.sqrt

def exp' := unary OpCode.exp

def log' := unary OpCode.log

def atan' := unary OpCode.atan

def diskInvExpr (w : MathExpr) :=
  unary .inv (log' (divide (C 10) (sqrt' (plus (C (9/4)) (power w 2)))))

def cellExpr (st θ gap : MathExpr) (i : Nat) :=
  let down := exp' (unary .neg (times gap st))
  let up := exp' (times θ st)
  let mesh := exp' (times pi st)
  let ch := divide (plus (power mesh i) (power (unary .inv mesh) i)) (C 2)
  minimum (times (sqrt' (times (C 2) pi)) (power down i))
    (times (sqrt' (divide pi ch)) (power up (i+1)))

def sumExpr (f : Nat → MathExpr) : Nat → MathExpr
  | 0 => C 0
  | n+1 => plus (sumExpr f n) (f n)

def clippedExpr (m i : Nat) (st θ d : MathExpr) := if i < m then cellExpr st θ d i else C 0

def coeffExpr (m : Nat) (st θ₀ θ₁ d₀ d₁ : MathExpr) :=
  sumExpr (fun j => times
    (maximum (minus (clippedExpr m j st θ₁ d₁) (clippedExpr m (j+1) st θ₀ d₀)) (C 0))
    (diskInvExpr (times (C ((j+1:Nat):Rat)) st))) m

def jExpr (Q Y : MathExpr) :=
  log' (divide (times (times (times (times (C 1400) (power Q 9)) (plus Q (C 1))) (plus Y (C 22)))
    (power (times (C (5/4)) (plus Y (C 11))) 10)) (C (355/1000)))

def rayExpr (q d A W Y : MathExpr) :=
  let r := exp' (unary .neg (times d W))
  let u := unary .inv (minus (C 1) r)
  let k := times (times (sqrt' (times (C 2) pi)) (exp' (unary .neg (times d A)))) (diskInvExpr (divide W (C 2)))
  times (times k u) (plus (jExpr q Y) (times (times (divide (times (C 11) W) Y) r) u))

def sizeExpr (t : MathExpr) :=
  sqrt' (plus (C 1) (power (times (times (C 2) pi) t) 2))

def angleExpr (t : MathExpr) := atan' (times (times (C 2) pi) t)

def slowExpr (iszero : Bool) (t : MathExpr) :=
  if iszero then divide pi (C 2) else atan' (divide (C 1) (times (times (C 2) pi) t))

def anchorExpr (a w d : MathExpr) := maximum (plus a (divide w (C 2))) (divide (C 1) d)

def profileExpr (m : Nat) (q st w l r : MathExpr) (lzero rzero : Bool) :=
  let a := times (C (m:Rat)) st
  let al := angleExpr l
  let ah := angleExpr r
  let gl := slowExpr lzero l
  let gs := slowExpr rzero r
  let gf := plus (divide pi (C 2)) al
  let ys := anchorExpr a w gs
  let yf := anchorExpr a w gf
  let center := times (coeffExpr m st al ah gl gs) (jExpr q (C 0))
  divide (plus (plus center (rayExpr q gs a w ys)) (rayExpr q gf a w yf)) (sqrt' (sizeExpr l))

def verticalExpr (q V R gap : MathExpr) :=
  let D := log' (divide (times (times (C 512) (power q 9)) (plus q (C 1))) (C (355/1000)))
  let coef := times (plus (divide (C 2) (log' (C 2))) (C (48/10)))
    (plus (times (C 2) (plus D (C 37))) (C (26/10)))
  divide (times (times coef (sqrt' (times (C 2) pi))) (plus (C 1) (divide (sqrt' V) R))) (times pi gap)

def trivialExpr (q a b U V θ : MathExpr) :=
  let mag := maximum (abs' (minus a (log' V))) (abs' (minus b (log' U)))
  times (divide (jExpr q (C 0)) (log' (C 5))) (sqrt' (plus (power mag 2) (power θ 2)))

def scaleExpr (b q E R G U T V : MathExpr) :=
  let sq := sqrt' q
  let first := times (divide (times b sq) R) G
  let correction := times (times (plus (C 1) sq) (divide (log' q) (log' (C 2)))) (plus (C 1) b)
  plus first (times (divide b E) (plus (times sq (plus (plus (plus U (C 7)) T) V)) correction))

def rectExpr (m : Nat) (a b c q₀ q h W l r : MathExpr) (lz rz : Bool) :=
  let U := sizeExpr l
  let V := sizeExpr r
  let R := exp' (divide a (C 2))
  let t := trivialExpr q a b U V (angleExpr r)
  let v := verticalExpr q V R (slowExpr rz r)
  plus (minimum c (divide (times b (sqrt' (divide (C 2) q₀))) U))
    (scaleExpr b q (exp' a) R (profileExpr m q h W l r lz rz)
      (profileExpr 32 q (C (4/32)) (C 7) (C 0) (C 0) true true) t v)
end MathExpr
open MathExpr

deriving instance Hashable for OpCode
deriving instance Hashable for TemplateStep

/-- Nine coordinates shared by the certificate generator and the rectangle theorem. -/
def rectangleFormula (m : Nat) (lz rz : Bool) : MathExpr :=
  rectExpr m (.varRef 0) (.varRef 1) (.varRef 2) (.varRef 3) (.varRef 4) (.varRef 5)
    (.varRef 6) (.varRef 7) (.varRef 8) lz rz

private structure Pool where
  existing : Std.HashMap TemplateStep Nat := {}
  program : Array TemplateStep := #[]

private def intern (c : OpCode) (l r : Nat) : StateM Pool Nat := do
  let s ← get
  let k := TemplateStep.mk c l r
  if let some j := s.existing[k]? then return j
  let j := s.program.size
  set (⟨s.existing.insert k j,s.program.push k⟩ : Pool)
  return j

private def visit : MathExpr → StateM Pool Nat
  | .rational x => intern (.lit x) 0 0
  | .varRef j => intern (.input j) 0 0
  | .pi => intern .pi 0 0
  | .unary c a => do intern c (← visit a) 0
  | .binary c a b => do intern c (← visit a) (← visit b)

/-- Untrusted compilation. The decoded program is compared with rectangleFormula in the kernel. -/
def rectangleTape (m : Nat) (lz rz : Bool) : Nat × Array TemplateStep :=
  let (idx,s) := (visit (rectangleFormula m lz rz)).run {}
  (idx,s.program)

private def tag : OpCode → String
  | .input i => s!"input {i}" | .lit x => s!"lit {x.num}/{x.den}" | .pi => "pi"
  | .add => "add" | .neg => "neg" | .mul => "mul" | .inv => "inv"
  | .min => "min" | .max => "max" | .sqrt => "sqrt" | .atan => "atan" | .exp => "exp" | .log => "log"

def writeTape (path : System.FilePath) (m : Nat) (lz rz : Bool) : IO Unit := do
  let (j,is) := rectangleTape m lz rz
  let nodes := is.map fun i => Json.arr #[toJson (tag i.code),toJson i.left,toJson i.right]
  IO.FS.writeFile path <| (Json.mkObj [("root",toJson j),("nodes",.arr nodes)]).compress
end FastRect

def main : IO Unit := do
  for m in [1,2,4,8,16,32] do
    for (name,lz,rz) in [("positive",false,false),("touching",true,false),("zero",true,true)] do
      FastRect.writeTape s!"candidate-{m}-{name}.json" m lz rz
