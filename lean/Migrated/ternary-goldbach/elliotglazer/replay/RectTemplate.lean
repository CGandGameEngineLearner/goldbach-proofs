import FormulaRect
import Lean.Data.Json

open Lean
namespace GoldbachEnergy
open MathExpr

deriving instance Hashable for OpCode
deriving instance Hashable for TemplateStep

/-- Nine coordinates shared by the certificate generator and the rectangle theorem. -/
def rectangleFormula (m : ℕ) (lz rz : Bool) : MathExpr :=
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
def rectangleTape (m : ℕ) (lz rz : Bool) : Nat × Array TemplateStep :=
  let (idx,s) := (visit (rectangleFormula m lz rz)).run {}
  (idx,s.program)

private def tag : OpCode → String
  | .input i => s!"input {i}" | .lit x => s!"lit {x.num}/{x.den}" | .pi => "pi"
  | .add => "add" | .neg => "neg" | .mul => "mul" | .inv => "inv"
  | .min => "min" | .max => "max" | .sqrt => "sqrt" | .atan => "atan" | .exp => "exp" | .log => "log"

def writeTape (path : System.FilePath) (m : ℕ) (lz rz : Bool) : IO Unit := do
  let (j,is) := rectangleTape m lz rz
  let nodes := is.map fun i => Json.arr #[toJson (tag i.code),toJson i.left,toJson i.right]
  IO.FS.writeFile path <| (Json.mkObj [("root",toJson j),("nodes",.arr nodes)]).compress
end GoldbachEnergy

def main : IO Unit := do
  for m in [1,2,4,8,16,32] do
    for (name,lz,rz) in [("positive",false,false),("touching",true,false),("zero",true,true)] do
      GoldbachEnergy.writeTape s!"rectangle-{m}-{name}.json" m lz rz
