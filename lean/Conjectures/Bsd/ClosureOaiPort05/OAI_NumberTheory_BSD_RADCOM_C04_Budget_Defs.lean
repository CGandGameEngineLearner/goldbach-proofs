import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/C04/Budget/Defs.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.C04.Budget.Defs -/
section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Budget

 
inductive Term (I : Type*) (J : Type*)
  | bot | top
  | atom : I → J → Term I J
  | sup : Term I J → Term I J → Term I J
  | inf : Term I J → Term I J → Term I J

variable {I : Type*} {J : Type*}

section Eval
variable {L : Type*} [Lattice L]

def Term.eval (lo hi : L) (x : I → J → L) : Term I J → L
  | .bot => lo
  | .top => hi
  | .atom i j => x i j
  | .sup a b => Term.eval lo hi x a ⊔ Term.eval lo hi x b
  | .inf a b => Term.eval lo hi x a ⊓ Term.eval lo hi x b

 
def Term.evalK (lo hi : L) (x : I → J → L) : Term I J → L :=
  Term.eval (L := Lᵒᵈ) hi lo x
end Eval

variable [Fintype J]

 
def Term.cover (i : I) (t : Term I J) : Term I J :=
  (Finset.univ : Finset J).toList.foldl (fun u j => u.sup (.atom i j)) t

structure Law (b : Term I J → ℝ) : Prop where
  bot : b .bot = 0
  submod (t u : Term I J) : b (t.sup u) + b (t.inf u) ≤ b t + b u
  cover (i : I) (t : Term I J) : b (t.cover i) = b .top

def defect (b : Term I J → ℝ) (i : I) : ℝ :=
  (∑ j, b (.atom i j)) - b .top

end OAI.NumberTheory.BSD.RADCOM.C04.Budget
