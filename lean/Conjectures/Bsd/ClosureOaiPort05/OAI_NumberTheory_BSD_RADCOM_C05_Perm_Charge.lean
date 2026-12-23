import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/C05/Perm/Charge.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.C05.Perm.Charge -/
section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PermCharge

 
def signVal (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

 
abbrev Signs (I : Type*) := (I → ZMod 2) × (I → ZMod 2)

variable {I : Type*} [Fintype I] (π : Equiv.Perm I)

 
def parity (z : Signs I) : ZMod 2 :=
  ∑ i, z.1 i * z.2 (π i)

 
def slope (x y : I → ℝ) : ℝ :=
  (∑ i, x i * y (π i)) / Real.sqrt (Fintype.card I)

 
def single (z : Signs I) : ℝ :=
  slope π (fun i => signVal (z.1 i)) (fun i => signVal (z.2 i))

 
def pooled {n : ℕ} (z : Fin n → Signs I) : ℝ :=
  ∑ t, single π (z t)

end OAI.NumberTheory.BSD.RADCOM.PermCharge
