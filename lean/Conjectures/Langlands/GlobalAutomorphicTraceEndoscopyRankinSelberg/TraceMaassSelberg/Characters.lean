
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.FiniteSpectrum
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases


namespace LanglandsAutomorphic.TraceMaassSelberg.Examples
open DihedralGroup
abbrev Triangle := DihedralGroup 3
abbrev Square := DihedralGroup 4

def triangleAction : Triangle → Equiv.Perm (ZMod 3)
  | r i => Equiv.addLeft i
  | sr i => Equiv.subLeft (-i)

def triangleHom : Triangle →* Equiv.Perm (ZMod 3) where
  toFun := triangleAction
  map_one' := by ext x; exact zero_add _
  map_mul' := by
    have h : ∀ a b : Triangle, ∀ x : ZMod 3,
        triangleAction (a*b) x = triangleAction a (triangleAction b x) := by decide +kernel
    exact fun a b => Equiv.ext (h a b)

/-- Identify the triangle presentation with the full symmetric group on three letters. -/
noncomputable def symmetricThree : Triangle ≃* Equiv.Perm (ZMod 3) :=
  MulEquiv.ofBijective triangleHom (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => ?_, by rw [card, Fintype.card_perm, ZMod.card]; rfl⟩
    have ht : ∀ x y : Triangle, (∀ i : ZMod 3, triangleAction x i = triangleAction y i) →
        x = y := by decide +kernel
    exact ht a b (fun i => congrArg (fun p : Equiv.Perm (ZMod 3) => p i) h))

def sign {n : ℕ} : DihedralGroup n → ℤ
  | r _ => 1
  | sr _ => -1

def parity : Square → ℤ
  | r i | sr i => if i = 0 ∨ i = 2 then 1 else -1

def std : Triangle → ℤ
  | r i => if i = 0 then 2 else -1
  | sr _ => 0

def planeChar : Square → ℤ
  | r i => if i = 0 then 2 else if i = 2 then -2 else 0
  | sr _ => 0

def triRows : Fin 3 → Triangle → ℤ := ![fun _ => 1, sign, std]
def sqRows : Fin 5 → Square → ℤ := ![fun _ => 1, sign, parity, fun g => sign g * parity g,
  planeChar]

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def matrices {n : ℕ} (R S : Mat) : DihedralGroup n → Mat
  | r i => R ^ i.val
  | sr i => S * R ^ i.val

def triMatrix : Triangle → Mat := matrices !![0,-1;1,-1] !![0,1;1,0]
def sqMatrix : Square → Mat := matrices !![0,-1;1,0] !![1,0;0,-1]

set_option maxHeartbeats 3000000 in
theorem triModels (i : Fin 3) : Realizes (triRows i) := by
  fin_cases i
  · apply integral_line <;> decide +kernel
  · apply integral_line <;> decide +kernel
  · apply integral_model _ triMatrix <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem sqModels (i : Fin 5) : Realizes (sqRows i) := by
  fin_cases i
  · apply integral_line <;> decide +kernel
  · apply integral_line <;> decide +kernel
  · apply integral_line <;> decide +kernel
  · apply integral_line <;> decide +kernel
  · apply integral_model _ sqMatrix <;> decide +kernel

end LanglandsAutomorphic.TraceMaassSelberg.Examples
