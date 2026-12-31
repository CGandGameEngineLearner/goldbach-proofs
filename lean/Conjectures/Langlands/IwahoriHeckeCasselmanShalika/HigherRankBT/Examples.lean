
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Elimination
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Convolution
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Reflections
import Mathlib.Tactic.FinCases


namespace LanglandsGroups.HigherRankBT.Regression
open Weyl Matrix Building
open scoped Matrix
noncomputable section

def a₂ : Extended 2 := refl 1 0
def b₂ : Extended 2 := refl 0 1
def a₃ : Extended 3 := refl 2 0
def b₃ : Extended 3 := refl 0 1
def c₃ : Extended 3 := refl 1 2

theorem lengths_two : length a₂ = 1 ∧ length b₂ = 1 ∧ length (a₂*b₂) = 2 := by
  decide +kernel

theorem lengths_three : length a₃ = 1 ∧ length b₃ = 1 ∧ length c₃ = 1 ∧
    length (a₃*b₃*c₃) = 3 := by decide +kernel

theorem normal_two : a₂ * b₂ = elem ![1,-1] 1 := by
  apply SemidirectProduct.ext
  · apply congrArg Multiplicative.ofAdd
    funext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i <;> rfl

theorem normal_three : a₃ * b₃ * c₃ = elem ![1,0,-1] (Equiv.swap 0 1) := by
  apply SemidirectProduct.ext
  · apply congrArg Multiplicative.ofAdd
    funext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i <;> rfl

variable {R : Type*} [CommRing R] {π : R}
  (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] (hp : Irreducible π)

/-- Nonintegral examples with nontrivial row and column operations. -/
def matrix₂ : GL (Fin 2) F :=
  root (i := 0) (j := 1) (by decide) 1 * mono F hp (a₂*b₂) *
    root (i := 0) (j := 1) (by decide) 1

def matrix₃ : GL (Fin 3) F :=
  root (i := 0) (j := 1) (by decide) 1 * mono F hp (a₃*b₃*c₃) *
    root (i := 0) (j := 2) (by decide) 1

theorem entries_two :
    (matrix₂ F hp).val = !![(algebraMap R F π)⁻¹,(algebraMap R F π) + (algebraMap R F π)⁻¹;0,(algebraMap R F π)] := by
  rw [matrix₂, normal_two]
  ext i j
  rw [col_op,row_op,row_op,mono_apply,mono_apply,mono_apply,mono_apply]
  fin_cases i <;> fin_cases j <;> simp [back,weight,elem, show Equiv.symm (1 : Equiv.Perm (Fin 2)) = Equiv.refl _ by rfl]

theorem entries_three :
    (matrix₃ F hp).val = !![1,(algebraMap R F π)⁻¹,1;1,0,1;0,0,(algebraMap R F π)] := by
  rw [matrix₃, normal_three]
  ext i j
  rw [col_op,row_op,row_op,mono_apply,mono_apply,mono_apply,mono_apply]
  fin_cases i <;> fin_cases j <;> simp [back,weight,elem,Equiv.swap_apply_def]

theorem panel_two (J : Set (Fin 2)) :
    (mono F hp a₂ ∈ faceFix hp F J ↔ 0 ∉ J) ∧
    (mono F hp b₂ ∈ (parahoric F hp J).map (embed F) ↔ 1 ∉ J) ∧
    mono F hp a₂ ∉ (parahoric F hp J).map (embed F) := by
  have ha : Simple (1 : Fin 2) 0 := by unfold Simple; decide
  have hb : Simple (0 : Fin 2) 1 := by unfold Simple; decide
  rw [a₂,b₂,simple_face hp ha,simple_parahoric hp hb,simple_parahoric hp ha]
  rw [show omitted (0 : Fin 2) = 1 by rfl,show omitted (1 : Fin 2) = 0 by rfl]
  simp

theorem panel_three (J : Set (Fin 3)) :
    (mono F hp a₃ ∈ faceFix hp F J ↔ 0 ∉ J) ∧
    (mono F hp b₃ ∈ (parahoric F hp J).map (embed F) ↔ 2 ∉ J) ∧
    (mono F hp c₃ ∈ (parahoric F hp J).map (embed F) ↔ 1 ∉ J) ∧
    mono F hp a₃ ∉ (parahoric F hp J).map (embed F) := by
  have ha : Simple (2 : Fin 3) 0 := by unfold Simple; decide
  have hb : Simple (0 : Fin 3) 1 := by unfold Simple; decide
  have hc : Simple (1 : Fin 3) 2 := by unfold Simple; decide
  rw [a₃,b₃,c₃,simple_face hp ha,simple_parahoric hp hb,simple_parahoric hp hc,
    simple_parahoric hp ha]
  rw [show omitted (0 : Fin 3) = 2 by rfl,show omitted (1 : Fin 3) = 1 by rfl,
    show omitted (2 : Fin 3) = 0 by rfl]
  simp

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem label_two (w : Extended 2) :
    Hecke.Cell (iw π F 2 hp) (mono F hp) w (matrix₂ F hp) ↔ w = a₂*b₂ := by
  have h : Hecke.Cell (iw π F 2 hp) (mono F hp) (a₂*b₂) (matrix₂ F hp) :=
    ⟨_,root_mem hp (by decide : (0 : Fin 2) ≠ 1) (Level.one π),
     _,root_mem hp (by decide : (0 : Fin 2) ≠ 1) (Level.one π),rfl⟩
  exact ⟨fun hw => cell_unique hp hw h,fun e => e.symm ▸ h⟩

theorem label_three (w : Extended 3) :
    Hecke.Cell (iw π F 3 hp) (mono F hp) w (matrix₃ F hp) ↔ w = a₃*b₃*c₃ := by
  have h : Hecke.Cell (iw π F 3 hp) (mono F hp) (a₃*b₃*c₃) (matrix₃ F hp) :=
    ⟨_,root_mem hp (by decide : (0 : Fin 3) ≠ 1) (Level.one π),
     _,root_mem hp (by decide : (0 : Fin 3) ≠ 2) (Level.one π),rfl⟩
  exact ⟨fun hw => cell_unique hp hw h,fun e => e.symm ▸ h⟩

end
end LanglandsGroups.HigherRankBT.Regression
