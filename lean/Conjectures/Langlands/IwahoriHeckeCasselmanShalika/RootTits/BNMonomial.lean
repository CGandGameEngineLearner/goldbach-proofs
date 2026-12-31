
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.TitsBN
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.ZMod.Basic


/-!
# Upper triangular and monomial subgroups in degree two

For a group represented in degree two, the preimages of the upper triangular
and monomial matrices are subgroups. The monomial quotient detects whether
the two coordinate lines are interchanged. This construction uses no choice
of a square root or of a nontrivial scalar in the base field.
-/

namespace LFInfra.RootTits.RankOne

open Matrix
open scoped MatrixGroups

/-- The two-element Weyl group written multiplicatively. -/
abbrev W := Multiplicative (ZMod 2)

/-- The nonidentity element interchanges the coordinate lines. -/
def swap : W := Multiplicative.ofAdd 1

theorem swap_ne_one : swap ≠ 1 := by decide

theorem swap_square : swap * swap = 1 := by decide

theorem cases_W : ∀ w : W, w = 1 ∨ w = swap := by decide

theorem swap_generates : Subgroup.closure ({swap} : Set W) = ⊤ := by
  apply top_unique
  intro w _
  rcases cases_W w with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (Set.mem_singleton _)

variable {G K : Type*} [Group G] [Field K] (ρ : G →* Matrix (Fin 2) (Fin 2) K)

theorem map_inv_matrix (g : G) : ρ g⁻¹ = (ρ g)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

/-- Preimage of the upper triangular matrices. -/
def upper : Subgroup G where
  carrier := {g | ρ g 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change ρ g 1 0 = 0 at hg
    change ρ h 1 0 = 0 at hh
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
  inv_mem' := by
    intro g hg
    change ρ g 1 0 = 0 at hg
    simp [map_inv_matrix, Matrix.inv_def, Matrix.adjugate_fin_two, hg]

theorem mem_upper {g : G} : g ∈ upper ρ ↔ ρ g 1 0 = 0 := Iff.rfl

def Diag (g : G) : Prop := ρ g 1 0 = 0 ∧ ρ g 0 1 = 0

def Anti (g : G) : Prop := ρ g 0 0 = 0 ∧ ρ g 1 1 = 0

theorem diag_diag {g h : G} (hg : Diag ρ g) (hh : Diag ρ h) : Diag ρ (g * h) := by
  simp [Diag, Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, hh.1, hh.2]

theorem diag_anti {g h : G} (hg : Diag ρ g) (hh : Anti ρ h) : Anti ρ (g * h) := by
  simp [Anti, Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, hh.1, hh.2]

theorem anti_diag {g h : G} (hg : Anti ρ g) (hh : Diag ρ h) : Anti ρ (g * h) := by
  simp [Anti, Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, hh.1, hh.2]

theorem anti_anti {g h : G} (hg : Anti ρ g) (hh : Anti ρ h) : Diag ρ (g * h) := by
  simp [Diag, Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, hh.1, hh.2]

theorem anti_ne_zero {g : G} (hg : Anti ρ g) : ρ g 1 0 ≠ 0 := by
  intro he
  have h : (ρ g * ρ g⁻¹) 1 1 = 1 := by rw [← map_mul, mul_inv_cancel, map_one]; rfl
  simp [Matrix.mul_apply, Fin.sum_univ_two, he, hg.2] at h

/-- Preimage of all invertible monomial matrices. -/
def monomial : Subgroup G where
  carrier := {g | Diag ρ g ∨ Anti ρ g}
  one_mem' := Or.inl (by simp [Diag])
  mul_mem' := by
    rintro g h (hg | hg) (hh | hh)
    · exact Or.inl (diag_diag ρ hg hh)
    · exact Or.inr (diag_anti ρ hg hh)
    · exact Or.inr (anti_diag ρ hg hh)
    · exact Or.inl (anti_anti ρ hg hh)
  inv_mem' := by
    rintro g (hg | hg)
    · left
      simp [Diag, map_inv_matrix, Matrix.inv_def, Matrix.adjugate_fin_two, hg.1, hg.2]
    · right
      simp [Anti, map_inv_matrix, Matrix.inv_def, Matrix.adjugate_fin_two, hg.1, hg.2]

theorem mem_monomial {g : G} : g ∈ monomial ρ ↔ Diag ρ g ∨ Anti ρ g := Iff.rfl

noncomputable def axisAction (n : monomial ρ) : W := by
  classical
  exact if (n : G) ∈ upper ρ then 1 else swap

theorem diag_action {n : monomial ρ} (hn : Diag ρ n) : axisAction ρ n = 1 := by
  simp [axisAction, mem_upper, hn.1]

theorem anti_action {n : monomial ρ} (hn : Anti ρ n) : axisAction ρ n = swap := by
  simp [axisAction, mem_upper, anti_ne_zero ρ hn]

/-- Forget the diagonal factors. -/
noncomputable def projection : monomial ρ →* W where
  toFun := axisAction ρ
  map_one' := diag_action ρ (by simp [Diag])
  map_mul' := by
    intro m n
    rcases (mem_monomial ρ).mp m.property with hm | hm <;>
      rcases (mem_monomial ρ).mp n.property with hn | hn
    · rw [diag_action ρ hm, diag_action ρ hn, one_mul]
      exact diag_action ρ (diag_diag ρ hm hn)
    · rw [diag_action ρ hm, anti_action ρ hn, one_mul]
      exact anti_action ρ (diag_anti ρ hm hn)
    · rw [anti_action ρ hm, diag_action ρ hn, mul_one]
      exact anti_action ρ (anti_diag ρ hm hn)
    · rw [anti_action ρ hm, anti_action ρ hn, swap_square]
      exact diag_action ρ (anti_anti ρ hm hn)

theorem projection_ker (n : monomial ρ) : projection ρ n = 1 ↔ (n : G) ∈ upper ρ := by
  change axisAction ρ n = 1 ↔ _
  simp [axisAction, swap_ne_one]

theorem projection_swap (n : monomial ρ) : projection ρ n = swap ↔ Anti ρ n := by
  change axisAction ρ n = swap ↔ _
  refine ⟨fun h => ?_, fun hn => anti_action ρ hn⟩
  rcases (mem_monomial ρ).mp n.property with hd | ha
  · exact (swap_ne_one (h.symm.trans (diag_action ρ hd))).elim
  · exact ha

end LFInfra.RootTits.RankOne
