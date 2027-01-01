import IwConsequence159
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

variable {W : Type} [Fintype W]
abbrev SpaceVec (r : ℕ) := Fin r → ℂ

theorem amplify (v : W → SpaceVec r) (hv : ∀ i, v i ≠ 0) :
    ∃ f : Dual ℂ (SpaceVec r), ∀ i, 1 < ‖f (v i)‖ := by
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) v hv
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => ‖f (v i)‖⁻¹)).bddAbove
  refine ⟨((|b|+1 : ℝ) : ℂ) • f,?_⟩
  intro i
  have ha : ‖f (v i)‖⁻¹ ≤ b := hb ⟨i,rfl⟩
  have he : ‖f (v i)‖⁻¹ < |b|+1 := by linarith [le_abs_self b]
  rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact (inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr (hf i))).mp he

#print axioms amplify
