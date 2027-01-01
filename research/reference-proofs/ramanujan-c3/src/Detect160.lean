import Finite160
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

theorem detect (r : ℕ) (W : Type) [Fintype W] :
    ∃ t : Finset (Dual ℂ (SpaceVec r)), ∀ v : W → SpaceVec r, ∀ ε : ℝ, 0 < ε →
      (∀ f ∈ t, ‖∏ i, f (v i)‖ < ε ^ Fintype.card W) → ∃ i, ‖v i‖ < ε := by
  obtain ⟨t,ht⟩ := finite_probes r W
  refine ⟨t,?_⟩
  intro v ε he h
  by_contra! hn
  have hp (i) := he.trans_le (hn i)
  let y := fun i => ((‖v i‖ : ℂ)⁻¹) • v i
  have hy (i) : ‖y i‖ = 1 := by
    unfold y
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hp i).le,
      inv_mul_cancel₀ (hp i).ne']
  obtain ⟨f,hf,ha⟩ := ht y hy
  apply not_le.mpr (h f hf)
  rw [norm_prod,← Finset.card_univ,← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => he.le)
  intro i _
  have hb := ha i
  simp only [y,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hp i).le] at hb
  exact (hn i).trans ((one_lt_inv_mul₀ (hp i)).mp hb).le

#print axioms detect
