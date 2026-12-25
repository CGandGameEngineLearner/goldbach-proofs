module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Bound

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

open BlankFlatTheory in
theorem cardLeSubmodule (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} (hu : TendstoIdealMembershipCondition 𝒰 u) {c₀ : C}
    (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).MvPolynomialLenData) {h s : ℝ} (hh : 0 < h) (hs : h < s) {comapInProof_2 submoduleInProof_2 : CardMonoCondition C Unit}
    (ValuationMatrixCondition : TagMatrixCondition_3 F 𝒰 h u (fun _ σ => mvPolynomialMatrix.subInProof_9 (𝒜 σ)) comapInProof_2) (HsImpl : TagMatrixCondition_3 F 𝒰 s u (fun _ σ => mvPolynomialMatrix.subInProof_9 (𝒜 σ)) submoduleInProof_2)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ submoduleInProof_2.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((comapInProof_2.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          comapInProof_2.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 := hh.trans hs
  have hD : (0 : ℝ) ≤ comapInProof_2.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      comapInProof_2.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := comapInProof_2.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun hNeInProof => hi (Matrix.one_apply_ne hNeInProof)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hD _))
  refine xLePow_14 (div_pos hh hs0) fun p hp => ?_
  have hp0 := hD.trans_lt hp
  have hB := ValuationMatrixCondition (fun _ : ρ => ⟨(), 0⟩) a v
  have hY := ValuationMatrixCondition (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have hBs := HsImpl (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have hw : ∀ x : ℝ, s * (h / s * x) = h * x := fun x => by field_simp
  simp only [hw] at hBs
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).idealMembership) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => hu (a i).c
  have hG : Tendsto (fun σ => s + Real.pi * ∑ i, (u (a i).c σ).idealMembership) 𝒰 (𝓝 s) := by
    simpa using (hR.const_mul Real.pi).const_add s
  refine powBoundInProof_335 (discriminantDerivTendsto := comapInProof_2.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0 (by exact_mod_cast Fintype.card_pos) hp0
    fun n => ?_
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    (tendsto_const_nhds.div hG hs0.ne').rexp) (tendstoGtLog_3 hh hs0 _ p n hR hG hBs hB) ?_
  filter_upwards [hA, h₀, (hY.sub hB).eventually_lt_const hp] with σ hσ hplImpl hlt
  refine expLeBound F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => mvPolynomialMatrix.valueNonneg_30 _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).idealMembership) (fun i _ => mvPolynomialMatrix.valueNonneg_30 _) (mem_univ i)) le_rfl hp0
    (by simp) (by simp) ?_ (sub_lt_iff_lt_add'.1 hlt).le n
  rintro (i | r)
  exacts [mvPolynomialMatrix.ZXCondition.reflImpl _, hplImpl.2.up (mul_zero h).ge]

end ArithmeticProofFramework.FlatRealization
