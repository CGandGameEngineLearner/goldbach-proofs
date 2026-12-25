import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.Arithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open NumberField Module

private lemma sumBound_217 {α : Type*} {f : α → ℝ} (hf : 0 ≤ f) {s t u : Set α}
    (ht : t.Finite) (hu : u.Finite) (h : s ⊆ t ∪ u) :
    ∑ᶠ a ∈ s, f a ≤ ∑ᶠ a ∈ t, f a + ∑ᶠ a ∈ u, f a := by
  rw [finsum_mem_def, finsum_mem_def, finsum_mem_def,
    ← finsum_add_distrib (ht.subset Set.support_indicator_subset)
      (hu.subset Set.support_indicator_subset)]
  refine finsum_le_finsum (((ht.union hu).subset h).subset Set.support_indicator_subset)
    ((ht.union hu).subset ((Function.support_add _ _).trans
      (Set.union_subset_union Set.support_indicator_subset Set.support_indicator_subset)))
    fun a ↦ ?_
  rw [← Set.indicator_union_add_inter_apply]
  exact le_add_of_le_of_nonneg (Set.indicator_le_indicator_of_subset h hf a)
    (Set.indicator_nonneg (fun a _ ↦ hf a) a)

section Primes

open IsDedekindDomain HeightOneSpectrum FinitePlace Height Real

variable {F : Type} [Field F] [NumberField F]

private lemma heightOneSpectrumDistinct_3 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((Support.finite (𝓞 F) x).union (Support.finite (𝓞 F) x⁻¹)).subset fun v hvImpl ↦ ?_
  rcases hvImpl.lt_or_gt with h | h
  · right
    rwa [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
  · exact Or.inl h

private lemma idealLeNorm {v : HeightOneSpectrum (𝓞 F)} {x : v.adicCompletion F}
    (h : 1 < ‖x‖) : (Ideal.absNorm v.asIdeal : ℝ) ≤ ‖x‖ := by
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply (absNorm_ne_zero v) (by aesop)]
  push_cast
  conv_lhs => rw [← zpow_one (v.asIdeal.absNorm : ℝ)]
  apply zpow_le_zpow_right₀ (mod_cast (one_lt_absNorm v).le)
  have hv := Valued.toNormedField.one_lt_norm_iff.1 h
  have hlog : (0 : ℤ) < WithZero.log (Valued.v x) :=
    WithZero.lt_log_of_exp_lt (by simpa only [WithZero.exp_zero] using hv)
  omega

private lemma heightOneSpectrumLeLogHeight_2 {y : F} (hy : y ≠ 0) :
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1},
      Real.log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ y := by
  have hvalImpl (v : HeightOneSpectrum (𝓞 F)) : Valued.v (embedding v y⁻¹) = v.valuation F y⁻¹ :=
    valuedAdicCompletion_eq_valuation' v _
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
    (heightOneSpectrumDistinct_3 hy).subset fun _ h ↦ ne_of_lt h
  have hT := heightOneSpectrumDistinct_3 (inv_ne_zero hy)
  calc _ ≤ ∑ᶠ v : HeightOneSpectrum (𝓞 F), log⁺ ‖embedding v y⁻¹‖ := by
        rw [finsum_mem_def]
        refine finsum_le_finsum (hS.subset Set.support_indicator_subset)
          (hT.subset fun v hvImpl ↦ mt (fun h ↦ ?_) hvImpl) fun v ↦ ?_
        · change log⁺ ‖embedding v y⁻¹‖ = 0
          rw [Valued.toNormedField.norm_eq_one_iff.mpr ((hvalImpl v).trans h), Real.posLog_one]
        rw [Set.indicator_apply]
        split_ifs with hvImpl
        · have h1 : 1 < ‖embedding v y⁻¹‖ := by
            rw [Valued.toNormedField.one_lt_norm_iff, hvalImpl, map_inv₀,
              one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy))]
            exact hvImpl
          exact (Real.log_le_log (mod_cast (one_lt_absNorm v).trans' zero_lt_one)
            (idealLeNorm h1)).trans (le_max_right _ _)
        · exact Real.posLog_nonneg
    _ = ∑ᶠ w : FinitePlace F, log⁺ (w y⁻¹) :=
      finsum_comp_equiv (f := fun w : FinitePlace F ↦ log⁺ (w y⁻¹)) equivHeightOneSpectrum.symm
    _ ≤ logHeight₁ y⁻¹ := by
        rw [NumberField.logHeight₁_eq]
        exact le_add_of_nonneg_left
          (Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)
    _ = logHeight₁ y := logHeight₁_inv y

private lemma heightOneSpectrumSubsetValuation_2 {X : F} (hAddNeZero_4 : 1 + X ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) |
        v.valuation F (explicitBounds_57 X) ≠ 1 ∨ v.valuation F (explicitBounds_57 X - 1) ≠ 1} ⊆
      {v | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1} ∪
        {v | v.valuation F (2 * (1 + X)) < 1} := by
  intro v hvImpl
  by_contra! h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, ne_eq, not_not] at h
  obtain ⟨⟨hX, hX1⟩, h2⟩ := h
  have hEquivEqBy : v.valuation F 2 ≤ 1 := by
    simpa [one_add_one_eq_two] using (v.valuation F).map_add (1 : F) 1
  have hValuationIdentity_57 : v.valuation F (1 + X) ≤ 1 := by simpa [hX] using (v.valuation F).map_add 1 X
  rw [map_mul] at h2
  have e2 : v.valuation F 2 = 1 := le_antisymm hEquivEqBy (h2.trans (mul_le_of_le_one_right' hValuationIdentity_57))
  have hValuationEqLeAntisymm_2 : v.valuation F (1 + X) = 1 := le_antisymm hValuationIdentity_57 (by simpa [e2] using h2)
  have hψ : explicitBounds_57 X = 2 * 2 * X / (1 + X) ^ 2 := by unfold explicitBounds_57; norm_num
  have hCoeffEqU : explicitBounds_57 X - 1 = -(X - 1) ^ 2 / (1 + X) ^ 2 := by unfold explicitBounds_57; field_simp; ring
  rcases hvImpl with hvImpl | hvImpl <;> apply hvImpl
  · rw [hψ, map_div₀, map_mul, map_mul, map_pow, e2, hX, hValuationEqLeAntisymm_2]
    simp
  · rw [hCoeffEqU, map_div₀, Valuation.map_neg, map_pow, map_pow, hX1, hValuationEqLeAntisymm_2]
    simp

end Primes

theorem abcStatementBound_12 {F : Type} [Field F] [NumberField F] (X : F) (hClosedBallMembership : X ≠ 0) (hX1 : X ≠ 1)
    (hXDistinct_2 : X ≠ -1) : AbcStatement.logarithmicRadical (explicitBounds_57 X) ≤ AbcStatement.logarithmicRadical X + AbcStatement.ht X + 2 := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have hAddNeZero_4 : 1 + X ≠ 0 := fun h ↦ hXDistinct_2 (by linear_combination h)
  have hZModEqLinearCombination : (2 : F) * (1 + X) ≠ 0 := mul_ne_zero two_ne_zero hAddNeZero_4
  have hS : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) |
      v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1}.Finite :=
    (heightOneSpectrumDistinct_3 hClosedBallMembership).union (heightOneSpectrumDistinct_3 (sub_ne_zero.mpr hX1))
  have hT : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) |
      v.valuation F (2 * (1 + X)) < 1}.Finite :=
    (heightOneSpectrumDistinct_3 hZModEqLinearCombination).subset fun _ h ↦ ne_of_lt h
  have hFinrankIdentity : Height.logHeight₁ (2 * (1 + X)) ≤ Height.logHeight₁ X + 2 * finrank ℚ F := by
    have h2 := Height.logHeight₁_add_le (1 : F) 1
    have h1 := Height.logHeight₁_add_le (1 : F) X
    rw [one_add_one_eq_two] at h2
    simp only [Height.logHeight₁_one, totalWeight_eq_finrank] at h2 h1
    have differentiableOnEqExp : finrank ℚ F * Real.log 2 ≤ finrank ℚ F :=
      mul_le_of_le_one_right hd.le (Real.log_two_lt_d9.trans (by norm_num)).le
    linarith [Height.logHeight₁_mul_le (2 : F) (1 + X)]
  unfold AbcStatement.logarithmicRadical AbcStatement.ht
  rw [← add_div, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd, add_assoc]
  exact (sumBound_217 (fun _ ↦ Real.log_natCast_nonneg _) hS hT
    (heightOneSpectrumSubsetValuation_2 hAddNeZero_4)).trans
      (add_le_add le_rfl ((heightOneSpectrumLeLogHeight_2 hZModEqLinearCombination).trans hFinrankIdentity))

end ExplicitBounds.AbsNormFinrankPosTheory
