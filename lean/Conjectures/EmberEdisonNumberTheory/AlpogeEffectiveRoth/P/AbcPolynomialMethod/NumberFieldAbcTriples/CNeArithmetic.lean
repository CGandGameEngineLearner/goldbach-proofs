import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.Arithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.FinrankEqNormFinrank
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.PowLeMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.UNeInfinitePlace
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open _root_.NumberField Module

private theorem logNonneg_8 {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) : 0 ≤ Real.log (Ideal.absNorm I : ℝ) :=
  Real.log_nonneg <| by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 hI)

theorem cNeArithmetic {F : Type} [Field F] [NumberField F] (X : F) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp B) :
    ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧ Arithmetic.modularFormCard.varLocalHeight c ≤ AbcStatement.ht X + Arithmetic.modularFormCard.logDiscr F ∧
      Arithmetic.modularFormCard.varLocalHeight a ≤ AbcStatement.ht X + Arithmetic.modularFormCard.logDiscr F + B ∧ Arithmetic.modularFormCard.varLocalHeight (c - a) ≤ AbcStatement.ht X +
          Arithmetic.modularFormCard.logDiscr F + B + 1 ∧
      finrank ℚ F * (AbcStatement.ht X - B) ≤ normFinrank c ∧
      Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * Arithmetic.modularFormCard.logDiscr F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hOneLeLogDiscr : 0 ≤ Arithmetic.modularFormCard.logDiscr F := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    unfold Arithmetic.modularFormCard.logDiscr
    linarith
  obtain ⟨a', c', hc', hMulDivCancelRightIdentity⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hc'
  obtain ⟨J, hJImpl⟩ :=
    Ideal.dvd_iff_le.2 (Ideal.span_mono (show ({c'} : Set (𝓞 F)) ⊆ {a', c'} by simp))
  have comapInProof_11 : Ideal.span {a', c'} * J ≠ ⊥ := by rw [← hJImpl]; simpa using hc0
  have hD : Ideal.span {a', c'} ≠ ⊥ := fun h ↦ comapInProof_11 (by rw [h, Ideal.bot_mul])
  have hJ0Impl : J ≠ ⊥ := fun h ↦ comapInProof_11 (by rw [h, Ideal.mul_bot])
  have hNLeJ : (0 : ℝ) < Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hJ0Impl)
  obtain ⟨L, hL⟩ : ∃ L, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have hL0Impl : 0 ≤ L := hL ▸ logNonneg_8 hJ0Impl
  have hFinrankEqMulDivCancel : (finrank ℚ F : ℝ) * (L / finrank ℚ F) = L := mul_div_cancel₀ _ hd.ne'
  have hs : 0 ≤ Arithmetic.modularFormCard.logDiscr F + L / finrank ℚ F := add_nonneg hOneLeLogDiscr (div_nonneg hL0Impl hd.le)
  have hnorm : normFinrank c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    rw [normFinrankEqLog_2, hJImpl, map_mul, Nat.cast_mul, Real.log_mul _ hNLeJ.ne', hL]
    exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 hD
  obtain ⟨S, hS⟩ : ∃ S, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ finrank ℚ F * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = finrank ℚ F * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hFinrankIdentity := finrankEqNormFinrank F a' c' hc0
  rw [hMulDivCancelRightIdentity, hnorm, hS] at hFinrankIdentity
  obtain ⟨c, hcJ, hc, algebraMapInProof_149⟩ := uNeInfinitePlace J hJ0Impl
    (fun _ ↦ Real.exp (L / finrank ℚ F)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, hFinrankEqMulDivCancel,
        ← hL, Real.exp_log hNLeJ]
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = X * c := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 <| hJImpl ▸
      Ideal.mul_mem_mul (Ideal.subset_span (by simp) : a' ∈ Ideal.span {a', c'}) hcJ
    refine ⟨a, ?_⟩
    rw [← hMulDivCancelRightIdentity, div_mul_eq_mul_div,
      eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc')]
    exact_mod_cast ha
  have hCoeffEqHBound : Arithmetic.modularFormCard.varLocalHeight c ≤ Arithmetic.modularFormCard.logDiscr F + L / finrank ℚ F :=
    arithmeticLeS c hs fun w ↦ by
      rw [Real.exp_add]; exact algebraMapInProof_149 w
  have hLogEqBy_76 : Arithmetic.modularFormCard.varLocalHeight a ≤ B + (Arithmetic.modularFormCard.logDiscr F + L / finrank ℚ F) :=
    arithmeticLeS a (add_nonneg hB hs) fun w ↦ by
      rw [ha, map_mul, Real.exp_add, Real.exp_add]
      exact mul_le_mul (hX w) (algebraMapInProof_149 w) (by positivity) (by positivity)
  have hac : (a : F) / c = X := by rw [ha, mul_div_cancel_right₀ _ (by exact_mod_cast hc)]
  have hAbsNormEqZeroIff := finrankEqNormFinrank F a c hc
  rw [hac, hS] at hAbsNormEqZeroIff
  have hLogNonnegIdentity_3 := logNonneg_8 (I := Ideal.span {a, c}) fun h ↦
    hc (Ideal.span_eq_bot.1 h c (by simp))
  have hNBound_5 := (normFinrankNonneg c hc).2
  have hdc := mul_le_mul_of_nonneg_left hCoeffEqHBound hd.le
  rw [mul_add, hFinrankEqMulDivCancel] at hdc
  have hsub := addLeMax_5 c (-a)
  rw [houseCanonicalEmbeddingEq, ← sub_eq_add_neg] at hsub
  generalize L / finrank ℚ F = ℓ at *
  have hDifferentiableOnStrictBound : ℓ ≤ AbcStatement.ht X := le_of_mul_le_mul_left (by linarith) hd
  have hmax : max (Arithmetic.modularFormCard.varLocalHeight c) (Arithmetic.modularFormCard.varLocalHeight a) ≤ AbcStatement.ht X + Arithmetic.modularFormCard.logDiscr F + B := max_le
      (by linarith) (by linarith)
  exact ⟨a, c, hc, ha, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ExplicitBounds.AbsNormFinrankPosTheory
