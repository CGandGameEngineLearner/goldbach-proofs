import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.Export

open MvPolynomial

namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic

private lemma mulBoundInProof_123 {x : ℤ} (hx : |x| ≤ 3) : Arithmetic.intLogHeight x ≤ 2 := by
  have h1 : (0 : ℝ) < max 1 |(x : ℝ)| := lt_max_of_lt_left one_pos
  have h2 : max 1 |(x : ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have h : ((|x| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using h
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold Arithmetic.intLogHeight
  linarith

private lemma mulLeMulOfNonnegLeftMulBound {ι : Type} {k Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : 2 * (Q : ℝ) ≤ J)
    (hd : F.totalDegree ≤ k) (hc : ∀ a, |F.coeff a| ≤ 3) : CharZeroCondition k Q J F := by
  refine ⟨hd, fun a => ?_⟩
  have h := mul_le_mul_of_nonneg_left (mulBoundInProof_123 (hc a)) (Nat.cast_nonneg (α := ℝ) Q)
  linarith

private lemma mvPolynomialLeOne_14 {ι : Type} (i : ι) (a : ι →₀ ℕ)
    : |(X i : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

private lemma coeffBound_21 (r : ℕ) (v : Fin 3)
    (a : EncodingVar r →₀ ℕ) : |(abcForm r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (mvPolynomialLeOne_14 _ a).trans (by norm_num)
  · exact (mvPolynomialLeOne_14 _ a).trans (by norm_num)
  · show |(X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (EncodingVar r) ℤ).coeff a| ≤ 2
    rw [show (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (EncodingVar r) ℤ).coeff a =
      (X (Sum.inl 0) : MvPolynomial (EncodingVar r) ℤ).coeff a +
          (X (Sum.inl 1) : MvPolynomial (EncodingVar r) ℤ).coeff a by
        simp]
    exact (abs_add_le _ _).trans (by linarith [mvPolynomialLeOne_14 (Sum.inl 0 : EncodingVar r) a,
                                       mvPolynomialLeOne_14 (Sum.inl 1 : EncodingVar r) a])

private lemma totalDegreeLeOne_3 (r : ℕ) (v : Fin 3) : (abcForm r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [abcForm, totalDegree_X]
  · simp [abcForm, totalDegree_X]
  · simp only [abcForm, Fin.reduceFinMk, Matrix.cons_val]
    exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

private lemma inrEqMonomial (r : ℕ) (v : Fin 3) : ∃ s, (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (EncodingVar r) ℤ) =
        monomial s 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (EncodingVar r) ℤ) =
      monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1 + s, by rw [hs, X, monomial_mul_monomial, one_mul]⟩

private lemma inrLePow_2 (r : ℕ) (v : Fin 3) : (X (.inr (.inl v)) *
    ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial (EncodingVar r) ℤ).totalDegree ≤
        r ^ 2 + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h : (∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) : MvPolynomial
      (EncodingVar r) ℤ).totalDegree ≤
      r * r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e : Fin r => (e : ℕ) + 1) r
      (fun e _ => e.isLt)
  nlinarith

theorem hQLeOfAddLeRight : ArithmeticCondition_62 := by
  intro r k Q J hk hQ
  have hQ' : 2 * (Q : ℝ) ≤ J := hQ
  have hk1Impl : 1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => mulLeMulOfNonnegLeftMulBound hQ' ?_ fun a => ?_, fun j f => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ((totalDegreeLeOne_3 r v).trans hk1Impl) ?_)
    exact (inrLePow_2 r v).trans hk
  · obtain ⟨s, hs⟩ := inrEqMonomial r v
    classical
    rw [factorizationRelation, coeff_sub, hs, coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have := coeffBound_21 r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact mulLeMulOfNonnegLeftMulBound hQ' (by simpa [stageFactor, totalDegree_X] using hk1Impl)
        fun a => (mvPolynomialLeOne_14 _ a).trans (by norm_num)
    · exact mulLeMulOfNonnegLeftMulBound hQ' (by simp [stageFactor]) fun a => by
        classical
        simp only [stageFactor, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact mulLeMulOfNonnegLeftMulBound hQ' (by simp [stageFactor]) fun a => by
        classical
        simp only [stageFactor, ← C_1, coeff_C]
        split_ifs <;> simp
    · exact mulLeMulOfNonnegLeftMulBound hQ' ((totalDegreeLeOne_3 r _).trans hk1Impl)
        fun a => (coeffBound_21 r _ a).trans (by norm_num)

end ExplicitBounds.EffectiveInequalities.RationalAbc
