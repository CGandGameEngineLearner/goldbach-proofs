import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep

namespace ExplicitBounds

open MvPolynomial

theorem expBound_17 {x : ℤ} {A : ℝ} (h : Arithmetic.intLogHeight x ≤ A) : |(x : ℝ)| ≤ Real.exp A :=
  (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

private theorem sumLeN {ι : Type} [Fintype ι] {F : MvPolynomial ι ℤ} {k : ℕ}
    (hF : F.totalDegree ≤ k) {d : ι →₀ ℕ} (hd : d ∈ F.support) : ∑ i, d i ≤ k := by
  rw [← Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl]
  exact (le_totalDegree hd).trans hF

theorem supportLeCard_2 {ι : Type} [Fintype ι] {F : MvPolynomial ι ℤ} {k : ℕ}
    (hF : F.totalDegree ≤ k) : F.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        refine Finset.card_le_card_of_injOn (⇑) (fun d hd => ?_) DFunLike.coe_injective.injOn
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
        exact fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
          (Finset.mem_univ i)).trans (sumLeN hF hd)
    _ = (k + 1) ^ Fintype.card ι := by simp

private theorem expAbsProd {ι : Type} [Fintype ι] {z : ι → ℤ} {d : ι →₀ ℕ} {k : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ Real.exp B) (hd : ∑ i, d i ≤ k) :
    |∏ i, (z i : ℝ) ^ d i| ≤ Real.exp (k * B) := by
  calc |∏ i, (z i : ℝ) ^ d i| ≤ ∏ i, Real.exp B ^ d i := by
        rw [Finset.abs_prod]
        gcongr with i
        rw [abs_pow]
        gcongr
        exact hz i
    _ = Real.exp ((∑ i, d i : ℕ) * B) := by rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul]
    _ ≤ Real.exp (k * B) := by gcongr

theorem arithmeticLeTotalDegree {ι : Type} [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) {k : ℕ} {A B : ℝ}
    (hF : F.totalDegree ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : ∀ a, Arithmetic.intLogHeight (F.coeff a) ≤ A)
    (hz : ∀ l, Arithmetic.intLogHeight (z l) ≤ B) : Arithmetic.intLogHeight (eval z F) ≤ A + k * B + k * Fintype.card ι := by
  set N := Fintype.card ι
  have hE : |(eval z F : ℝ)| ≤ F.support.card * Real.exp (A + k * B) := by
    rw [eval_eq', ← nsmul_eq_mul, ← Finset.sum_const]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    rw [abs_mul, Real.exp_add]
    exact mul_le_mul (expBound_17 (hc d))
      (expAbsProd hB (fun l => expBound_17 (hz l)) (sumLeN hF hd))
      (abs_nonneg _) (Real.exp_pos _).le
  have hcard : (F.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ N := by
    exact_mod_cast supportLeCard_2 hF
  have hexpImpl : 1 ≤ Real.exp (A + k * B) := Real.one_le_exp (by positivity)
  have hM : max 1 |(eval z F : ℝ)| ≤ ((k : ℝ) + 1) ^ N * Real.exp (A + k * B) := by
    refine max_le ?_ (hE.trans (by gcongr))
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) hexpImpl
  have differentiableOnEqExp : Real.log ((k : ℝ) + 1) ≤ k := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  calc Arithmetic.intLogHeight (eval z F) ≤ Real.log (((k : ℝ) + 1) ^ N * Real.exp (A + k * B)) :=
        Real.log_le_log (by positivity) hM
    _ = N * Real.log ((k : ℝ) + 1) + (A + k * B) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    _ ≤ A + k * B + k * N := by linarith [mul_le_mul_of_nonneg_left differentiableOnEqExp N.cast_nonneg]

end ExplicitBounds
