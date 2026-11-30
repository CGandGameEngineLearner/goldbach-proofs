import New.Spanning.Unfolding.AmplitudeSums

/-! # Length tails of the full Poincaré series on a fitted stage

The window supplies the archimedean admissibility inequalities for its prescribed skew element.
The full Bessel functions have a uniform length moment over the rational terms in each residue.
-/

noncomputable section

open NumberField MeasureTheory Finset ENNReal

namespace New.Filling

open Real in
/-- Lower bound on log x on the divisor family. D₀ bounds the bottom degree and root
discriminant times the fixed conductor power, and A bounds the skew representatives. -/
def sharpSeriesThreshold (C K D₀ A ν : ℝ) : ℝ :=
  max (max (max (10 ^ 8) ((2400 * C) ^ 4)) (2400 * Real.log (2 * K)))
    (max (max (log D₀) (log (2 * π * A))) (2 * ν + 100))

open Real in
/-- The explicit logarithmic threshold pays the window test
`100 * (6 * log W + 1) ≤ log x` and the lower bound on the rounded scale. -/
theorem sharpSeries_window {C K D₀ A ν u : ℝ} (hC : 0 ≤ C) (hK : 2 ≤ K)
    (hu : sharpSeriesThreshold C K D₀ A ν ≤ u) :
    let W := K * exp (C * √(u * log u)) * u
    2 * u ≤ W ∧ 100 * (6 * log W + 1) ≤ u ∧ (ν + 52) * u ≤ W ^ 6 ∧
      D₀ ≤ exp u ∧ 2 * π * A ≤ exp u := by
  simp only [sharpSeriesThreshold, max_le_iff] at hu
  obtain ⟨⟨⟨hmin, hfour⟩, hlogK⟩, ⟨⟨hD, hA⟩, hν⟩⟩ := hu
  have hu0 : 0 < u := by linarith
  have hK0 : 0 < K := by linarith
  have ht := sq_sqrt hu0.le
  have hs := sq_sqrt (sqrt_nonneg u)
  have hlogs := log_le_sub_one_of_pos (sqrt_pos.2 (sqrt_pos.2 hu0))
  rw [log_sqrt (sqrt_nonneg u), log_sqrt hu0.le] at hlogs
  have hlog : log u ≤ √u := by nlinarith [sq_nonneg (√(√u) - 2)]
  have hlog_small : 2400 * log u ≤ u := by
    have ht' : (2400 : ℝ) ≤ √u := (le_sqrt (by norm_num) hu0.le).2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right ht' (sqrt_nonneg u)]
  have hroot : 2400 * C ≤ √(√u) := by
    apply (le_sqrt (by positivity) (sqrt_nonneg u)).2
    apply (le_sqrt (sq_nonneg _) hu0.le).2
    simpa [← pow_mul] using hfour
  have harg : 2400 * C * √(u * log u) ≤ u := by
    calc 2400 * C * √(u * log u) ≤ √(√u) * (√u * √(√u)) := by
           rw [sqrt_mul hu0.le]
           gcongr
         _ = u := by nlinarith only [hs, ht, congrArg (fun a : ℝ ↦ √u * a) hs]
  let W := K * exp (C * √(u * log u)) * u
  have hW : 2 * u ≤ W := by
    dsimp [W]
    calc 2 * u = 2 * 1 * u := by ring
         _ ≤ _ := by gcongr; exact one_le_exp (by positivity)
  have hW1 : 1 ≤ W := by linarith
  refine ⟨hW, ?_, ?_, le_exp_of_log_le hD, le_exp_of_log_le hA⟩
  · rw [log_mul (by positivity) hu0.ne', log_mul hK0.ne' (exp_pos _).ne', log_exp]
    have hmono : log K ≤ Real.log (2 * K) := log_le_log hK0 (by linarith)
    linarith
  · change (ν + 52) * u ≤ W ^ 6
    calc (ν + 52) * u ≤ u * u := by gcongr; linarith
         _ ≤ W ^ 2 := by rw [sq]; gcongr <;> linarith
         _ ≤ W ^ 6 := pow_le_pow_right₀ hW1 (by decide)

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

open Real in
/-- The signed different representative in the conductor window supplies the three
archimedean fields of admissibility. Only the stage conductor bound, the two-sided
cyclotomic estimate and the lower rounding inequality are required from the family. -/
theorem sharpSeries_realBounds {C K D₀ A ν u : ℝ} (hC : 0 ≤ C) (hK : 2 ≤ K)
    (hA : 0 < A) (hν : 0 ≤ ν) (hu : sharpSeriesThreshold C K D₀ A ν ≤ u)
    (n : ℕ) (hn : 1 ≤ n) (hnU : (n : ℝ) ≤ D₀ * exp (ν * u))
    (hround : (K * exp (C * √(u * log u)) * u) ^ 6 ≤ log S.b)
    (hskew : ∀ v : InfinitePlace E,
      n / A ≤ ‖Φ v S.deltaE‖ ∧ ‖Φ v S.deltaE‖ ≤ A * n) :
    (∀ v : InfinitePlace E, ‖Φ v S.deltaE‖ ≤ S.b) ∧
    (∀ v, 1 ≤ |S.realM v|) ∧ (∀ v, |S.realM v| ≤ S.b ^ 23) := by
  obtain ⟨_, _, hlower, hD, hπA⟩ := sharpSeries_window hC hK hu
  have hu0 : 0 ≤ u := by
    simp only [sharpSeriesThreshold, max_le_iff] at hu
    linarith only [hu.1.1.1]
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have hb : 0 < S.b := zero_lt_one.trans_le S.one_le_b
  have hAexp : A ≤ exp u := (le_mul_of_one_le_left hA.le hπ).trans hπA
  have hbig : exp ((ν + 52) * u) ≤ S.b := (le_log_iff_exp_le hb).1 (hlower.trans hround)
  have hexpb : exp u ≤ S.b := (exp_le_exp.2 (by nlinarith only [hu0, mul_nonneg hν hu0] : u ≤ (ν + 52) * u)).trans hbig
  have hδ (v : InfinitePlace E) : ‖Φ v S.deltaE‖ ≤ S.b := calc
    _ ≤ A * n := (hskew v).2
    _ ≤ exp u * (exp u * exp (ν * u)) :=
      mul_le_mul hAexp (hnU.trans (mul_le_mul_of_nonneg_right hD (exp_pos _).le))
        (Nat.cast_nonneg _) (exp_pos _).le
    _ = exp ((ν + 2) * u) := by rw [← exp_add, ← exp_add]; congr 1; ring
    _ ≤ S.b := (exp_le_exp.2 (by nlinarith only [hu0] : (ν + 2) * u ≤ (ν + 52) * u)).trans hbig
  have hbM : S.b ≤ (S.M : ℝ) := (le_self_pow₀ S.one_le_b (by decide : 19 ≠ 0)).trans S.le_M
  have hM : (S.M : ℝ) ≤ S.b ^ 22 := calc
    _ = (S.levelPrime 0 : ℝ) * S.levelPrime 1 := Nat.cast_mul ..
    _ ≤ S.b ^ 11 * S.b ^ 11 :=
      mul_le_mul (S.levelPrime_le 0) (S.levelPrime_le 1) (Nat.cast_nonneg _) (pow_nonneg hb.le _)
    _ = S.b ^ 22 := by ring
  refine ⟨hδ, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [S.abs_realM_eq, le_div_iff₀ (by positivity), one_mul]
    calc 2 * π ≤ S.M * ((n : ℝ) / A) := by
           rw [← mul_div_assoc, le_div_iff₀ hA]
           exact (hπA.trans (hexpb.trans hbM)).trans
             (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hn))
         _ ≤ _ := mul_le_mul_of_nonneg_left (hskew v).1 (Nat.cast_nonneg _)
  · rw [S.abs_realM_eq]
    calc _ ≤ S.M * ‖Φ v S.deltaE‖ := div_le_self (by positivity) hπ
         _ ≤ S.b ^ 22 * S.b := mul_le_mul hM (hδ v) (norm_nonneg _) (by positivity)
         _ = _ := (pow_succ S.b 22).symm

variable [LocallyUnramifiedCM E] [S.IsAdmissible]

/-- Uniform length moment over all right classes in a fixed residue. The local constants are
the bounds of the supplied full-function decay majorants. -/
theorem tsum_lengthMoment_le (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL)
    {w : InfinitePlace E → 𝔰.G₁ → ℝ≥0∞} {A : InfinitePlace E → ℝ≥0∞}
    (hw : ∀ v, IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (A v))
    (y : InfinitePlace E → 𝔰.G₁) :
    (∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)),
        let z := (S.ratToInf γ)⁻¹ * y
        S.classCutoff d z * (ENNReal.ofReal (S.scaledBesselLengthProd z) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
          ∏ v, ‖(S.besselSystem v).besselFn .full (z v)‖ₑ)) ≤
      (∏ v, A v) * ENNReal.ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) := by
  refine (tsum_le_tsum fun d ↦ tsum_le_tsum fun γ ↦
    mul_le_mul_right (pow_mul_prod_enorm_le_bound (side := .full) hw _) _).trans ?_
  exact tsum_classCutoff_mul_const_mul_inv_pow_le T c s _ y

open scoped Classical in
/-- Passing from coordinate moment bounds to a radial tail bound for a finite linear combination. -/
theorem principalSeries_tail_sum_le {ι Γ : Type*} [Fintype ι] (L : Γ → ℝ) (f : ι → Γ → ℂ)
    (c : ι → ℂ) (C : ι → NNReal) (p : ℕ) (B : ℝ)
    (hb : ∀ a, ∑' γ, ENNReal.ofReal (L γ) ^ p * ‖f a γ‖ₑ ≤ (C a : ℝ≥0∞)) :
    ENNReal.ofReal B ^ p * (∑' γ, if B ≤ L γ then ‖∑ a, c a * f a γ‖ₑ else 0) ≤
      ∑ a, ‖c a‖ₑ * C a := by
  rw [← ENNReal.tsum_mul_left]
  calc _ ≤ ∑' γ, ∑ a, ‖c a‖ₑ * (ENNReal.ofReal (L γ) ^ p * ‖f a γ‖ₑ) := by
        refine tsum_le_tsum fun γ ↦ ?_
        split_ifs with h
        · calc _ ≤ ENNReal.ofReal (L γ) ^ p * ∑ a, ‖c a * f a γ‖ₑ :=
                 mul_le_mul' (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) _) (eNorm_sum_le _ _)
               _ = _ := by simp only [mul_sum, eNorm_mul, mul_left_comm]
        · simp
    _ = ∑ a, ‖c a‖ₑ * ∑' γ, ENNReal.ofReal (L γ) ^ p * ‖f a γ‖ₑ := by
      rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      simp only [ENNReal.tsum_mul_left]
    _ ≤ _ := sum_le_sum fun a _ ↦ mul_le_mul_right (hb a) ‖c a‖ₑ

end New.Filling
