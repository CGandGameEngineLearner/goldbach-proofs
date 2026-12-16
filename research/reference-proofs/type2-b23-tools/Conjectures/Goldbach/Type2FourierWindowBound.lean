import Mathlib.Analysis.Fourier.ZMod
import Conjectures.Goldbach.FrontierType2B2B4

open Finset MeasureTheory AddChar
open DyadicMixedB4Geometric DyadicMixedB4ArcDecomposition

namespace Conjectures.Goldbach.Type2FourierWindowBound_aux

noncomputable section

def signedWindow {M : ℕ} (n : ℕ) (I J : Finset ℕ)
    (W : ZMod M → ℂ) (A B : ℕ → ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ I, ∑ q ∈ J, W ((p : ZMod M) - (q : ZMod M)) *
    (plainPolynomial n (A p) t * shiftedPolynomial n (B q) t)

def windowCoeff {M : ℕ} [NeZero M] (W : ZMod M → ℂ) (k : ZMod M) : ℂ :=
  (M : ℂ)⁻¹ * ZMod.dft W k

def mix (I : Finset ℕ) (A : ℕ → ℕ → ℂ) (u : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ I, u p * A p m

def energy (n : ℕ) (I : Finset ℕ) (A : ℕ → ℕ → ℂ) : ℝ :=
  ∑ m ∈ range (n + 1), (∑ p ∈ I, ‖A p m‖) ^ 2

def positiveChar {M : ℕ} [NeZero M] (k : ZMod M) (p : ℕ) : ℂ :=
  ZMod.stdAddChar (k * (p : ZMod M))

def negativeChar {M : ℕ} [NeZero M] (k : ZMod M) (p : ℕ) : ℂ :=
  ZMod.stdAddChar (-(k * (p : ZMod M)))

/-- Fourier inversion separates the two labels without discarding the
phase of the window coefficient. -/
theorem windowExpansionMod {M : ℕ} [NeZero M] (W : ZMod M → ℂ) (p q : ZMod M) :
    W (p - q) =
      ∑ k : ZMod M, windowCoeff W k * (ZMod.stdAddChar (k * p) * ZMod.stdAddChar (-(k * q))) := by
  have h := congrFun (ZMod.dft.symm_apply_apply W) (p - q)
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [windowCoeff, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_sub, sub_eq_add_neg, map_add_eq_mul]
  ring

theorem windowExpansion {M : ℕ} [NeZero M] (W : ZMod M → ℂ) (p q : ℕ) :
    W ((p : ZMod M) - q) =
      ∑ k : ZMod M, windowCoeff W k * (positiveChar k p * negativeChar k q) :=
  windowExpansionMod W p q
theorem norm_positiveChar {M : ℕ} [NeZero M] (k : ZMod M) (p : ℕ) :
    ‖positiveChar k p‖ = 1 := by
  change ‖(ZMod.toCircle (k * (p : ZMod M)) : ℂ)‖ = 1
  exact Circle.norm_coe _

theorem norm_negativeChar {M : ℕ} [NeZero M] (k : ZMod M) (p : ℕ) :
    ‖negativeChar k p‖ = 1 := by
  change ‖(ZMod.toCircle (-(k * (p : ZMod M))) : ℂ)‖ = 1
  exact Circle.norm_coe _

theorem mixPolynomial (I : Finset ℕ) (A : ℕ → ℕ → ℂ) (u : ℕ → ℂ) (n : ℕ)
    (mode : ℕ → ℂ) :
    (∑ m ∈ range (n + 1), mix I A u m * mode m) =
      ∑ p ∈ I, u p * ∑ m ∈ range (n + 1), A p m * mode m := by
  simp only [mix, sum_mul, mul_assoc, mul_sum]
  exact sum_comm

theorem mixEnergy (n : ℕ) (I : Finset ℕ) (A : ℕ → ℕ → ℂ) (u : ℕ → ℂ)
    (hu : ∀ p ∈ I, ‖u p‖ ≤ 1) :
    (∑ m ∈ range (n + 1), ‖mix I A u m‖ ^ 2) ≤ energy n I A := by
  unfold energy
  apply sum_le_sum
  intro m _
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold mix
  refine (norm_sum_le _ _).trans (sum_le_sum (fun p hp => ?_))
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hu p hp) (norm_nonneg _)).trans_eq (one_mul _)

theorem mixedIntegralBound (n : ℕ) {arc : Set ℝ} (ha : MeasurableSet arc)
    (I J : Finset ℕ) (A B : ℕ → ℕ → ℂ) (u v : ℕ → ℂ)
    (hu : ∀ p ∈ I, ‖u p‖ ≤ 1) (hv : ∀ q ∈ J, ‖v q‖ ≤ 1) :
    ‖∫ t in (0 : ℝ)..1, arc.indicator
      (fun x => plainPolynomial n (mix I A u) x * shiftedPolynomial n (mix J B v) x) t‖ ≤
        (1 / 2 : ℝ) * (energy n I A + energy n J B) := by
  have hA : Continuous (plainPolynomial n (mix I A u)) := by
    unfold plainPolynomial phase
    fun_prop
  have hB := shiftedPolynomial_continuous n (mix J B v)
  refine (DyadicMixedB4YoungIntegral.norm_indicator_product_le (scale := 1)
    zero_lt_one ha hA.measurable hB.measurable
    ((hA.norm.pow 2).intervalIntegrable 0 1) ((hB.norm.pow 2).intervalIntegrable 0 1)).trans ?_
  simp only [one_mul, inv_one]
  have hParse : (∫ t in (0 : ℝ)..1, ‖plainPolynomial n (mix I A u) t‖ ^ 2) =
      ∑ m ∈ range (n + 1), ‖mix I A u m‖ ^ 2 := by
    simpa only [norm_shiftedPolynomial_eq] using shiftedPolynomial_parseval n (mix I A u)
  rw [hParse, shiftedPolynomial_parseval]
  exact mul_le_mul_of_nonneg_left (add_le_add (mixEnergy n I A u hu) (mixEnergy n J B v hv))
    (by norm_num)

theorem signedWindowExpansion {M : ℕ} [NeZero M] (n : ℕ) (I J : Finset ℕ)
    (W : ZMod M → ℂ) (A B : ℕ → ℕ → ℂ) (t : ℝ) :
    signedWindow n I J W A B t =
      ∑ k : ZMod M, windowCoeff W k *
        (plainPolynomial n (mix I A (positiveChar k)) t *
          shiftedPolynomial n (mix J B (negativeChar k)) t) := by
  unfold signedWindow
  let hand (k : ZMod M) (p q : ℕ) :=
    windowCoeff W k * (positiveChar k p * negativeChar k q) *
      (plainPolynomial n (A p) t * shiftedPolynomial n (B q) t)
  have hP (k : ZMod M) :
      plainPolynomial n (mix I A (positiveChar k)) t =
        ∑ p ∈ I, positiveChar k p * plainPolynomial n (A p) t :=
    mixPolynomial I A (positiveChar k) n (fun m => phase ((m : ℝ) * t))
  have hQ (k : ZMod M) :
      shiftedPolynomial n (mix J B (negativeChar k)) t =
        ∑ q ∈ J, negativeChar k q * shiftedPolynomial n (B q) t :=
    mixPolynomial J B (negativeChar k) n (fun m => phase ((((m : ℤ) - n : ℤ) : ℝ) * t))
  calc
    _ = ∑ p ∈ I, ∑ q ∈ J, ∑ k : ZMod M, hand k p q := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      rw [windowExpansion W p q, sum_mul]
    _ = ∑ p ∈ I, ∑ k : ZMod M, ∑ q ∈ J, hand k p q := by
      apply sum_congr rfl
      intro p _
      exact sum_comm
    _ = ∑ k : ZMod M, ∑ p ∈ I, ∑ q ∈ J, hand k p q := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [hP, hQ, sum_mul]
      simp only [mul_sum]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      dsimp only [hand]
      ring

/-- Complete unit fibres give the two signed Ramanujan factors of a
periodic gap window. The two window frequency shifts have opposite signs. -/
def unitRamanujan {M : ℕ} [NeZero M] (a : ZMod M) : ℂ :=
  ∑ p : (ZMod M)ˣ, ZMod.stdAddChar (a * (p : ZMod M))

theorem completeUnitWindow {M : ℕ} [NeZero M] (W : ZMod M → ℂ) (a c : ZMod M) :
    (∑ p : (ZMod M)ˣ, ∑ q : (ZMod M)ˣ,
      W ((p : ZMod M) - (q : ZMod M)) * ZMod.stdAddChar
        (a * (p : ZMod M) + c * (q : ZMod M))) =
      ∑ k : ZMod M, windowCoeff W k * (unitRamanujan (a + k) * unitRamanujan (c - k)) := by
  let hand (k : ZMod M) (p q : (ZMod M)ˣ) :=
    windowCoeff W k * (ZMod.stdAddChar ((a + k) * (p : ZMod M)) *
      ZMod.stdAddChar ((c - k) * (q : ZMod M)))
  calc
    _ = ∑ p : (ZMod M)ˣ, ∑ q : (ZMod M)ˣ, ∑ k : ZMod M, hand k p q := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      rw [windowExpansionMod W (p : ZMod M) (q : ZMod M), sum_mul]
      apply sum_congr rfl
      intro k _
      dsimp only [hand]
      rw [add_mul, sub_mul, sub_eq_add_neg, map_add_eq_mul, map_add_eq_mul, map_add_eq_mul]
      ring
    _ = ∑ p : (ZMod M)ˣ, ∑ k : ZMod M, ∑ q : (ZMod M)ˣ, hand k p q := by
      apply sum_congr rfl
      intro p _
      exact sum_comm
    _ = ∑ k : ZMod M, ∑ p : (ZMod M)ˣ, ∑ q : (ZMod M)ˣ, hand k p q := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k _
      unfold unitRamanujan
      rw [sum_mul]
      simp only [mul_sum, hand]


/-- The complete progression mean of the Ramanujan kernel keeps
only the case in which the progression step is zero modulo the denominator. -/
theorem unitRamanujanPeriod {M : ℕ} [NeZero M] (d : ZMod M) :
    (∑ k : ZMod M, unitRamanujan (d * k)) =
      if d = 0 then (M : ℂ) * (Fintype.card (ZMod M)ˣ : ℂ) else 0 := by
  unfold unitRamanujan
  rw [sum_comm]
  by_cases hd : d = 0
  · simp only [hd, zero_mul, map_zero_eq_one, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, ite_true]
    exact mul_comm _ _
  · rw [ite_eq_right hd]
    apply sum_eq_zero
    intro u _
    have hdu : d * (u : ZMod M) ≠ 0 := by
      intro he
      apply hd
      have h := congrArg (fun z => z * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) he
      simpa [mul_assoc] using h
    calc
      _ = ∑ k : ZMod M, ZMod.stdAddChar ((d * (u : ZMod M)) * k) := by
        apply sum_congr rfl
        intro k _
        congr 1
        ring
      _ = 0 := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M hdu)

/-- If each output frequency has at most K active labels, the grouped
energy pays K times the ungrouped coefficient energy. -/
theorem energy_le_multiplicity (n K : ℕ) (I : Finset ℕ) (A : ℕ → ℕ → ℂ)
    (hK : ∀ m ∈ range (n + 1), (I.filter (fun p => A p m ≠ 0)).card ≤ K) :
    energy n I A ≤ (K : ℝ) * ∑ m ∈ range (n + 1), ∑ p ∈ I, ‖A p m‖ ^ 2 := by
  unfold energy
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  let S := I.filter (fun p => A p m ≠ 0)
  have hsum : (∑ p ∈ I, ‖A p m‖) = ∑ p ∈ S, ‖A p m‖ := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : A p m = 0 <;> simp [h]
  have hCS := sum_mul_sq_le_sq_mul_sq (R := ℝ) S (fun _ => 1) (fun p => ‖A p m‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hCS
  rw [hsum]
  have hcard : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK m hm
  have hsubset : ∑ p ∈ S, ‖A p m‖ ^ 2 ≤ ∑ p ∈ I, ‖A p m‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intro _ _ _; positivity)
  exact hCS.trans
    (mul_le_mul hcard hsubset (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

end

end Conjectures.Goldbach.Type2FourierWindowBound_aux

namespace Conjectures.Goldbach

open Type2FourierWindowBound_aux

/-- A finite gap window is transferred to an integrable Fourier expansion.
The bound pays its Fourier absolute mass and the two grouped energies. -/
theorem Type2FourierWindowBound {M : ℕ} [NeZero M] (n : ℕ) {arc : Set ℝ}
    (ha : MeasurableSet arc) (I J : Finset ℕ)
    (W : ZMod M → ℂ) (A B : ℕ → ℕ → ℂ) :
    ‖∫ t in (0 : ℝ)..1, arc.indicator (signedWindow n I J W A B) t‖ ≤
      (∑ k : ZMod M, ‖windowCoeff W k‖) * ((1 / 2 : ℝ) * (energy n I A + energy n J B)) := by
  let pair (k : ZMod M) (t : ℝ) :=
    plainPolynomial n (mix I A (positiveChar k)) t *
      shiftedPolynomial n (mix J B (negativeChar k)) t
  have hPair (k : ZMod M) : Continuous (pair k) := by
    apply Continuous.mul
    · unfold plainPolynomial phase
      fun_prop
    · exact shiftedPolynomial_continuous _ _
  have hInt (k : ZMod M) : IntervalIntegrable
      (fun t => windowCoeff W k * arc.indicator (pair k) t) volume 0 1 :=
    (indicator_intervalIntegrable (hPair k) ha).const_mul _
  have integ :
      (∫ t in (0 : ℝ)..1, arc.indicator (signedWindow n I J W A B) t) =
      ∑ k : ZMod M, windowCoeff W k * (∫ t in (0 : ℝ)..1, arc.indicator (pair k) t) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, ∑ k : ZMod M, windowCoeff W k * arc.indicator (pair k) t := by
        apply intervalIntegral.integral_congr
        intro t _
        by_cases ht : t ∈ arc
        · simp only [Set.indicator_of_mem ht, signedWindowExpansion, pair]
        · simp [Set.indicator_of_notMem ht]
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (fun k _ => hInt k)]
        simp only [intervalIntegral.integral_const_mul]
  rw [integ]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mixedIntegralBound n ha I J A B (positiveChar k) (negativeChar k)
      (fun p _ => (norm_positiveChar k p).le) (fun q _ => (norm_negativeChar k q).le))
    (norm_nonneg _)

end Conjectures.Goldbach
