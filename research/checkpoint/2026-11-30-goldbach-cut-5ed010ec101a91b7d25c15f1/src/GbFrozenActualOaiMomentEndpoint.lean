import Mathlib
import OAI.NumberTheory.DirichletL.PrimeRows.NormFiberExtraction
import OAI.NumberTheory.DirichletL.GaussSum.RamifiedTracePhase
import OAI.NumberTheory.DirichletL.Mellin.CompactWeights
import Conjectures.Cuts.Taskb373b9470d243df0edd64926
import Conjectures.Cuts.Task29fa2aa6b48b75de06bb2b25
import Conjectures.Cuts.Cut20e26a8b03dd7de3402dd59c
import Conjectures.Cuts.Cutcc604e9f57dd2ec952d74370
import Conjectures.Cuts.Task5275d851b385c9f4263fe4f3

open scoped BigOperators Classical
open Filter


namespace GoldbachRationalPrimeRowAverage

theorem card_bad_primes_le_log (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n D : ℕ} (hn : 0 < n) (hnD : n ≤ D) (Bad : ℕ → Prop) [DecidablePred Bad]
    (hdvd : ∀ p ∈ P, Bad p → p ∣ n) :
    (P.filter Bad).card ≤ Nat.log 2 D := by
  have hsubset : P.filter Bad ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpP, hpBad⟩ := Finset.mem_filter.mp hp
    exact (hP p hpP).mem_primeFactors (hdvd p hpP hpBad) hn.ne'
  have hprod : ∏ p ∈ P.filter Bad, p ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsubset).trans n.prod_primeFactors_dvd
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  calc
    2 ^ (P.filter Bad).card = ∏ _p ∈ P.filter Bad, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ P.filter Bad, p :=
      Finset.prod_le_prod (fun p hp => (hP p (Finset.mem_filter.mp hp).1).two_le)
    _ ≤ D := (Nat.le_of_dvd hn hprod).trans hnD

/-- Recover the unmasked sum from its prime samples. Each term is deleted in at most
`Nat.log 2 D` samples, and the retained samples are controlled by their second moment. -/
theorem norm_sum_le_prime_sample_mean {α : Type*} (I : Finset α) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPpos : 0 < P.card) (N : α → ℕ) (D : ℕ)
    (hN : ∀ i ∈ I, 0 < N i ∧ N i ≤ D) (Good : ℕ → α → Prop)
    (hdvd : ∀ p ∈ P, ∀ i ∈ I, ¬ Good p i → p ∣ N i) (w : α → ℂ)
    (E : ℝ) (hE : (∑ p ∈ P, ‖∑ i ∈ I.filter (Good p), w i‖ ^ 2) ≤ E) :
    ‖∑ i ∈ I, w i‖ ≤ Real.sqrt (E / (P.card : ℝ)) +
      (Nat.log 2 D : ℝ) * (∑ i ∈ I, ‖w i‖) / (P.card : ℝ) := by
  let A (p : ℕ) := ∑ i ∈ I.filter (Good p), w i
  let R (p : ℕ) := ∑ i ∈ I.filter (fun i => ¬ Good p i), ‖w i‖
  have hrow (p : ℕ) : ‖∑ i ∈ I, w i‖ ≤ ‖A p‖ + R p := by
    have hsplit := Finset.sum_filter_add_sum_filter_not I (Good p) w
    calc
      ‖∑ i ∈ I, w i‖ = ‖A p + ∑ i ∈ I.filter (fun i => ¬ Good p i), w i‖ := by
        rw [← hsplit]
      _ ≤ ‖A p‖ + R p := (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
  have htotal : (P.card : ℝ) * ‖∑ i ∈ I, w i‖ ≤
      (∑ p ∈ P, ‖A p‖) + ∑ p ∈ P, R p := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := P) (fun p _ => hrow p))
  have herrors : (∑ p ∈ P, R p) ≤
      (Nat.log 2 D : ℝ) * ∑ i ∈ I, ‖w i‖ := by
    simp_rw [R, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (norm_nonneg _)
    apply card_bad_primes_le_log P hP (hN i hi).1 (hN i hi).2
    exact fun p hp => hdvd p hp i hi
  have hcard : 0 < (P.card : ℝ) := by exact_mod_cast hPpos
  have hCS : (∑ p ∈ P, ‖A p‖) ^ 2 ≤ (P.card : ℝ) * E := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) (fun p => ‖A p‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hE hcard.le)
  have hmean : (∑ p ∈ P, ‖A p‖) / (P.card : ℝ) ≤ Real.sqrt (E / (P.card : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hcard)).mpr
    calc
      _ ≤ (P.card : ℝ) * E := hCS
      _ = E / (P.card : ℝ) * (P.card : ℝ) ^ 2 := by field_simp
  have hnorm : ‖∑ i ∈ I, w i‖ ≤
      ((∑ p ∈ P, ‖A p‖) + (Nat.log 2 D : ℝ) * ∑ i ∈ I, ‖w i‖) / (P.card : ℝ) := by
    apply (le_div_iff₀ hcard).mpr
    rw [mul_comm]
    exact htotal.trans (add_le_add_right herrors _)
  rw [add_div] at hnorm
  exact hnorm.trans (add_le_add_left hmean _)


theorem eventually_log_two_ceil_le_rpow {r : ℝ} (hr : 0 < r) :
    ∀ᶠ Z : ℝ in atTop, (Nat.log 2 (2 * ⌈Z⌉₊) : ℝ) ≤ Z ^ r := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_atTop hr))
    (c := Real.log 2 / 4) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall,
    (tendsto_rpow_atTop hr).eventually_ge_atTop 4] with Z hZ hsmallZ hlarge
  have hZpos := zero_lt_one.trans_le hZ
  have hlog := (Real.log_nonneg hZ)
  have hsmall' : Real.log Z ≤ Real.log 2 / 4 * Z ^ r := by
    simpa only [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (Real.rpow_nonneg hZpos.le r)]
      using hsmallZ
  let D := 2 * ⌈Z⌉₊
  have hceil : 0 < ⌈Z⌉₊ := by exact_mod_cast hZpos.trans_le (Nat.le_ceil Z)
  have hD : 0 < D := Nat.mul_pos (by decide) hceil
  have hDle : (D : ℝ) ≤ 4 * Z := by
    dsimp [D]
    push_cast
    linarith [Nat.ceil_lt_add_one hZpos.le]
  have hpower : (2 : ℝ) ^ Nat.log 2 D ≤ (D : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hD.ne'
  have hlogD := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) hpower
  have hlogDle : Real.log (D : ℝ) ≤ 2 * Real.log 2 + Real.log Z := by
    have h := Real.log_le_log (by exact_mod_cast hD) hDle
    rw [Real.log_mul (by norm_num) hZpos.ne', show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.log_pow] at h
    exact h
  change (Nat.log 2 D : ℝ) ≤ Z ^ r
  apply (mul_le_mul_iff_left₀ hlog2).mp
  have hproduct := mul_nonneg (sub_nonneg.mpr hlarge) hlog2.le
  nlinarith only [hlogD, hlogDle, hsmall', hproduct, hlog2]

end GoldbachRationalPrimeRowAverage

namespace GoldbachCompactMellin

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

private def bumpData : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def bump (x : ℝ) : ℝ := bumpData x

private theorem bump_support (x : ℝ) (hx : x ≤ 1 ∨ 2 ≤ x) : bump x = 0 := by
  apply bumpData.zero_of_le_dist
  rw [Real.dist_eq]
  change (1 / 4 : ℝ) ≤ |x - 3 / 2|
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

private theorem bump_integral_pos : 0 < ∫ x : ℝ, bump x := by
  change 0 < ∫ x : ℝ, bumpData x
  have h : Integrable (bumpData : ℝ → ℝ) :=
    bumpData.continuous.integrable_of_hasCompactSupport bumpData.hasCompactSupport
  apply (integral_pos_iff_support_of_nonneg bumpData.nonneg' h).mpr
  rw [bumpData.support_eq]
  exact Metric.measure_ball_pos volume _ bumpData.rOut_pos

/-- The power cancels the Mellin kernel at the evaluation point.
The bump vanishes near the branch cut on the real axis. -/
def weight (z : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (1 - z) * (bump x : ℂ)

theorem weight_support (z : ℂ) (x : ℝ) (hx : x ≤ 1 ∨ 2 ≤ x) : weight z x = 0 := by
  simp [weight, bump_support x hx]

theorem weight_smooth (z : ℂ) : ContDiff ℝ ∞ (weight z) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : 0 < x
  · have hlog : ContDiffAt ℝ ∞ (fun y : ℝ => (Real.log y : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne')
    have hb : ContDiffAt ℝ ∞ (fun y : ℝ => (bump y : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x bumpData.contDiff.contDiffAt
    refine ((hlog.mul (contDiffAt_const (c := (1 : ℂ) - z))).cexp.mul hb).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy₀ : 0 < y := hy
    rw [weight, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy₀.ne'),
      ← Complex.ofReal_log hy₀.le]
  · have hx₁ : x < 1 := (le_of_not_gt hx).trans_lt zero_lt_one
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx₁] with y hy
    exact weight_support z y (Or.inl (show y < 1 from hy).le)

theorem weight_mellin_eq (z : ℂ) : mellin (weight z) z = (∫ x : ℝ, bump x : ℝ) := by
  rw [mellin]
  calc
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (z - 1) • weight z x) =
        ∫ x : ℝ in Ioi 0, (bump x : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx₀ : 0 < x := hx
      rw [smul_eq_mul, weight, ← mul_assoc,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx₀.ne')]
      simp
    _ = (∫ x : ℝ, bump x : ℝ) := by
      rw [integral_complex_ofReal, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have h : x ≤ 0 := le_of_not_gt hx
      exact bump_support x (Or.inl (h.trans zero_le_one))

theorem weight_mellin_ne_zero (z : ℂ) : mellin (weight z) z ≠ 0 := by
  rw [weight_mellin_eq]
  exact Complex.ofReal_ne_zero.mpr bump_integral_pos.ne'

end

end GoldbachCompactMellin


namespace GoldbachUndampedEulerBridge

open OAI OAI.CompactMellinBridge OAI.ShortDraftHeckeBridge
open Filter Asymptotics
open scoped ContDiff Topology

/-- The undamped outside-ideal sum gives a zero-free region once it
has a power-saving bound at infinity. -/
theorem nonvanishing_of_outside_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (S : Finset (Ideal OAI.FiniteSFactor.O)) (hS : ∀ P ∈ S, Prime P)
    (σ : ℝ) (hσ : σ < 1) (z : ℂ) (hz : σ < z.re)
    (hGrowth : (fun D : ℝ =>
      outsideCompactSum χ S (GoldbachCompactMellin.weight z) D⁻¹) =O[atTop]
      (fun D : ℝ => D ^ σ)) : χ.LFunction z ≠ 0 := by
  by_cases hz₁ : 1 ≤ z.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hz₁
  let W := GoldbachCompactMellin.weight z
  let A := fun D : ℝ => outsideCompactSum χ S W D⁻¹
  let a := OAI.FiniteSFactor.outsideCoeff S (baseChangeWeight χ)
  have hW : ContDiff ℝ ∞ W := GoldbachCompactMellin.weight_smooth z
  have hWs : ∀ x : ℝ, x ≤ 1 ∨ 2 ≤ x → W x = 0 :=
    GoldbachCompactMellin.weight_support z
  have hUpper : ∀ x : ℝ, 2 ≤ x → W x = 0 := fun x hx => hWs x (Or.inr hx)
  have hSum : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => a n * W ((n : ℝ) * t)) (outsideCompactSum χ S W t) :=
    outsideCompactSum_hasSum χ S W hUpper
  have hLocal := weighted_sum_inv_locallyIntegrableOn_pos a W (outsideCompactSum χ S W)
    hW hUpper hSum
  have hZero := weighted_sum_zero_near_small_D a (outsideCoeff_baseChange_zero χ S)
    W (outsideCompactSum χ S W) hUpper hSum
  have hM := OAI.ShortDraftMellin.inverse_mellin_analytic A σ hLocal hGrowth hZero
  have hz_ne : z ≠ 1 := by
    intro h
    exact hz₁ (by simp [h])
  exact (pair_zero_free_of_identity_gt_two χ (baseChangeChar χ) (Or.inl hχ) σ hσ
    (fun s => finiteEulerFactor χ S s * mellin A (-s)) (mellin W)
    ((finiteEulerFactor_analytic χ S hS σ).mul hM)
    (compact_weight_mellin_analytic W hW hWs σ)
    (outside_compact_euler_identity χ S hS W hW hWs)
    z hz hz_ne (GoldbachCompactMellin.weight_mellin_ne_zero z)).1

end GoldbachUndampedEulerBridge


namespace GoldbachSplitPrimeSample

open Asymptotics Filter
open scoped Topology

def primes (B : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 B).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 3])

theorem eventually_card_primes_ge_rpow (δ : ℝ) (hδ : δ < 1) :
    ∀ᶠ x : ℝ in atTop, x ^ δ ≤ ((primes ⌊x⌋₊).card : ℝ) := by
  have hφ : Nat.totient 3 = 2 := by decide
  have hlim : Tendsto (fun x : ℝ => (primes ⌊x⌋₊).card * Real.log x / x)
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [primes, hφ, Nat.cast_ofNat, one_div] using
      (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 3) (a := 1) (by decide))
  have hCount : ∀ᶠ x : ℝ in atTop, (1 / 4 : ℝ) <
      (primes ⌊x⌋₊).card * Real.log x / x :=
    hlim (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  have hLog := (isLittleO_log_rpow_atTop (sub_pos.mpr hδ)).def
    (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hCount, hLog, eventually_gt_atTop (1 : ℝ)] with x hCount hxLog hx
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  rw [Real.norm_of_nonneg hL.le, Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _)] at hxLog
  have hScaled : x ^ δ * Real.log x ≤ (primes ⌊x⌋₊).card * Real.log x := by
    calc
      _ ≤ x ^ δ * ((1 / 4 : ℝ) * x ^ (1 - δ)) :=
        mul_le_mul_of_nonneg_left hxLog (Real.rpow_nonneg hx₀.le _)
      _ = (1 / 4 : ℝ) * (x ^ δ * x ^ (1 - δ)) := by ring
      _ = (1 / 4 : ℝ) * x := by
        rw [← Real.rpow_add hx₀, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
      _ ≤ _ := ((lt_div_iff₀ hx₀).mp hCount).le
  exact le_of_not_gt fun h => (not_lt_of_ge hScaled) (mul_lt_mul_of_pos_right h hL)

theorem eventually_card_at_sample_radius :
    ∀ᶠ Z : ℝ in atTop, Z ^ (1 / 6 : ℝ) ≤ (primes ⌊Z ^ (17 / 96 : ℝ)⌋₊).card := by
  have ht := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 17 / 96)
  have hs := ht.eventually (eventually_card_primes_ge_rpow (16 / 17) (by norm_num))
  filter_upwards [hs, eventually_ge_atTop (0 : ℝ)] with Z hZ hZ₀
  change (Z ^ (17 / 96 : ℝ)) ^ (16 / 17 : ℝ) ≤ _ at hZ
  rw [← Real.rpow_mul hZ₀, show (17 / 96 : ℝ) * (16 / 17 : ℝ) = 1 / 6 by norm_num] at hZ
  exact hZ

theorem eventually_card_at_retained_sample_radius :
    ∀ᶠ Z : ℝ in atTop, Z ^ (1 / 6 : ℝ) ≤ (primes ⌊Z ^ (8 / 45 : ℝ)⌋₊).card := by
  have ht := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 45)
  have hs := ht.eventually (eventually_card_primes_ge_rpow (15 / 16) (by norm_num))
  filter_upwards [hs, eventually_ge_atTop (0 : ℝ)] with Z hZ hZ₀
  change (Z ^ (8 / 45 : ℝ)) ^ (15 / 16 : ℝ) ≤ _ at hZ
  rw [← Real.rpow_mul hZ₀, show (8 / 45 : ℝ) * (15 / 16 : ℝ) = 1 / 6 by norm_num] at hZ
  exact hZ

open NumberField

theorem exists_norm_generator_of_mod_three
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    [IsPrincipalIdealRing (𝓞 K)] {p : ℕ} (hp : p.Prime) (hmod : p ≡ 1 [MOD 3]) :
    ∃ a : 𝓞 K, Ideal.absNorm (Ideal.span {a}) = p := by
  let q : Ideal ℤ := Ideal.span {(p : ℤ)}
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : q.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨⟨P, hP, hOver⟩⟩ := q.nonempty_primesOver (S := 𝓞 K)
  letI : P.IsPrime := hP
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hOver
  have hp3 : ¬ p ∣ 3 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_three).mp h with h | h
    · exact hp.ne_one h
    · subst p
      exact (by decide : ¬ 3 ≡ 1 [MOD 3]) hmod
  have hres : (p : ZMod 3) = 1 := by
    exact (ZMod.natCast_eq_natCast_iff p 1 3).mpr hmod
  have hinertia : P.inertiaDeg ℤ = 1 := by
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K P hp3, hres, orderOf_one]
  have hQ : q.absNorm = p := by
    change (Ideal.span {(p : ℤ)}).absNorm = p
    rw [Ideal.absNorm_span_natCast]
    simp
  have hNorm := Ideal.absNorm_pow_inertiaDeg q P
  rw [hQ, hinertia, pow_one] at hNorm
  refine ⟨Submodule.IsPrincipal.generator P, ?_⟩
  rw [Ideal.span_singleton_generator]
  exact hNorm.symm

theorem exists_split_prime_rows
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    [IsPrincipalIdealRing (𝓞 K)] (B : ℕ) :
    ∃ generator : ↥(primes B) → 𝓞 K,
      (∀ p, Ideal.absNorm (Ideal.span {generator p}) = p.val) ∧
      (∀ p, Ideal.absNorm (Ideal.span {generator p ^ 6}) = p.val ^ 6) ∧
      Function.Injective (fun p => generator p ^ 6) := by
  have h (p : ↥(primes B)) : ∃ a : 𝓞 K, Ideal.absNorm (Ideal.span {a}) = p.val := by
    have hp := (Finset.mem_filter.mp p.property).2
    exact exists_norm_generator_of_mod_three K hp.1 hp.2
  choose generator hNorm using h
  have hPow (p : ↥(primes B)) : Ideal.absNorm (Ideal.span {generator p ^ 6}) = p.val ^ 6 := by
    rw [← Ideal.span_singleton_pow, map_pow, hNorm]
  refine ⟨generator, hNorm, hPow, ?_⟩
  intro p q hpq
  have hEq := congrArg (fun a : 𝓞 K => Ideal.absNorm (Ideal.span {a})) hpq
  rw [hPow p, hPow q] at hEq
  apply Subtype.ext
  exact (pow_left_inj₀ (Nat.zero_le p.val) (Nat.zero_le q.val) (by decide : (6 : ℕ) ≠ 0)).mp hEq

theorem prime_dvd_norm_of_not_coprime
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {p : ℕ} (hp : p.Prime) (I J : Ideal R) (hJ : J.absNorm = p)
    (hIJ : ¬ IsCoprime I J) : p ∣ I.absNorm := by
  by_contra hdiv
  apply hIJ
  have hInt : IsCoprime (I.absNorm : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((hp.coprime_iff_not_dvd.mpr hdiv).symm)
  have hR : IsCoprime (I.absNorm : R) (p : R) := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using hInt.map (Int.castRingHom R)
  have hmem : (p : R) ∈ J := by
    rw [← hJ]
    exact Ideal.absNorm_mem J
  obtain ⟨a, b, hab⟩ := hR
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← hab]
  exact Ideal.add_mem _
    (Submodule.mem_sup_left (I.mul_mem_left a (Ideal.absNorm_mem I)))
    (Submodule.mem_sup_right (J.mul_mem_left b hmem))

theorem sample_mean_square_loss {Z C P : ℝ} (hZ : 1 ≤ Z) (hC : 0 ≤ C)
    (hP : Z ^ (1 / 6 : ℝ) ≤ P) :
    Real.sqrt (C * Z * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (1 / 12 : ℝ) / P) ≤
      Real.sqrt C * Z ^ (119 / 120 : ℝ) := by
  have hZ₀ : 0 < Z := zero_lt_one.trans_le hZ
  have hsmall : 0 < Z ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hZ₀ _
  have hnum : 0 ≤ C * Z * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (1 / 12 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hZ₀.le) (Real.rpow_nonneg hZ₀.le _))
      (Real.rpow_nonneg hZ₀.le _)
  apply (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hnum hsmall hP)).trans_eq
  have hTop : Z * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (1 / 12 : ℝ) = Z ^ (43 / 20 : ℝ) := by
    conv_lhs =>
      arg 1
      arg 1
      rw [← Real.rpow_one Z]
    rw [← Real.rpow_add hZ₀, ← Real.rpow_add hZ₀]
    norm_num
  have hquot :
      C * Z * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (1 / 12 : ℝ) / Z ^ (1 / 6 : ℝ) =
        C * Z ^ (119 / 60 : ℝ) := by
    calc
      _ = C * ((Z * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (1 / 12 : ℝ)) / Z ^ (1 / 6 : ℝ)) := by
        rw [mul_div_assoc]
        ring
      _ = _ := by
        rw [hTop, ← Real.rpow_sub hZ₀,
          show (43 / 20 : ℝ) - 1 / 6 = 119 / 60 by norm_num]
  rw [hquot, Real.sqrt_mul hC, Real.sqrt_eq_rpow (Z ^ (119 / 60 : ℝ)), ← Real.rpow_mul hZ₀.le]
  congr 1
  norm_num

end GoldbachSplitPrimeSample


namespace GoldbachSixthProbeMask

open OAI OAI.ActualEisensteinCubic
open OAI.ConcretePrimeRowBridge hiding O
open OAI.ShortDraftHeckeBridge hiding O
open scoped Classical

-- The support computation follows the OAI ActiveConductor proof under Apache-2.0.
private theorem ideal_support_image (F : Finset (Ideal O)) {I : Ideal O} (hI : I ∈ F) :
    (idealSupport F I).image Subtype.val =
      (UniqueFactorizationMonoid.normalizedFactors I).toFinset := by
  ext P
  simp only [Finset.mem_image, Multiset.mem_toFinset]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (mem_idealSupport_iff F I p).mp hp
  · intro hP
    let p : primePool F := ⟨P, mem_primePool_iff.mpr ⟨I, hI, hP⟩⟩
    exact ⟨p, (mem_idealSupport_iff F I p).mpr hP, rfl⟩

private theorem ideal_support_product (F : Finset (Ideal O)) {I : Ideal O}
    (hI : I ∈ F) (hSquarefree : Squarefree I) :
    (∏ i ∈ idealSupport F I, i.val) = I := by
  have hNodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
    hSquarefree.ne_zero).mp hSquarefree
  calc
    _ = ∏ P ∈ (idealSupport F I).image Subtype.val, P := by
      rw [Finset.prod_image]
      exact fun a ha b hb h => Subtype.val_injective h
    _ = ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, P := by
      rw [ideal_support_image F hI]
    _ = (UniqueFactorizationMonoid.normalizedFactors I).prod := by
      change ((UniqueFactorizationMonoid.normalizedFactors I).toFinset.val.map id).prod = _
      rw [Multiset.map_id, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hNodup]
    _ = I := Ideal.prod_normalizedFactors_eq_self hSquarefree.ne_zero

private theorem prime_coprime_span_iff (P : Ideal O) [P.IsMaximal] (b : O) :
    IsCoprime P (Ideal.span {b}) ↔ b ∉ P := by
  rw [Ideal.isCoprime_iff_codisjoint,
    ← (Ideal.isMaximal_def.mp (inferInstance : P.IsMaximal)).not_le_iff_codisjoint,
    Ideal.span_singleton_le_iff_mem]

private theorem squarefree_sixth_row_coprime
    (F : Finset (Ideal O)) (hF : ∀ I ∈ F, I ≠ ⊥)
    (hg : ∀ I ∈ F, ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    {I : Ideal O} (hI : I ∈ F) (hsq : Squarefree I) (b : O) :
    idealSexticRow F hF hg I (b ^ 6) = if IsCoprime I (Ideal.span {b}) then 1 else 0 := by
  let _ : ∀ i : primePool F, i.val.IsMaximal := primePool_maximal F hF
  have hc : IsCoprime I (Ideal.span {b}) ↔ ¬ ∃ i ∈ idealSupport F I, b ∈ i.val := by
    conv_lhs => rw [← ideal_support_product F hI hsq]
    rw [IsCoprime.prod_left_iff]
    simp only [prime_coprime_span_iff, not_exists, not_and]
  have hMask : idealSexticRow F hF hg I (b ^ 6) =
      if ∃ i ∈ idealSupport F I, b ∈ i.val then 0 else 1 := by
    exact finiteSquarefreeRow_sixth_power (fun i : primePool F => i.val)
      (primePool_good F hg) (idealSupport F I) b
  rw [hMask, hc]
  by_cases h : ∃ i ∈ idealSupport F I, b ∈ i.val <;> simp [h]

/-- The sixth-power probe masks exactly the noncoprime ideals in the undamped sum. -/
theorem idealRowSum_sixth_eq_coprime_sum {q : ℕ}
    (F : Finset (Ideal O)) (hF : ∀ I ∈ F, I ≠ ⊥)
    (hg : ∀ I ∈ F, ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ) (b : O) :
    idealRowSum F hF hg χ W (b ^ 6) =
      ∑ I ∈ F with IsCoprime I (Ideal.span {b}), baseChangeWeight χ I * W (Ideal.absNorm I) := by
  rw [idealRowSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hsq : Squarefree I
  · rw [squarefree_sixth_row_coprime F hF hg hI hsq b]
    split_ifs <;> simp
  · rw [OAI.ConcretePrimeRowBridge.baseChangeWeight_zero_of_not_squarefree χ I hsq]
    simp

end GoldbachSixthProbeMask


namespace GoldbachSplitUndampedSample

open OAI OAI.CompactScaleBridge OAI.ConcretePrimeRowBridge OAI.ShortDraftHeckeBridge
open GoldbachRationalPrimeRowAverage
open Filter Asymptotics Finset
open scoped Classical ContDiff

noncomputable section

private abbrev Eis := OAI.ActualEisensteinCubic.O

def outsideRow {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset (Ideal Eis)) (hLambda : (Ideal.span {goodLambda} : Ideal Eis) ∈ S)
    (W : ℝ → ℂ) (D : ℕ) (Z : ℝ) : Eis → ℂ :=
  idealRowSum (outsideIdealsUpTo S D) (outsideIdealsUpTo_ne_bot S D)
    (outsideIdealsUpTo_good S D (badPrime_cover_of_lambdaIdeal_mem S hLambda))
    χ (fun n : ℕ => W ((n : ℝ) / Z))

def SplitOutsideMeanSquare {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset (Ideal Eis)) (hLambda : (Ideal.span {goodLambda} : Ideal Eis) ∈ S)
    (W : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ) (Z : ℝ), 1 ≤ Z → 2 * Z ≤ (D : ℝ) →
    ∀ T : Finset Eis,
      (∀ z ∈ T, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Z ^ (1 + 1 / 15 : ℝ)) →
      (∀ z ∈ T, z ≠ 0) →
      (∑ z ∈ T, ‖outsideRow χ S hLambda W D Z z‖ ^ 2) ≤
        C * Z * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (21 / 200 : ℝ)

private theorem eventually_dense_split_sample :
    ∀ᶠ Z : ℝ in atTop,
      Z ^ (7 / 40 : ℝ) ≤ (GoldbachSplitPrimeSample.primes ⌊Z ^ (8 / 45 : ℝ)⌋₊).card := by
  have hPower := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 45)
  have hCount := hPower.eventually
    (GoldbachSplitPrimeSample.eventually_card_primes_ge_rpow (63 / 64) (by norm_num))
  filter_upwards [hCount, eventually_ge_atTop (0 : ℝ)] with Z hCount hZ
  change (Z ^ (8 / 45 : ℝ)) ^ (63 / 64 : ℝ) ≤ _ at hCount
  rw [← Real.rpow_mul hZ, show (8 / 45 : ℝ) * (63 / 64) = 7 / 40 by norm_num] at hCount
  exact hCount

private theorem dense_sample_mean_square_loss {Z C P : ℝ} (hZ : 1 ≤ Z) (hC : 0 ≤ C)
    (hP : Z ^ (7 / 40 : ℝ) ≤ P) :
    Real.sqrt (C * Z * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (21 / 200 : ℝ) / P) ≤
      Real.sqrt C * Z ^ (599 / 600 : ℝ) := by
  have hZ₀ := zero_lt_one.trans_le hZ
  have hP₀ : 0 < Z ^ (7 / 40 : ℝ) := Real.rpow_pos_of_pos hZ₀ _
  apply (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hP₀ hP)).trans_eq
  have hRewrite : C * Z * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (21 / 200 : ℝ) / Z ^ (7 / 40 : ℝ)
      = C * Z ^ (599 / 300 : ℝ) := by
    calc
      _ = C * (Z ^ (1 : ℝ) * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (21 / 200 : ℝ) /
          Z ^ (7 / 40 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hZ₀, ← Real.rpow_add hZ₀, ← Real.rpow_sub hZ₀]; norm_num
  rw [hRewrite, Real.sqrt_mul hC, Real.sqrt_eq_rpow (Z ^ (599 / 300 : ℝ)), ← Real.rpow_mul hZ₀.le]
  congr 1
  norm_num

private theorem compact_weight_bound (W : ℝ → ℂ) (hW : Continuous W)
    (hSupport : ∀ x : ℝ, x ≤ 1 ∨ 2 ≤ x → W x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖W x‖ ≤ M := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).bddAbove_image hW.norm.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
  · exact (hM (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · rw [hSupport x (by
      rcases not_and_or.mp hx with h | h
      · exact Or.inl (le_of_lt (lt_of_not_ge h))
      · exact Or.inr (le_of_lt (lt_of_not_ge h))), norm_zero]
    exact le_max_left _ _

private theorem split_sample_deletion_le {Z M A P : ℝ} {D : ℕ}
    (hZ : 1 ≤ Z) (hM : 0 ≤ M) (hA : 0 ≤ A) (hMass : A ≤ 320 * M * Z)
    (hLog : (Nat.log 2 D : ℝ) ≤ Z ^ (1 / 24 : ℝ)) (hP : Z ^ (1 / 6 : ℝ) ≤ P) :
    (Nat.log 2 D : ℝ) * A / P ≤ 320 * M * Z ^ (599 / 600 : ℝ) := by
  have hZ₀ := zero_lt_one.trans_le hZ
  have hP₀ : 0 < Z ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hZ₀ _
  calc
    _ ≤ (Nat.log 2 D : ℝ) * A / Z ^ (1 / 6 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hP₀ hP
    _ ≤ (Z ^ (1 / 24 : ℝ) * (320 * M * Z)) / Z ^ (1 / 6 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul hLog hMass hA (by positivity)) hP₀.le
    _ = 320 * M * Z ^ (7 / 8 : ℝ) := by
      calc
        _ = 320 * M * (Z ^ (1 / 24 : ℝ) * Z ^ (1 : ℝ) / Z ^ (1 / 6 : ℝ)) := by
          rw [Real.rpow_one]
          ring
        _ = _ := by rw [← Real.rpow_add hZ₀, ← Real.rpow_sub hZ₀]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)) (by positivity)

set_option maxHeartbeats 800000 in
/-- Split prime sixth-power rows recover the undamped outside-ideal sum from the actual second moment. -/
theorem outside_power_of_split_mean_square {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset (Ideal Eis)) (hLambda : (Ideal.span {goodLambda} : Ideal Eis) ∈ S)
    (W : ℝ → ℂ) (hW : Continuous W)
    (hSupport : ∀ x : ℝ, x ≤ 1 ∨ 2 ≤ x → W x = 0)
    (hMean : SplitOutsideMeanSquare χ S hLambda W) :
    (fun Z : ℝ => OAI.CompactMellinBridge.outsideCompactSum χ S W Z⁻¹) =O[atTop]
      (fun Z : ℝ => Z ^ (599 / 600 : ℝ)) := by
  obtain ⟨C, hC, hMoment⟩ := hMean
  obtain ⟨M, hM, hWeight⟩ := compact_weight_bound W hW hSupport
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨Real.sqrt C + 320 * M, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_dense_split_sample,
    eventually_log_two_ceil_le_rpow (show (0 : ℝ) < 1 / 24 by norm_num)] with Z hZ hP hLog
  let K := OAI.ActualEisensteinSieve.K
  have : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  let B := ⌊Z ^ (8 / 45 : ℝ)⌋₊
  let P := GoldbachSplitPrimeSample.primes B
  obtain ⟨gen, hGen, hGenPow, hGenInjective⟩ := GoldbachSplitPrimeSample.exists_split_prime_rows K B
  let g (p : ℕ) : Eis := if h : p ∈ P then gen ⟨p, h⟩ else 1
  let D := 2 * ⌈Z⌉₊
  let F := outsideIdealsUpTo S D
  let Good (p : ℕ) (I : Ideal Eis) := IsCoprime I (Ideal.span {g p})
  let w (I : Ideal Eis) := baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / Z)
  let T := P.image (fun p => g p ^ 6)
  let E := C * Z * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (21 / 200 : ℝ)
  have hZ₀ := zero_lt_one.trans_le hZ
  have hPrime (p : ℕ) (hp : p ∈ P) : p.Prime := ((Finset.mem_filter.mp hp).2).1
  have hPpos : 0 < P.card := by
    have hp := (Real.rpow_pos_of_pos hZ₀ (7 / 40 : ℝ)).trans_le hP
    exact_mod_cast hp
  have hNorm (p : ℕ) (hp : p ∈ P) : Ideal.absNorm (Ideal.span {g p}) = p := by
    simpa only [g, dite_eq_left hp] using hGen ⟨p, hp⟩
  have hPow (p : ℕ) (hp : p ∈ P) : Ideal.absNorm (Ideal.span {g p ^ 6}) = p ^ 6 := by
    simpa only [g, dite_eq_left hp] using hGenPow ⟨p, hp⟩
  have hInj : Set.InjOn (fun p => g p ^ 6) (P : Set ℕ) := by
    intro p hp p' hp' heq
    have hp₁ : p ∈ P := hp
    have hp₂ : p' ∈ P := hp'
    exact congrArg Subtype.val (hGenInjective (by simpa only [g, dite_eq_left hp₁, dite_eq_left hp₂]
      using heq))
  have hF (I : Ideal Eis) (hI : I ∈ F) : 0 < Ideal.absNorm I ∧ Ideal.absNorm I ≤ D := by
    obtain ⟨h1, h2, _⟩ := mem_outsideIdealsUpTo.mp hI
    exact ⟨h1, h2⟩
  have hBad (p : ℕ) (hp : p ∈ P) (I : Ideal Eis) (_hI : I ∈ F)
      (hn : ¬ Good p I) : p ∣ Ideal.absNorm I :=
    GoldbachSplitPrimeSample.prime_dvd_norm_of_not_coprime (hPrime p hp) I
      (Ideal.span {g p}) (hNorm p hp) hn
  have hRows (z : Eis) (hz : z ∈ T) :
      (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Z ^ (1 + 1 / 15 : ℝ) ∧ z ≠ 0 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    have hpB : p ≤ B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hpR := (Nat.cast_le.mpr hpB).trans (Nat.floor_le (Real.rpow_nonneg hZ₀.le (8 / 45 : ℝ)))
    constructor
    · rw [hPow p hp, Nat.cast_pow]
      calc
        _ ≤ (Z ^ (8 / 45 : ℝ)) ^ (6 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hpR _
        _ = _ := by rw [← Real.rpow_mul_natCast hZ₀.le]; norm_num
    · intro hzero
      have h := hPow p hp
      rw [hzero, Ideal.span_singleton_zero, Ideal.absNorm_bot] at h
      exact (pow_ne_zero _ (hPrime p hp).ne_zero) h.symm
  have hD : 2 * Z ≤ (D : ℝ) := by
    dsimp only [D]
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil Z) (by norm_num)
  have hEnergy : (∑ p ∈ P, ‖∑ I ∈ F.filter (Good p), w I‖ ^ 2) ≤ E := by
    calc
      _ = ∑ p ∈ P, ‖outsideRow χ S hLambda W D Z (g p ^ 6)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [outsideRow, GoldbachSixthProbeMask.idealRowSum_sixth_eq_coprime_sum]
      _ = ∑ z ∈ T, ‖outsideRow χ S hLambda W D Z z‖ ^ 2 := by
        dsimp only [T]
        rw [Finset.sum_image hInj]
      _ ≤ _ := hMoment D Z hZ hD T (fun z hz => (hRows z hz).1) (fun z hz => (hRows z hz).2)
  have hAvg := norm_sum_le_prime_sample_mean F P hPrime hPpos Ideal.absNorm D hF
    Good hBad w E hEnergy
  have hDsmall : (D : ℝ) ≤ 4 * Z := by
    dsimp [D]
    push_cast
    linarith [Nat.ceil_lt_add_one hZ₀.le]
  have hCard : (F.card : ℝ) ≤ 320 * Z := by
    have h : (F.card : ℝ) ≤ ((64 * (D + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (outsideIdealsUpTo_card_le S D)
    push_cast at h
    linarith
  have hMass : (∑ I ∈ F, ‖w I‖) ≤ 320 * M * Z := calc
    _ ≤ ∑ _I ∈ F, M := by
      apply Finset.sum_le_sum
      intro I _
      change ‖baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / Z)‖ ≤ M
      rw [norm_mul]
      simpa only [one_mul] using
        mul_le_mul (baseChangeWeight_norm_le_one χ I) (hWeight _) (norm_nonneg _)
          (show (0 : ℝ) ≤ 1 by norm_num)
    _ = (F.card : ℝ) * M := by simp
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hCard hM]
  have hRoot := dense_sample_mean_square_loss hZ hC hP
  have hPbase : Z ^ (1 / 6 : ℝ) ≤ (P.card : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hZ (show (1 / 6 : ℝ) ≤ 7 / 40 by norm_num)).trans hP
  have hError := split_sample_deletion_le hZ hM (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    hMass hLog hPbase
  change ‖OAI.CompactMellinBridge.outsideCompactSum χ S W Z⁻¹‖ ≤ _
  rw [← realCompactOutsideSum_eq_outsideCompactSum χ S W Z hZ₀
    (fun x hx => hSupport x (Or.inr hx)), Real.norm_of_nonneg (Real.rpow_nonneg hZ₀.le _)]
  change ‖∑ I ∈ F, w I‖ ≤ _
  exact hAvg.trans ((add_le_add hRoot hError).trans_eq (by ring))

theorem nonvanishing_of_split_mean_square {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (S : Finset (Ideal Eis)) (hS : ∀ P ∈ S, Prime P)
    (hLambda : (Ideal.span {goodLambda} : Ideal Eis) ∈ S)
    (z : ℂ) (hz : (599 / 600 : ℝ) < z.re)
    (hMean : SplitOutsideMeanSquare χ S hLambda (GoldbachCompactMellin.weight z)) :
    χ.LFunction z ≠ 0 := by
  apply GoldbachUndampedEulerBridge.nonvanishing_of_outside_bound χ hχ S hS
    (599 / 600) (by norm_num) z hz
  exact outside_power_of_split_mean_square χ S hLambda _
    (GoldbachCompactMellin.weight_smooth z).continuous
    (GoldbachCompactMellin.weight_support z) hMean

end

end GoldbachSplitUndampedSample




open Finset Filter MeasureTheory GoldbachTwistedMellin DeepThreeQuarters
open scoped Interval Classical
noncomputable section
open scoped Topology


namespace GoldbachInteriorAudit

open PacketCanonicalDiscrepancy (continuous_discrepancy discrepancy correction)
open Asymptotics

theorem inner_width_le_contour_cutoff :
    ∀ᶠ n : ℕ in atTop,
      (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤
        (PacketCanonicalDiscrepancy.cutoff n : ℝ) := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show (0 : ℝ) < 5 / 42 by norm_num)).bound
      (show 0 < Real.log 2 ^ 2 / 8 by positivity)
  filter_upwards [eventually_ge_atTop (16 : ℕ), hCast.eventually hsmall,
    hCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)] with n hn hsmall hlog
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogNat := PacketLargeOddResidual.binaryLog_le_log_scale (show 2 ≤ n by omega)
  have hlogNat' : (Nat.log 2 (n + 2) : ℝ) ≤ 2 * Real.log n / Real.log 2 := by
    exact hlogNat.trans (div_le_div_of_nonneg_right (by linarith) hlog2.le)
  have hsmall' : Real.log (n : ℝ) ^ 2 ≤
      Real.log 2 ^ 2 / 8 * (n : ℝ) ^ (5 / 42 : ℝ) := by
    change ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤ _ at hsmall
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hsmall
  have hhalf : (Nat.log 2 (n + 2) : ℝ) ^ 2 ≤ (n : ℝ) ^ (5 / 42 : ℝ) / 2 := by
    calc
      _ ≤ (2 * Real.log n / Real.log 2) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hlogNat' _
      _ = 4 / Real.log 2 ^ 2 * Real.log n ^ 2 := by field_simp; ring
      _ ≤ 4 / Real.log 2 ^ 2 * (Real.log 2 ^ 2 / 8 * (n : ℝ) ^ (5 / 42 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsmall' (by positivity)
      _ = _ := by field_simp; ring
  have hroot : (2 : ℝ) ≤ (n : ℝ) ^ (2 / 7 : ℝ) := by
    have hb : (2 : ℝ) ^ (4 : ℝ) ≤ n := by
      rw [Real.rpow_ofNat]
      norm_num
      exact_mod_cast hn
    calc
      2 = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (2 : ℝ) ^ (4 * (2 / 7) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (4 : ℝ)) ^ (2 / 7 : ℝ) := Real.rpow_mul (by norm_num) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hb (by norm_num)
  have hFloor := Nat.lt_floor_add_one ((n : ℝ) ^ (2 / 7 : ℝ))
  rw [Nat.cast_pow]
  calc
    _ ≤ ((n : ℝ) ^ (5 / 42 : ℝ) / 2) * (n : ℝ) ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ = (n : ℝ) ^ (2 / 7 : ℝ) / 2 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add (zero_lt_one.trans_le hnR)]
      norm_num
    _ ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) := by
      unfold PacketCanonicalDiscrepancy.cutoff
      linarith

-- Generalizes the contour energy bound in Conjectures.Cuts.Taskb373b9470d243df0edd64926.
def subarcEnergy (n : ℕ) (mask : ℕ → ℕ → Set ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
    ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      (mask q a).indicator (fun t => ‖discrepancy n q a t‖^2) t

set_option maxHeartbeats 900000 in
theorem contour_discrepancy_on_subarcs :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 64 ≤ n →
      ∀ mask : ℕ → ℕ → Set ℝ, (∀ q a, MeasurableSet (mask q a)) →
      (∀ q ∈ Finset.Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∀ a t, t ∈ mask q a →
        |t - (a : ℝ) / q| ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) / ((q : ℝ) * n)) →
      subarcEnergy n mask ≤ C * (n : ℝ)^(157/175 : ℝ) * logScale n^8 := by
  obtain ⟨K,hK,hmodel⟩ := PacketNarrowContour.full_mangoldt_model
    (show (0:ℝ) < 1/100 by norm_num) (show (1/100:ℝ) ≤ 1/8 by norm_num)
  refine ⟨4*K^2,by positivity,?_⟩
  intro n hn mask hmask hRadius
  let x : ℝ := n
  let P := PacketCanonicalDiscrepancy.cutoff n
  let L := logScale x
  let U := x^(1/2 + 2*(1/100:ℝ))
  let B := (K * (Real.sqrt P * U * L^4))^2
  have hn0 : 0 < n := by omega
  have hx0 : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast hn0
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hP : (P : ℝ) ≤ x^(2/7:ℝ) := Nat.floor_le (by positivity)
  have hsqrt : (P : ℝ) ≤ Real.sqrt x := by
    refine hP.trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  let F (q a : ℕ) (t : ℝ) : ℝ :=
    if a.Coprime q then ‖discrepancy n q a t‖^2 else 0
  have hcont (q a : ℕ) : Continuous (F q a) := by
    by_cases ha : a.Coprime q
    · simp only [F,ite_eq_left ha]
      exact (continuous_pow 2).comp (continuous_discrepancy n q a).norm
    · simp only [F,ite_eq_right ha]
      exact continuous_const
  have hbound (q : ℕ) (hq : q ∈ Finset.Icc 1 P) (a : ℕ) (t : ℝ)
      (ht : t ∈ mask q a) : F q a t ≤ B := by
    have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    let _ : NeZero q := ⟨hq0⟩
    by_cases ha : a.Coprime q
    · have hqP : (q : ℝ) ≤ P := by exact_mod_cast (Finset.mem_Icc.mp hq).2
      have h := hmodel n hn a q ha P hqP hsqrt (t-(a:ℝ)/q) (hRadius q hq a t ht)
      have hcenter : (a : ℝ)/q + (t-(a:ℝ)/q) = t := by ring
      rw [hcenter] at h
      have h' : ‖discrepancy n q a t‖ ≤ K * (Real.sqrt P * U * L^4) := by
        simpa only [discrepancy,correction,dite_eq_right hq0] using h
      simpa only [F,ite_eq_left ha,B] using pow_le_pow_left₀ (norm_nonneg _) h' 2
    · simp only [F,ite_eq_right ha]
      exact sq_nonneg _
  have hmass := PacketNarrowArcMass.weighted_integral_le n P hn0 (B := B) (sq_nonneg _)
    mask F hmask hcont hRadius hbound
  have hEq :
      (fun t : ℝ => ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        (mask q a).indicator (fun t => ‖discrepancy n q a t‖^2) t) =
      (fun t : ℝ => ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        (mask q a).indicator (F q a) t) := by
    funext t
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro a ha
    simp only [F,ite_eq_left (mem_filter.mp ha).2]
  have henergy : subarcEnergy n mask ≤ 4 * (P : ℝ)^2 / x * B := by
    unfold subarcEnergy
    change (∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 P,
      ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
        (mask q a).indicator (fun t => ‖discrepancy n q a t‖^2) t) ≤ _
    rw [hEq]
    exact hmass
  have hU : U^2 = x^(26/25 : ℝ) := by
    dsimp only [U]
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hUdiv : U^2 / x = x^(1/25 : ℝ) := calc
    _ = x^(26/25 : ℝ) / x^(1 : ℝ) := by rw [hU,Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hx0]; norm_num
  have hP3 : (P : ℝ)^3 ≤ x^(6/7 : ℝ) := calc
    _ ≤ (x^(2/7 : ℝ))^3 := pow_le_pow_left₀ (Nat.cast_nonneg P) hP 3
    _ = _ := by rw [← Real.rpow_mul_natCast hx0.le]; norm_num
  have hB : B = K^2 * (P : ℝ) * U^2 * L^8 := by
    dsimp only [B]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg P)]
    ring
  calc
    subarcEnergy n mask ≤ 4 * (P : ℝ)^2 / x * B := henergy
    _ = 4*K^2 * (P : ℝ)^3 * (U^2 / x) * L^8 := by rw [hB]; ring
    _ ≤ 4*K^2 * x^(6/7 : ℝ) * x^(1/25 : ℝ) * L^8 := by
      rw [hUdiv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP3 (by positivity)) (by positivity)) (by positivity)
    _ = 4*K^2 * x^(157/175 : ℝ) * L^8 := by
      rw [mul_assoc (4*K^2), ← Real.rpow_add hx0]
      norm_num

theorem contour_discrepancy_eventually_small {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ mask : ℕ → ℕ → Set ℝ,
      (∀ q a, MeasurableSet (mask q a)) →
      (∀ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∀ a t, t ∈ mask q a →
        |t - (a : ℝ) / q| ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) / ((q : ℝ) * n)) →
      subarcEnergy n mask ≤ A * (n : ℝ) / (1 + Real.log (n : ℝ))^2 := by
  obtain ⟨C,hC,hpower⟩ := contour_discrepancy_on_subarcs
  let D : ℝ := (3 : ℝ)^8 * (2 : ℝ)^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hscale : 0 < A / (C*D) := div_pos hA (mul_pos hC hD)
  have hlog := (isLittleO_log_rpow_rpow_atTop (10 : ℝ)
    (show (0 : ℝ) < 18/175 by norm_num)).bound hscale
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (64 : ℕ),
    ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually hlog] with n hn hL1 hlittle
  intro mask hmask hRadius
  let x : ℝ := n
  let U := 1+Real.log x
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hlog0 : 0 ≤ Real.log x := zero_le_one.trans hL1
  have hU0 : 0 < U := by dsimp only [U]; linarith only [hL1]
  have hScale0 : 0 ≤ logScale x := zero_le_one.trans (logScale_one hx)
  have hL3 : logScale x ≤ 3 * Real.log x := by
    unfold logScale
    rw [Real.log_mul (by norm_num) hx0.ne']
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at htwo
    linarith only [htwo,hL1]
  have hU2 : U ≤ 2 * Real.log x := by dsimp only [U]; linarith only [hL1]
  have hlogs : logScale x^8 * U^2 ≤ D * (Real.log x)^10 := calc
    _ ≤ (3 * Real.log x)^8 * (2 * Real.log x)^2 :=
      mul_le_mul (pow_le_pow_left₀ hScale0 hL3 8) (pow_le_pow_left₀ hU0.le hU2 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by dsimp only [D]; ring
  have hsaving : (Real.log x)^10 ≤ (A / (C*D)) * x^(18/175 : ℝ) := by
    change ‖(Real.log x)^(10 : ℝ)‖ ≤ (A / (C*D)) * ‖x^(18/175 : ℝ)‖ at hlittle
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hlog0 10),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le (18/175 : ℝ))] at hlittle
  change subarcEnergy n mask ≤ A*x/U^2
  apply (le_div_iff₀ (pow_pos hU0 2)).mpr
  calc
    _ ≤ (C*x^(157/175 : ℝ) * logScale x^8) * U^2 :=
      mul_le_mul_of_nonneg_right (hpower n hn mask hmask hRadius) (sq_nonneg _)
    _ = (C*x^(157/175 : ℝ)) * (logScale x^8 * U^2) := by ring
    _ ≤ (C*x^(157/175 : ℝ)) * (D*(Real.log x)^10) :=
      mul_le_mul_of_nonneg_left hlogs (by positivity)
    _ = (C*D*x^(157/175 : ℝ)) * (Real.log x)^10 := by ring
    _ ≤ (C*D*x^(157/175 : ℝ)) * ((A/(C*D))*x^(18/175 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsaving (by positivity)
    _ = ((C*D)*(A/(C*D))) * (x^(157/175 : ℝ)*x^(18/175 : ℝ)) := by ring
    _ = _ := by
      have hcancel : (C*D)*(A/(C*D)) = A := by
        rw [mul_comm (C*D),div_mul_cancel₀ _ (mul_pos hC hD).ne']
      rw [hcancel,← Real.rpow_add hx0]
      norm_num

theorem mangoldt_sub_prime_wave (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t -
      weightedSum n primeWeight t‖ ≤ 2 * Real.sqrt n * Real.log n := by
  have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - primeWeight k := by
    by_cases hk : k.Prime <;> simp [primeWeight, hk, ArithmeticFunction.vonMangoldt_apply_prime]
  unfold weightedSum
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul, ← Complex.ofReal_sub]
  calc
    _ ≤ ∑ k ∈ range (n + 1),
        ‖((ArithmeticFunction.vonMangoldt k - primeWeight k : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ = ∑ k ∈ range (n + 1), (ArithmeticFunction.vonMangoldt k - primeWeight k) := by
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi, Chebyshev.theta, primeWeight, sum_filter, sum_sub_distrib]
    _ ≤ 2 * Real.sqrt n * Real.log n := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

theorem prime_power_error_on_subarcs (n : ℕ) (hn : 1 ≤ n)
    (mask : ℕ → ℕ → Set ℝ) (hmask : ∀ q a, MeasurableSet (mask q a))
    (hRadius : ∀ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∀ a t, t ∈ mask q a →
      |t - (a : ℝ) / q| ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) / ((q : ℝ) * n)) :
    (∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (mask q a).indicator (fun u =>
          ‖weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) u -
            weightedSum n primeWeight u‖ ^ 2) t) ≤
      16 * (n : ℝ) ^ (4 / 7 : ℝ) * Real.log (n : ℝ) ^ 2 := by
  let P := PacketCanonicalDiscrepancy.cutoff n
  let B := (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ^ 2
  have hcont (w : ℕ → ℝ) : Continuous (weightedSum n w) := by
    unfold weightedSum
    exact continuous_finsetSum _ (fun _ _ => by fun_prop)
  have henergy := PacketNarrowArcMass.weighted_integral_le n P hn (B := B)
    (sq_nonneg _) mask
    (fun _ _ u => ‖weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) u -
        weightedSum n primeWeight u‖ ^ 2)
    hmask (fun _ _ => ((hcont _).sub (hcont _)).norm.pow 2) hRadius
    (fun _ _ _ t _ => pow_le_pow_left₀ (norm_nonneg _) (mangoldt_sub_prime_wave n hn t) 2)
  have hP : (P : ℝ) ^ 2 ≤ (n : ℝ) ^ (4 / 7 : ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg P) (Nat.floor_le (by positivity)) 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  refine henergy.trans ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  calc
    _ = 16 * (P : ℝ) ^ 2 * Real.log (n : ℝ) ^ 2 := by
      rw [show B = 4 * (n : ℝ) * Real.log (n : ℝ) ^ 2 by
        dsimp [B]
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        ring]
      field_simp [hn0] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hP (by norm_num)) (sq_nonneg _)

open PacketSmallOddResidual in
theorem eventually_no_small_odd_near_zeros (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, noSmallNearZeros n B := by
  obtain ⟨C, hC, hGrowth⟩ := eventually_primitive_growth B
  apply eventually_noSmallNearZeros_of_character_cases B 7 hC hGrowth
  filter_upwards [PacketSmallOddPrincipalQuadratic.eventually_principal_or_quadratic_no_near_zero B]
    with n hReal
  intro q _ hq hOdd χ hPrim hSq z hz
  exact hReal q hq hOdd χ hPrim (Or.inr hSq) z hz

open PacketCorrectionPartition in
theorem actual_prime_remainder_eq (n q a : ℕ) (t : ℝ) :
    let b := t - (a : ℝ) / q
    weightedSum n primeWeight t - PacketNarrowContour.fullPole n q b +
        arcPart n q a (near n (PacketCanonicalDiscrepancy.cutoff n)) b =
      discrepancy n q a t +
        (weightedSum n primeWeight t -
          weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t) -
        arcPart n q a (far n (PacketCanonicalDiscrepancy.cutoff n)) b -
        arcPart n q a (high n (PacketCanonicalDiscrepancy.cutoff n)) b := by
  dsimp only
  unfold discrepancy
  rw [correction_eq_arcParts n (PacketCanonicalDiscrepancy.cutoff n)]
  ring

namespace CharacterTransfer

open Complex DirichletCharacter Goldbach PacketCorrectionPartition PacketCanonicalCharacterEnergy
open scoped ComplexConjugate

def subarcProfileEnergy (Q : Finset ℕ) (mask : ℕ → ℕ → Set ℝ)
    (f : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
    (mask q a).indicator (fun u => ‖f q a (u - (a : ℝ)/q)‖^2) t

-- The finite-character orthogonality argument follows Taskb373b9470d243df0edd64926.
private theorem subarc_integral_le_band (n q a : ℕ) (f : ℝ → ℂ) (hf : Continuous f)
    (s : Set ℝ) (hs : MeasurableSet s)
    (hRadius : ∀ t ∈ s, |t - (a : ℝ) / q| ≤ radius (PacketCanonicalDiscrepancy.cutoff n) n q) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun u => ‖f (u-(a : ℝ)/q)‖^2) t) ≤
      bandEnergy f (radius (PacketCanonicalDiscrepancy.cutoff n) n q) := by
  let c := (a : ℝ)/q
  let R := radius (PacketCanonicalDiscrepancy.cutoff n) n q
  let g (u : ℝ) := ‖f u‖^2
  have hR : 0 ≤ R := by dsimp [R, radius]; positivity
  have hc : c-R ≤ c+R := by linarith only [hR]
  have hT : Set.Ioc (0 : ℝ) 1 ∩ s ⊆ Set.Icc (c-R) (c+R) := by
    intro x hx
    have hab : |x-c| ≤ R := hRadius x hx.2
    obtain ⟨hl, hu⟩ := abs_le.mp hab
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hcont : Continuous (fun u : ℝ => g (u-c)) :=
    (hf.norm.pow 2).comp (continuous_id.sub continuous_const)
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs]
  change (∫ t in Set.Ioc (0 : ℝ) 1 ∩ s, g (t-c)) ≤ _
  calc
    _ ≤ ∫ t in Set.Icc (c-R) (c+R), g (t-c) :=
      setIntegral_mono_set hcont.integrableOn_Icc
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hT)
    _ = bandEnergy f R := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc]
      have hShift := intervalIntegral.integral_comp_add_right (f := g) (a := c-R) (b := c+R) (-c)
      rw [show c-R + -c = -R by ring, show c+R + -c = R by ring] at hShift
      simpa only [sub_eq_add_neg, bandEnergy, g] using hShift

/- Character orthogonality follows the verified GoldbachMajorEnergy proof in
Conjectures/Goldbach/BinaryShiftExceptionUnion.lean. -/
private theorem norm_energy_of_columns {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : A → B → ℂ) (D : A → ℝ)
    (hK : ∀ r s : A, (∑ b : B, conj (K r b) * K s b) =
      if r = s then (D r : ℂ) else 0) (f : A → ℂ) :
    (∑ b : B, ‖∑ r : A, f r * K r b‖^2) =
      ∑ r : A, D r * ‖f r‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
  calc
    _ = ∑ b : B, ∑ r : A, ∑ s : A, conj (f r) * f s * (conj (K r b) * K s b) := by
      refine sum_congr rfl fun b _ => ?_
      simp only [map_sum, map_mul, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      ring
    _ = ∑ r : A, ∑ s : A, conj (f r) * f s * (∑ b : B, conj (K r b) * K s b) := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      simp only [hK, mul_ite, mul_zero, sum_ite_eq]
      rw [if_pos (mem_univ r)] <;> ring

private theorem character_energy_identity {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) =
      ∑ χ : DirichletCharacter ℂ q, (q.totient : ℝ) * ‖f χ * additiveWeight 1 χ‖^2 := by
  have horth (χ ψ : DirichletCharacter ℂ q) :
      (∑ b : (ZMod q)ˣ, conj (χ (b : ZMod q)) * ψ (b : ZMod q)) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
    have he (b : ZMod q) : conj (χ b) * ψ b = (χ⁻¹ * ψ) b := by
      rw [MulChar.mul_apply, ← MulChar.star_apply', starRingEnd_apply]
    simp_rw [he]
    have hs (θ : DirichletCharacter ℂ q) :
        (∑ a : (ZMod q)ˣ, θ (a : ZMod q)) = ∑ a : ZMod q, θ a := by
      apply Fintype.sum_of_injective Units.val Units.val_injective
      · intro a ha
        exact MulChar.map_nonunit _ (fun ⟨b, hb⟩ => ha ⟨b, hb⟩)
      · intro a
        rfl
    rw [hs]
    by_cases h : χ = ψ
    · subst ψ
      rw [inv_mul_cancel, ite_eq_left rfl, MulChar.sum_one_eq_card_units,
        ZMod.card_units_eq_totient]
    · rw [ite_eq_right h, MulChar.sum_eq_zero_of_ne_one]
      intro hh
      apply h
      rw [← mul_left_cancel_iff (a := χ⁻¹), hh, inv_mul_cancel]
  rw [← norm_energy_of_columns (fun χ (b : (ZMod q)ˣ) => χ (b : ZMod q))
    (fun _ => (q.totient : ℝ)) (by simpa only [Complex.ofReal_natCast] using horth)
    (fun χ => f χ * additiveWeight 1 χ)]
  simp_rw [additiveWeight_unit_factor, mul_assoc]

private theorem character_energy_le {q : ℕ} [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, f χ * additiveWeight (a : ZMod q) χ‖^2) ≤
      ∑ χ : DirichletCharacter ℂ q, (χ.conductor : ℝ) / q.totient * ‖f χ‖^2 := by
  rw [character_energy_identity]
  apply sum_le_sum
  intro χ _
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hg := PacketGaussBound.norm_dirichlet_gauss_standard χ⁻¹
  rw [conductor_inv] at hg
  have h := additiveWeight_sq_le_conductor χ (isUnit_one : IsUnit (1 : ZMod q)) hg
  rw [norm_mul, mul_pow]
  calc
    _ ≤ (q.totient : ℝ) * (‖f χ‖^2 * ((χ.conductor : ℝ) / (q.totient : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hφ.le
    _ = _ := by field_simp [hφ.ne']

private theorem sum_reduced {q : ℕ} [NeZero q] (f : ℕ → ℝ) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), f a) =
      ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  symm
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt (u : ZMod q)), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : ZMod q)) huv
  · intro r hr
    obtain ⟨hrange, hcop⟩ := mem_filter.mp hr
    let hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
    exact ⟨hu.unit, mem_univ _, by rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (mem_range.mp hrange)]⟩
  · intro u _
    rfl

private theorem arcProfile_closed_numerators_le (n q : ℕ) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) :
    (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q),
      bandEnergy (arcProfile n q a F) (radius (PacketCanonicalDiscrepancy.cutoff n) n q)) ≤
      2 * (∑ a ∈ (range q).filter (fun a => a.Coprime q),
        bandEnergy (arcProfile n q a F) (radius (PacketCanonicalDiscrepancy.cutoff n) n q)) := by
  let f (a : ℕ) := bandEnergy (arcProfile n q a F) (radius (PacketCanonicalDiscrepancy.cutoff n) n q)
  have hnonneg (a : ℕ) : 0 ≤ f a :=
    bandEnergy_nonneg _ (by unfold radius; positivity)
  have hcast : arcProfile n q q F = arcProfile n q 0 F := by
    funext β
    simp only [arcProfile, ZMod.natCast_self, Nat.cast_zero]
  simp only [f] at hnonneg
  change (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), f a) ≤
    2 * (∑ a ∈ (range q).filter (fun a => a.Coprime q), f a)
  rw [sum_filter, sum_range_succ, ← sum_filter]
  by_cases hq : q.Coprime q
  · have hq1 : q = 1 := by simpa only [Nat.Coprime, Nat.gcd_self] using hq
    have hfq : f q = f 0 := by simp only [f, hcast]
    rw [if_pos hq, hfq]
    have hm : 0 ∈ (range q).filter (fun a => a.Coprime q) := by simp [hq1]
    have hone : f 0 ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a :=
      single_le_sum (fun a _ => hnonneg a) hm
    linarith only [hone]
  · rw [if_neg hq, add_zero]
    have hs : 0 ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), f a :=
      sum_nonneg (fun a _ => hnonneg a)
    linarith only [hs]

private theorem reduced_band_le (n q : ℕ) [NeZero q]
    (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ) (hF : ∀ r ψ, Continuous (F r ψ)) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q),
      bandEnergy (arcProfile n q a F) (radius (PacketCanonicalDiscrepancy.cutoff n) n q)) ≤
      ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
        bandEnergy (F χ.conductor χ.primitiveCharacter) (radius (PacketCanonicalDiscrepancy.cutoff n) n q) := by
  let R := radius (PacketCanonicalDiscrepancy.cutoff n) n q
  let A (a : (ZMod q)ˣ) (t : ℝ) := ‖arcProfile n q (a : ZMod q).val F t‖^2
  let V (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    ((χ.conductor : ℝ)/q.totient) * ‖F χ.conductor χ.primitiveCharacter t‖^2
  have hA (a : (ZMod q)ˣ) : IntervalIntegrable (A a) volume (-R) R :=
    ((arcProfile_continuous n q (a : ZMod q).val F hF).norm.pow 2).intervalIntegrable _ _
  have hV (χ : DirichletCharacter ℂ q) : IntervalIntegrable (V χ) volume (-R) R :=
    (((hF χ.conductor χ.primitiveCharacter).norm.pow 2).const_mul _).intervalIntegrable _ _
  rw [sum_reduced]
  simp only [bandEnergy, ← intervalIntegral.integral_const_mul]
  change (∑ a : (ZMod q)ˣ, (∫ β in (-R)..R, A a β)) ≤
    ∑ χ : DirichletCharacter ℂ q, (∫ β in (-R)..R, V χ β)
  rw [← intervalIntegral.integral_finsetSum (fun a _ => hA a),
    ← intervalIntegral.integral_finsetSum (fun χ _ => hV χ)]
  have hR : 0 ≤ R := by dsimp [R, radius]; positivity
  apply intervalIntegral.integral_mono_on (neg_le_self hR)
  · simpa only [sum_fn] using IntervalIntegrable.sum (univ : Finset ((ZMod q)ˣ)) (fun a _ => hA a)
  · simpa only [sum_fn] using IntervalIntegrable.sum (univ : Finset (DirichletCharacter ℂ q))
      (fun χ _ => hV χ)
  · intro β _
    have he (a : (ZMod q)ˣ) : arcProfile n q (a : ZMod q).val F β =
        ∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter β *
          additiveWeight (a : ZMod q) χ := by
      simp only [arcProfile, dif_neg (NeZero.ne q), ZMod.natCast_zmod_val]
    simpa only [A,V,he] using character_energy_le (fun χ => F χ.conductor χ.primitiveCharacter β)

set_option maxHeartbeats 800000 in
theorem subarc_primitive_energy_le (n : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (mask : ℕ → ℕ → Set ℝ) (hmask : ∀ q a, MeasurableSet (mask q a))
    (hRadius : ∀ q ∈ Q, ∀ a t, t ∈ mask q a →
      |t - (a : ℝ) / q| ≤ radius (PacketCanonicalDiscrepancy.cutoff n) n q)
    (hQ : Q ⊆ Icc 1 (PacketCanonicalDiscrepancy.cutoff n)) (F : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℂ)
    (hF : ∀ r ψ, Continuous (F r ψ)) :
    subarcProfileEnergy Q mask (fun q a => arcProfile n q a F) ≤
      2 * modulusCost (PacketCanonicalDiscrepancy.cutoff n) *
        (∑ r ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
          (fun ψ => ψ.IsPrimitive), bandEnergy (F r ψ) (radius (PacketCanonicalDiscrepancy.cutoff n) n r)) := by
  let P := PacketCanonicalDiscrepancy.cutoff n
  let A (q : ℕ) := (range (q+1)).filter (fun a => a.Coprime q)
  let W (q a : ℕ) (t : ℝ) := (mask q a).indicator
    (fun u => ‖arcProfile n q a F (u-(a : ℝ)/q)‖^2) t
  have hW (q a : ℕ) : IntervalIntegrable (W q a) volume (0 : ℝ) 1 := by
    have hc : Continuous (fun t : ℝ => arcProfile n q a F (t - (a : ℝ)/q)) :=
      (arcProfile_continuous n q a F hF).comp (continuous_id.sub continuous_const)
    have h := (hc.norm.pow 2).intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨h.1.indicator (hmask q a), h.2.indicator (hmask q a)⟩
  have hA (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ A q, W q a t) volume (0 : ℝ) 1 := by
    simpa only [sum_fn] using IntervalIntegrable.sum (A q) (fun a _ => hW q a)
  have hweight (r : ℕ) (hr : r ∈ Icc 1 P) :
      (∑ q ∈ Q.filter (fun q => r ∣ q), (r : ℝ)/q.totient) ≤ modulusCost P := by
    have he (q : ℕ) (hq : q ∈ Q.filter (fun q => r ∣ q)) :
        (r : ℝ)/q.totient = ((q : ℝ)/(q.totient : ℝ))^1 * ((r : ℝ)/q) := by
      have hq0 : 0 < q := (mem_Icc.mp (hQ (mem_filter.mp hq).1)).1
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
      have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
      field_simp [hqR, hφ] <;> ring
    rw [sum_congr rfl he]
    exact multiple_weight_le P r 1 (mem_Icc.mp hr).1 Q hQ |>.trans_eq (by simp [modulusCost])
  change (∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ A q, W q a t) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun q _ => hA q)]
  calc
    _ ≤ ∑ q ∈ Q, ∑ a ∈ A q, bandEnergy (arcProfile n q a F) (radius P n q) := by
      apply sum_le_sum
      intro q hq
      rw [intervalIntegral.integral_finsetSum (fun a _ => hW q a)]
      exact sum_le_sum (fun a _ => subarc_integral_le_band n q a _
        (arcProfile_continuous n q a F hF) (mask q a) (hmask q a) (fun t ht => hRadius q hq a t ht))
    _ ≤ ∑ q ∈ Q, 2 * ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
          bandEnergy (F χ.conductor χ.primitiveCharacter) (radius P n q) := by
      apply sum_le_sum
      intro q hq
      haveI : NeZero q := ⟨(show 0 < q from (mem_Icc.mp (hQ hq)).1).ne'⟩
      exact (arcProfile_closed_numerators_le n q F).trans
        (mul_le_mul_of_nonneg_left (reduced_band_le n q F hF) (by norm_num))
    _ ≤ 2 * ∑ q ∈ Q, ∑ χ : DirichletCharacter ℂ q, ((χ.conductor : ℝ)/q.totient) *
          bandEnergy (F χ.conductor χ.primitiveCharacter) (radius P n χ.conductor) := by
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      haveI : NeZero q := ⟨(show 0 < q from (mem_Icc.mp (hQ hq)).1).ne'⟩
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro χ _
      have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hrR : 0 < (χ.conductor : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero)
      have hrq : (χ.conductor : ℝ) ≤ q := by
        exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
      have hrad : radius P n q ≤ radius P n χ.conductor :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg P) (mul_pos hrR hnR)
          (mul_le_mul_of_nonneg_right hrq hnR.le)
      exact mul_le_mul_of_nonneg_left
        (bandEnergy_mono _ (hF χ.conductor χ.primitiveCharacter)
          (by unfold radius; positivity) hrad) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact weighted_moduli_energy_le P Q hQ
        (fun r ψ => bandEnergy (F r ψ) (radius P n r))
        (fun r ψ => bandEnergy_nonneg _ (by unfold radius; positivity))
        (fun q r => (r : ℝ)/q.totient) (modulusCost P) hweight


theorem subarc_energy_le_primitive_blocks (n : ℕ) (hn : 0 < n) (Q : Finset ℕ)
    (mask : ℕ → ℕ → Set ℝ) (hmask : ∀ q a, MeasurableSet (mask q a))
    (hRadius : ∀ q ∈ Q, ∀ a t, t ∈ mask q a →
      |t - (a : ℝ) / q| ≤ radius (PacketCanonicalDiscrepancy.cutoff n) n q)
    (hQ : Q ⊆ Icc 1 (PacketCanonicalDiscrepancy.cutoff n)) (keep : ℕ → ℂ → Prop) :
    subarcProfileEnergy Q mask (fun q a => arcPart n q a keep) ≤
      2 * modulusCost (PacketCanonicalDiscrepancy.cutoff n) * ((prefixBlocks (n-2)).length : ℝ) *
        ∑ i : Fin (prefixBlocks (n-2)).length, primitiveBlockBudget n (prefixBlock n i) keep := by
  let L := (prefixBlocks (n-2)).length
  let S : Finset (Σ _ : ℕ, ℕ) := Q.sigma fun q => (range (q+1)).filter (fun a => a.Coprime q)
  let f (i : Fin L) (a : Σ _ : ℕ, ℕ) (t : ℝ) :=
    arcProfile n a.1 a.2 (blockProfile (prefixBlock n i) keep) (t - (a.2 : ℝ)/a.1)
  have hf (i : Fin L) (a : Σ _ : ℕ, ℕ) : Continuous (f i a) :=
    (arcProfile_continuous n a.1 a.2 _ (continuous_blockProfile (prefixBlock_mem n i) keep)).comp
      (continuous_id.sub continuous_const)
  have he (a : Σ _ : ℕ, ℕ) (t : ℝ) :
      (∑ i : Fin L, f i a t) = arcPart n a.1 a.2 keep (t - (a.2 : ℝ)/a.1) :=
    (arcPart_eq_prefixBlocks n a.1 a.2 keep _).symm
  have h := PacketFiniteModeEnergy.square_sum_integral_le (univ : Finset (Fin L)) S
    (fun a => mask a.1 a.2) f (fun a => hmask a.1 a.2) hf
  simp only [he, S, sum_sigma, card_univ, Fintype.card_fin] at h
  calc
    _ ≤ (L : ℝ) * ∑ i : Fin L,
        subarcProfileEnergy Q mask (fun q a => arcProfile n q a (blockProfile (prefixBlock n i) keep)) := h
    _ ≤ (L : ℝ) * ∑ i : Fin L,
        (2 * modulusCost (PacketCanonicalDiscrepancy.cutoff n)) * primitiveBlockBudget n (prefixBlock n i) keep := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro i _
      exact subarc_primitive_energy_le n hn Q mask hmask hRadius hQ _ (continuous_blockProfile (prefixBlock_mem n i) keep)
    _ = _ := by rw [← mul_sum]; ring

open PacketLargeOddResidual (binaryLog_le_log_scale log_add_two_le_log_scale)

private theorem cutoff_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ PacketCanonicalDiscrepancy.cutoff n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hPow : (1 : ℝ) ≤ (n : ℝ)^(2/7 : ℝ) :=
    Real.one_le_rpow hn₁ (by norm_num)
  exact Nat.le_floor (by simpa only [Nat.cast_one] using hPow)

private theorem modulusCost_cutoff_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ modulusCost (PacketCanonicalDiscrepancy.cutoff n) ∧ modulusCost (PacketCanonicalDiscrepancy.cutoff n) ≤ 4*(1+Real.log (n : ℝ))^2 := by
  have hP : PacketCanonicalDiscrepancy.cutoff n ≤ n := PacketPrincipal.poleCutoff_le n (by omega)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hPc : (1 : ℝ) ≤ PacketCanonicalDiscrepancy.cutoff n := by exact_mod_cast cutoff_pos_of_two_le hn
  have hPlog := Real.log_le_log (zero_lt_one.trans_le hPc) (by exact_mod_cast hP : (PacketCanonicalDiscrepancy.cutoff n : ℝ) ≤ n)
  have hP₂ : ((PacketCanonicalDiscrepancy.cutoff n + 2 : ℕ) : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hP 2
  have hP₂log := (Real.log_le_log (by positivity) hP₂).trans (log_add_two_le_log_scale hn)
  have hlog₀ := Real.log_nonneg hPc
  have hlog₂ : 0 ≤ Real.log ((PacketCanonicalDiscrepancy.cutoff n + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ PacketCanonicalDiscrepancy.cutoff n + 2 by omega))
  have hlogN := Real.log_nonneg hn₁
  unfold modulusCost
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (4*(1+Real.log (n : ℝ)))*(1+Real.log (n : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP₂log (by norm_num))
        (add_le_add le_rfl hPlog) (by positivity) (by positivity)
    _ = _ := by ring

theorem subarc_energy_le_of_block_budget {n : ℕ} (hn : 2 ≤ n) (Q : Finset ℕ)
    (mask : ℕ → ℕ → Set ℝ) (hmask : ∀ q a, MeasurableSet (mask q a))
    (hRadius : ∀ q ∈ Q, ∀ a t, t ∈ mask q a →
      |t - (a : ℝ) / q| ≤ radius (PacketCanonicalDiscrepancy.cutoff n) n q)
    (hQ : Q ⊆ Icc 1 (PacketCanonicalDiscrepancy.cutoff n)) (keep : ℕ → ℂ → Prop) {E : ℝ} (hE : 0 ≤ E)
    (hBlock : ∀ p ∈ prefixBlocks (n-2), primitiveBlockBudget n p keep ≤ E) :
    subarcProfileEnergy Q mask (fun q a => arcPart n q a keep) ≤
      (8/(Real.log 2)^2) * (1+Real.log (n : ℝ))^4 * E := by
  let L := (prefixBlocks (n-2)).length
  let U := 1+Real.log (n : ℝ)
  have hL : (L : ℝ) ≤ U / Real.log 2 := by
    have hNat : L ≤ Nat.log 2 (n+2) :=
      (PacketNearModeExpansion.prefixBlocks_length_le_log _).trans (Nat.log_mono_right (by omega))
    exact (show (L : ℝ) ≤ (Nat.log 2 (n+2) : ℝ) by exact_mod_cast hNat).trans
      (binaryLog_le_log_scale hn)
  have hsum : (∑ i : Fin L, primitiveBlockBudget n (prefixBlock n i) keep) ≤ (L : ℝ) * E := by
    calc
      _ ≤ ∑ _i : Fin L, E := sum_le_sum fun i _ => hBlock _ (prefixBlock_mem n i)
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨hMod₀, hMod⟩ := modulusCost_cutoff_bounds hn
  calc
    _ ≤ 2 * modulusCost (PacketCanonicalDiscrepancy.cutoff n) * (L : ℝ) *
        ∑ i : Fin L, primitiveBlockBudget n (prefixBlock n i) keep :=
      subarc_energy_le_primitive_blocks n (by omega) Q mask hmask hRadius hQ keep
    _ ≤ 2 * modulusCost (PacketCanonicalDiscrepancy.cutoff n) * (L : ℝ) * ((L : ℝ) * E) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * modulusCost (PacketCanonicalDiscrepancy.cutoff n) * (L : ℝ)^2 * E := by ring
    _ ≤ 2*(4*U^2)*(U/Real.log 2)^2*E := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hMod (by norm_num))
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2) (by positivity) (by positivity)) hE
    _ = _ := by dsimp only [U]; ring

theorem subarc_energy_eventually_le_of_block_budget
    (Q : ℕ → Finset ℕ) (hQ : ∀ n, Q n ⊆ Icc 1 (PacketCanonicalDiscrepancy.cutoff n))
    (mask : ℕ → ℕ → ℕ → Set ℝ) (hmask : ∀ n q a, MeasurableSet (mask n q a))
    (hRadius : ∀ n q, q ∈ Q n → ∀ a t, t ∈ mask n q a →
      |t - (a : ℝ) / q| ≤ radius (PacketCanonicalDiscrepancy.cutoff n) n q)
    (keep : ℕ → ℕ → ℂ → Prop) {C : ℝ} (hC : 0 ≤ C)
    (hBlock : ∀ᶠ n : ℕ in atTop, ∀ p ∈ prefixBlocks (n-2),
      primitiveBlockBudget n p (keep n) ≤ C * (n : ℝ) / (1+Real.log (n : ℝ))^7) :
    ∀ (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
      subarcProfileEnergy (Q n) (mask n) (fun q a => arcPart n q a (keep n)) ≤ ε*(n : ℝ)/(1+Real.log (n : ℝ))^2 := by
  intro ε hε
  let D : ℝ := 8/(Real.log 2)^2
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hThreshold := (tendsto_atTop.1 hLog) (D*C/ε)
  filter_upwards [hBlock, hThreshold, eventually_ge_atTop (2 : ℕ)] with n hblk ht hn
  let U := 1+Real.log (n : ℝ)
  have hU : 0 < U := by
    dsimp only [U]
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))]
  have hBound := subarc_energy_le_of_block_budget hn (Q n) (mask n) (hmask n) (hRadius n) (hQ n) (keep n)
    (show 0 ≤ C * (n : ℝ)/U^7 by positivity) hblk
  have hCoeff : D*C ≤ ε*U := by
    have hz : D*C/ε ≤ U := ht.trans (by dsimp only [U]; linarith)
    exact ((div_le_iff₀ hε).mp hz).trans_eq (mul_comm _ _)
  calc
    _ ≤ _ := hBound
    _ = (D*C) * (n : ℝ) / U^3 := by
      change D*U^4*(C*(n : ℝ)/U^7) = _
      rw [show 7 = 4+3 by decide, pow_add]
      field_simp
    _ ≤ (ε*U) * (n : ℝ) / U^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Nat.cast_nonneg _))
        (by positivity)
    _ = _ := by
      change (ε*U)*(n : ℝ)/U^3 = ε*(n : ℝ)/U^2
      field_simp [hU.ne']


theorem far_and_high_on_subarcs
    (Q : ℕ → Finset ℕ) (hQ : ∀ n, Q n ⊆ Icc 1 (PacketCanonicalDiscrepancy.cutoff n))
    (mask : ℕ → ℕ → ℕ → Set ℝ) (hmask : ∀ n q a, MeasurableSet (mask n q a))
    (hRadius : ∀ n q, q ∈ Q n → ∀ a t, t ∈ mask n q a →
      |t - (a : ℝ) / q| ≤ radius (PacketCanonicalDiscrepancy.cutoff n) n q)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      subarcProfileEnergy (Q n) (mask n)
        (fun q a => arcPart n q a (far n (PacketCanonicalDiscrepancy.cutoff n))) ≤
          e * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 ∧
      subarcProfileEnergy (Q n) (mask n)
        (fun q a => arcPart n q a (high n (PacketCanonicalDiscrepancy.cutoff n))) ≤
          e * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨Cfar, hCfar, hFar⟩ := PacketCanonicalGram.primitive_farBlockBudget_eventually_le
  obtain ⟨Chigh, hChigh, hHigh⟩ := PacketCanonicalHighMoment.primitive_highBudget_eventually_le
  exact (subarc_energy_eventually_le_of_block_budget Q hQ mask hmask hRadius
    (fun n => far n (PacketCanonicalDiscrepancy.cutoff n)) hCfar hFar e he).and
    (subarc_energy_eventually_le_of_block_budget Q hQ mask hmask hRadius
      (fun n => high n (PacketCanonicalDiscrepancy.cutoff n)) hChigh.le hHigh e he)

end CharacterTransfer

open PacketCorrectionPartition
open CharacterTransfer (subarcProfileEnergy)

def nearModel (n q a : ℕ) (t : ℝ) : ℂ :=
  let b := t - (a : ℝ) / q
  PacketNarrowContour.fullPole n q b - arcPart n q a (near n (PacketCanonicalDiscrepancy.cutoff n)) b

def correctedWaveEnergy (n : ℕ) (mask : ℕ → ℕ → Set ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
    ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (mask q a).indicator (fun u => ‖weightedSum n primeWeight u - nearModel n q a u‖ ^ 2) t

private theorem weightedSum_continuous (n : ℕ) (w : ℕ → ℝ) :
    Continuous (weightedSum n w) := by
  unfold weightedSum
  exact continuous_finsetSum _ (fun _ _ => by fun_prop)

private theorem prime_power_log_budget (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, 16 * (n : ℝ) ^ (4 / 7 : ℝ) * Real.log (n : ℝ) ^ 2 ≤
      e * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSaving := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (show (0 : ℝ) < 3 / 7 by norm_num)).bound (show 0 < e / 64 by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hCast.eventually hSaving] with n hn hLog hSaving
  let x : ℝ := n
  let L := Real.log x
  have hx : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 ≤ L := zero_le_one.trans hLog
  have hL : 0 < 1 + L := by linarith
  have hSaving' : L ^ 4 ≤ e / 64 * x ^ (3 / 7 : ℝ) := by
    change ‖L ^ (4 : ℝ)‖ ≤ e / 64 * ‖x ^ (3 / 7 : ℝ)‖ at hSaving
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] using hSaving
  apply (le_div_iff₀ (pow_pos hL 2)).2
  change 16 * x ^ (4 / 7 : ℝ) * L ^ 2 * (1 + L) ^ 2 ≤ e * x
  calc
    _ ≤ 16 * x ^ (4 / 7 : ℝ) * L ^ 2 * (2 * L) ^ 2 := by
      gcongr
      linarith
    _ = 64 * x ^ (4 / 7 : ℝ) * L ^ 4 := by ring
    _ ≤ 64 * x ^ (4 / 7 : ℝ) * (e / 64 * x ^ (3 / 7 : ℝ)) :=
      mul_le_mul_of_nonneg_left hSaving' (by positivity)
    _ = e * x := by
      rw [show 64 * x ^ (4 / 7 : ℝ) * (e / 64 * x ^ (3 / 7 : ℝ)) =
        e * (x ^ (4 / 7 : ℝ) * x ^ (3 / 7 : ℝ)) by ring, ← Real.rpow_add hx]
      norm_num

set_option maxHeartbeats 900000 in
theorem corrected_wave_eventually_small
    (mask : ℕ → ℕ → ℕ → Set ℝ) (hmask : ∀ n q a, MeasurableSet (mask n q a))
    (hRadius : ∀ n q, q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n) → ∀ a t, t ∈ mask n q a →
      |t - (a : ℝ) / q| ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) / ((q : ℝ) * n))
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      correctedWaveEnergy n (mask n) ≤ e * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  have hE : 0 < e / 16 := by positivity
  have hFarHigh := CharacterTransfer.far_and_high_on_subarcs
    (fun n => Icc 1 (PacketCanonicalDiscrepancy.cutoff n)) (fun _ => subset_rfl) mask hmask hRadius _ hE
  filter_upwards [eventually_ge_atTop (1 : ℕ), contour_discrepancy_eventually_small hE,
    prime_power_log_budget _ hE, hFarHigh] with n hn hDisc hPower hFarHigh
  let Q := Icc 1 (PacketCanonicalDiscrepancy.cutoff n)
  let A := Q.sigma fun q => (range (q + 1)).filter (fun a => a.Coprime q)
  let farAt (a : Σ _ : ℕ, ℕ) (t : ℝ) :=
    arcPart n a.1 a.2 (far n (PacketCanonicalDiscrepancy.cutoff n)) (t - (a.2 : ℝ) / a.1)
  let highAt (a : Σ _ : ℕ, ℕ) (t : ℝ) :=
    arcPart n a.1 a.2 (high n (PacketCanonicalDiscrepancy.cutoff n)) (t - (a.2 : ℝ) / a.1)
  let powerAt (t : ℝ) := weightedSum n primeWeight t -
    weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) t
  let f (i : Fin 4) (a : Σ _ : ℕ, ℕ) (t : ℝ) : ℂ :=
    ![discrepancy n a.1 a.2 t, powerAt t, -farAt a t, -highAt a t] i
  have hf (i : Fin 4) (a : Σ _ : ℕ, ℕ) : Continuous (f i a) := by
    have ht : Continuous (fun t : ℝ => t - (a.2 : ℝ) / a.1) := by fun_prop
    fin_cases i
    · exact continuous_discrepancy n a.1 a.2
    · exact (weightedSum_continuous n _).sub (weightedSum_continuous n _)
    · exact ((continuous_arcPart n a.1 a.2 _).comp ht).neg
    · exact ((continuous_arcPart n a.1 a.2 _).comp ht).neg
  have hSum (a : Σ _ : ℕ, ℕ) (t : ℝ) :
      (∑ i : Fin 4, f i a t) = weightedSum n primeWeight t - nearModel n a.1 a.2 t := by
    simp [Fin.sum_univ_succ, f, nearModel, powerAt, farAt, highAt]
    have heq := actual_prime_remainder_eq n a.1 a.2 t
    dsimp only at heq
    linear_combination -heq
  have hEnergy := PacketFiniteModeEnergy.square_sum_integral_le (univ : Finset (Fin 4)) A
    (fun a => mask n a.1 a.2) f (fun a => hmask n a.1 a.2) hf
  simp only [hSum, A, sum_sigma, card_univ, Fintype.card_fin, Nat.cast_ofNat] at hEnergy
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hEnergy
  simp [f, powerAt, farAt, highAt, norm_sub_rev (weightedSum n primeWeight _)
    (weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) _)] at hEnergy
  have hD := hDisc (mask n) (hmask n) (hRadius n)
  have hP := (prime_power_error_on_subarcs n hn (mask n) (hmask n) (hRadius n)).trans hPower
  have hFar := hFarHigh.1
  have hHigh := hFarHigh.2
  let powerEnergy : ℝ := ∫ t in (0 : ℝ)..1, ∑ q ∈ Q,
    ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (mask n q a).indicator (fun u =>
        ‖weightedSum n (ArithmeticFunction.vonMangoldt : ℕ → ℝ) u -
          weightedSum n primeWeight u‖ ^ 2) t
  change powerEnergy ≤ _ at hP
  change correctedWaveEnergy n (mask n) ≤ 4 * (subarcEnergy n (mask n) +
    (powerEnergy + (subarcProfileEnergy Q (mask n) (fun q a => arcPart n q a (far n (PacketCanonicalDiscrepancy.cutoff n))) +
      subarcProfileEnergy Q (mask n) (fun q a => arcPart n q a (high n (PacketCanonicalDiscrepancy.cutoff n)))))) at hEnergy
  change subarcProfileEnergy Q (mask n) (fun q a => arcPart n q a (far n (PacketCanonicalDiscrepancy.cutoff n))) ≤ _ at hFar
  change subarcProfileEnergy Q (mask n) (fun q a => arcPart n q a (high n (PacketCanonicalDiscrepancy.cutoff n))) ≤ _ at hHigh
  refine hEnergy.trans ?_
  linarith only [hD, hP, hFar, hHigh,
    show 16 * (e / 16 * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2) =
      e * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 by ring]

private theorem norm_square_sub_le (z w : ℂ) {η : ℝ} (hη : 0 < η) :
    ‖z ^ 2 - w ^ 2‖ ≤ η * ‖z‖ ^ 2 + (1 + η⁻¹) * ‖z - w‖ ^ 2 := by
  have hSum : ‖z + w‖ ≤ 2 * ‖z‖ + ‖z - w‖ := by
    rw [show z + w = 2 * z - (z - w) by ring]
    simpa only [norm_mul, Complex.norm_two] using norm_sub_le (2 * z) (z - w)
  have hYoung : 2 * ‖z‖ * ‖z - w‖ ≤ η * ‖z‖ ^ 2 + η⁻¹ * ‖z - w‖ ^ 2 := by
    apply (mul_le_mul_iff_right₀ hη).mp
    rw [mul_add, ← mul_assoc η η⁻¹, mul_inv_cancel₀ hη.ne', one_mul]
    nlinarith only [sq_nonneg (η * ‖z‖ - ‖z - w‖)]
  rw [sq_sub_sq, norm_mul, mul_comm ‖z + w‖ ‖z - w‖]
  calc
    _ ≤ ‖z - w‖ * (2 * ‖z‖ + ‖z - w‖) :=
      mul_le_mul_of_nonneg_left hSum (norm_nonneg _)
    _ ≤ _ := by nlinarith only [hYoung]

def primeSubarcEnergy (n : ℕ) (mask : ℕ → ℕ → Set ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
    ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (mask q a).indicator (fun u => ‖weightedSum n primeWeight u‖ ^ 2) t

def squareRemainder (n : ℕ) (mask : ℕ → ℕ → Set ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
    ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (mask q a).indicator (fun u => (weightedSum n primeWeight u ^ 2 -
        nearModel n q a u ^ 2) * W7.phase (-(n : ℝ) * u)) t

private theorem continuous_nearModel (n q a : ℕ) : Continuous (nearModel n q a) := by
  have hShift : Continuous (fun t : ℝ => t - (a : ℝ) / q) := by fun_prop
  unfold nearModel PacketNarrowContour.fullPole
  exact (((weightedSum_continuous n _).const_mul _).comp hShift).sub
    ((continuous_arcPart n q a _).comp hShift)

private theorem intervalIntegrable_arc_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (mask : ℕ → ℕ → Set ℝ) (hmask : ∀ q a, MeasurableSet (mask q a))
    (f : ℕ → ℕ → ℝ → E) (hf : ∀ q a, Continuous (f q a)) :
    IntervalIntegrable (fun t => ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (mask q a).indicator (f q a) t) volume (0 : ℝ) 1 := by
  simp_rw [← sum_fn]
  refine IntervalIntegrable.sum _ (fun q _ => IntervalIntegrable.sum _ (fun a _ => ?_))
  have h := (hf q a).intervalIntegrable (μ := volume) (0 : ℝ) 1
  exact ⟨h.1.indicator (hmask q a), h.2.indicator (hmask q a)⟩

set_option maxHeartbeats 600000 in
theorem square_remainder_bound (n : ℕ) (mask : ℕ → ℕ → Set ℝ)
    (hmask : ∀ q a, MeasurableSet (mask q a)) {η : ℝ} (hη : 0 < η) :
    ‖squareRemainder n mask‖ ≤ η * primeSubarcEnergy n mask +
      (1 + η⁻¹) * correctedWaveEnergy n mask := by
  let Q := Icc 1 (PacketCanonicalDiscrepancy.cutoff n)
  let A (q : ℕ) := (range (q + 1)).filter (fun a => a.Coprime q)
  let S := weightedSum n primeWeight
  let f (q a : ℕ) (t : ℝ) := (S t ^ 2 - nearModel n q a t ^ 2) * W7.phase (-(n : ℝ) * t)
  let g (_q _a : ℕ) (t : ℝ) := ‖S t‖ ^ 2
  let d (q a : ℕ) (t : ℝ) := ‖S t - nearModel n q a t‖ ^ 2
  let F (t : ℝ) := ∑ q ∈ Q, ∑ a ∈ A q, (mask q a).indicator (f q a) t
  let G (t : ℝ) := ∑ q ∈ Q, ∑ a ∈ A q, (mask q a).indicator (g q a) t
  let D (t : ℝ) := ∑ q ∈ Q, ∑ a ∈ A q, (mask q a).indicator (d q a) t
  have hS : Continuous S := weightedSum_continuous n _
  have hF : IntervalIntegrable F volume 0 1 :=
    intervalIntegrable_arc_sum n mask hmask f (by
      intro q a
      have hPhase : Continuous (fun t => W7.phase (-(n : ℝ) * t)) := by
        unfold W7.phase
        fun_prop
      exact ((hS.pow 2).sub ((continuous_nearModel n q a).pow 2)).mul hPhase)
  have hG : IntervalIntegrable G volume 0 1 :=
    intervalIntegrable_arc_sum n mask hmask g (fun _ _ => hS.norm.pow 2)
  have hD : IntervalIntegrable D volume 0 1 :=
    intervalIntegrable_arc_sum n mask hmask d
      (fun q a => (hS.sub (continuous_nearModel n q a)).norm.pow 2)
  have hPoint (t : ℝ) : ‖F t‖ ≤ η * G t + (1 + η⁻¹) * D t := by
    calc
      _ ≤ ∑ q ∈ Q, ∑ a ∈ A q, ‖(mask q a).indicator (f q a) t‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum (fun q _ => norm_sum_le _ _))
      _ ≤ ∑ q ∈ Q, ∑ a ∈ A q,
            ((mask q a).indicator (fun u => η * g q a u + (1 + η⁻¹) * d q a u) t) := by
        refine sum_le_sum (fun q _ => sum_le_sum (fun a _ => ?_))
        by_cases h : t ∈ mask q a
        · simp only [Set.indicator_of_mem h, f, norm_mul, W7.phase,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact norm_square_sub_le (S t) (nearModel n q a t) hη
        · simp only [Set.indicator_of_notMem h, norm_zero, le_refl]
      _ = _ := by
        simp only [Set.indicator_add, Set.indicator_const_mul, sum_add_distrib,
          ← Finset.mul_sum, G, D]
  calc
    ‖squareRemainder n mask‖ ≤ ∫ t in (0 : ℝ)..1, ‖F t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (η * G t + (1 + η⁻¹) * D t) :=
      intervalIntegral.integral_mono_on zero_le_one hF.norm
        ((hG.const_mul _).add (hD.const_mul _)) (fun t _ => hPoint t)
    _ = _ := by
      rw [intervalIntegral.integral_add (hG.const_mul _) (hD.const_mul _)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl

private theorem prime_full_energy_bound (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, ‖weightedSum n primeWeight t‖ ^ 2) ≤
      2 * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
  have hParseval := Qd.parseval (n + 1) (fun k => (primeWeight k : ℂ))
  change (∫ t in (0 : ℝ)..1, ‖weightedSum n primeWeight t‖ ^ 2) =
    ∑ k ∈ range (n + 1), ‖(primeWeight k : ℂ)‖ ^ 2 at hParseval
  rw [hParseval]
  have hLog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  calc
    _ ≤ ∑ _k ∈ range (n + 1), (1 + Real.log (n : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro k hk
      by_cases hPrime : k.Prime
      · have hPos : (0 : ℝ) < k := by exact_mod_cast hPrime.pos
        have hkN : (k : ℝ) ≤ n := by
          exact_mod_cast (show k ≤ n by simpa using Nat.lt_succ_iff.mp (mem_range.mp hk))
        have hLogK : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
        simp only [primeWeight, ite_eq_left hPrime, Complex.norm_real, Real.norm_of_nonneg hLogK]
        exact pow_le_pow_left₀ hLogK ((Real.log_le_log hPos hkN).trans (by linarith)) 2
      · simpa [primeWeight, hPrime] using sq_nonneg (1 + Real.log (n : ℝ))
    _ = ((n : ℝ) + 1) * (1 + Real.log (n : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

namespace FrozenArcs

def narrowLevel (n : ℕ) : ℕ := Nat.log 2 (n + 2) ^ 2

def innerWidth (n : ℕ) : ℝ := (narrowLevel n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)

def lowerEnd (n : ℕ) : ℕ := min ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ (narrowLevel n ^ 2)

def upperStart (n : ℕ) : ℕ := ⌈innerWidth n * (1 + Real.log (n : ℝ)) ^ 3⌉₊

def arc (n q a : ℕ) : Set ℝ :=
  {t : ℝ | |t - (a : ℝ) / q| ≤ innerWidth n / ((q : ℝ) * n)} ∩ Set.Ioc 0 1

def selectedArc (n q a : ℕ) : Set ℝ :=
  if q ∈ Ioc (lowerEnd n) (upperStart n) then arc n q a else ∅

private def admissibleArc (n q a : ℕ) : Set ℝ :=
  if innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) then selectedArc n q a else ∅

theorem measurable_selectedArc (n q a : ℕ) : MeasurableSet (selectedArc n q a) := by
  unfold selectedArc
  split
  · exact (measurableSet_le (by fun_prop) measurable_const).inter measurableSet_Ioc
  · exact MeasurableSet.empty

private theorem admissible_arc_radius (n q : ℕ) (_ : q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n))
    (a : ℕ) (t : ℝ) (ht : t ∈ admissibleArc n q a) :
    |t - (a : ℝ) / q| ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) / ((q : ℝ) * n) := by
  unfold admissibleArc selectedArc at ht
  split at ht
  next hwidth =>
    split at ht
    · exact ht.1.trans (div_le_div_of_nonneg_right hwidth (by positivity))
    · exact (Set.notMem_empty t ht).elim
  next => exact (Set.notMem_empty t ht).elim

theorem eventually_upper_le_contour_cutoff :
    ∀ᶠ n : ℕ in atTop, upperStart n ≤ PacketCanonicalDiscrepancy.cutoff n := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSaving := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (show (0 : ℝ) < 5 / 42 by norm_num)).bound
      (show 0 < Real.log 2 ^ 2 / 64 by positivity)
  have hRoot := (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 7 by norm_num)).comp hCast
  filter_upwards [eventually_ge_atTop (2 : ℕ), hCast.eventually hSaving,
    hCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hRoot.eventually_ge_atTop 2] with n hn hSaving hLog hRoot
  let x : ℝ := n
  let L := Real.log x
  let v := x ^ (1 / 6 : ℝ)
  have hx : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 ≤ L := zero_le_one.trans hLog
  have hSmall : L ^ 5 ≤ Real.log 2 ^ 2 / 64 * x ^ (5 / 42 : ℝ) := by
    change ‖L ^ (5 : ℝ)‖ ≤ Real.log 2 ^ 2 / 64 * ‖x ^ (5 / 42 : ℝ)‖ at hSaving
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] using hSaving
  have hLogNat := PacketLargeOddResidual.binaryLog_le_log_scale hn
  have hNat : (Nat.log 2 (n + 2) : ℝ) ≤ (2 * L) / Real.log 2 :=
    hLogNat.trans (div_le_div_of_nonneg_right (by linarith) hLog2.le)
  have hNarrow : (narrowLevel n : ℝ) ≤ (2 * L / Real.log 2) ^ 2 := by
    unfold narrowLevel
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNat 2
  have hFloor := Nat.lt_floor_add_one (x ^ (2 / 7 : ℝ))
  apply Nat.ceil_le.mpr
  change (narrowLevel n : ℝ) * v * (1 + L) ^ 3 ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ)
  calc
    _ ≤ (2 * L / Real.log 2) ^ 2 * v * (2 * L) ^ 3 := by
      gcongr
      linarith
    _ = 32 / Real.log 2 ^ 2 * L ^ 5 * v := by field_simp; ring
    _ ≤ 32 / Real.log 2 ^ 2 * (Real.log 2 ^ 2 / 64 * x ^ (5 / 42 : ℝ)) * v := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSmall (by positivity)) (by positivity)
    _ = x ^ (2 / 7 : ℝ) / 2 := by
      dsimp only [v]
      rw [show 32 / Real.log 2 ^ 2 * (Real.log 2 ^ 2 / 64 * x ^ (5 / 42 : ℝ)) *
        x ^ (1 / 6 : ℝ) = (x ^ (5 / 42 : ℝ) * x ^ (1 / 6 : ℝ)) / 2 by
          field_simp; ring, ← Real.rpow_add hx]
      norm_num
    _ ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) := by
      change x ^ (2 / 7 : ℝ) / 2 ≤ (⌊x ^ (2 / 7 : ℝ)⌋₊ : ℝ)
      change (2 : ℝ) ≤ x ^ (2 / 7 : ℝ) at hRoot
      linarith only [hRoot, hFloor]

theorem corrected_wave_on_frozen_arcs (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      correctedWaveEnergy n (selectedArc n) ≤ e * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  have hMask (n q a : ℕ) : MeasurableSet (admissibleArc n q a) := by
    unfold admissibleArc
    split
    · exact measurable_selectedArc n q a
    · exact MeasurableSet.empty
  filter_upwards [corrected_wave_eventually_small admissibleArc hMask admissible_arc_radius e he,
    inner_width_le_contour_cutoff] with n hBound hWidth
  have hW : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) := hWidth
  have hEq : admissibleArc n = selectedArc n := by
    funext q a
    exact if_pos hW
  simpa only [hEq] using hBound

-- Rational spacing as in GoldbachWideArcs.reduced_centers_eq_of_common_point.
private theorem reduced_centers_eq_of_common_point {n H B q r a b : ℕ} {t : ℝ}
    (hn : 2 * H * B < n) (hq : 1 ≤ q) (hr : 1 ≤ r) (hqB : q ≤ B) (hrB : r ≤ B)
    (hca : a.Coprime q) (hcb : b.Coprime r)
    (ha : |t - (a : ℝ)/q| ≤ (H : ℝ)/((q : ℝ)*n))
    (hb : |t - (b : ℝ)/r| ≤ (H : ℝ)/((r : ℝ)*n)) : q = r ∧ a = b := by
  exact SqrtArcModelProof29fa.GoldbachWideArcs.reduced_centers_eq_of_common_point
    hn hq hr hqB hrB hca hcb ha hb

private def frozenIndices (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 (PacketCanonicalDiscrepancy.cutoff n)).sigma fun q => (range (q + 1)).filter (fun a => a.Coprime q)

private theorem eventually_separation :
    ∀ᶠ n : ℕ in atTop, 2 * PacketCanonicalDiscrepancy.cutoff n * PacketCanonicalDiscrepancy.cutoff n < n := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 7 by norm_num)).comp hCast
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPow.eventually_gt_atTop 2] with n hn hPow
  let x : ℝ := n
  have hx : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast (show 0 < n by omega)
  change 2 < x ^ (3 / 7 : ℝ) at hPow
  have hP : (PacketCanonicalDiscrepancy.cutoff n : ℝ) ≤ x ^ (2 / 7 : ℝ) := Nat.floor_le (by positivity)
  have h : 2 * (PacketCanonicalDiscrepancy.cutoff n : ℝ) * PacketCanonicalDiscrepancy.cutoff n < x := by
    calc
      _ ≤ 2 * (x ^ (2 / 7 : ℝ)) ^ 2 := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2)
            (by norm_num : (0 : ℝ) ≤ 2)
      _ = 2 * x ^ (4 / 7 : ℝ) := by
        rw [← Real.rpow_mul_natCast hx.le]
        norm_num
      _ < x ^ (3 / 7 : ℝ) * x ^ (4 / 7 : ℝ) :=
        mul_lt_mul_of_pos_right hPow (Real.rpow_pos_of_pos hx _)
      _ = x := by rw [← Real.rpow_add hx]; norm_num
  exact_mod_cast (show 2 * (PacketCanonicalDiscrepancy.cutoff n : ℝ) * PacketCanonicalDiscrepancy.cutoff n < (n : ℝ) from h)

private theorem selected_arc_unique {n : ℕ}
    (hSep : 2 * PacketCanonicalDiscrepancy.cutoff n * PacketCanonicalDiscrepancy.cutoff n < n)
    (hWidth : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ))
    {i j : Σ _ : ℕ, ℕ} (hi : i ∈ frozenIndices n) (hj : j ∈ frozenIndices n)
    {t : ℝ} (hti : t ∈ selectedArc n i.1 i.2) (htj : t ∈ selectedArc n j.1 j.2) :
    i = j := by
  obtain ⟨hiQ, hiA⟩ := mem_sigma.mp hi
  obtain ⟨hjQ, hjA⟩ := mem_sigma.mp hj
  have hI : t ∈ arc n i.1 i.2 := by
    unfold selectedArc at hti
    split at hti
    · exact hti
    · exact (Set.notMem_empty t hti).elim
  have hJ : t ∈ arc n j.1 j.2 := by
    unfold selectedArc at htj
    split at htj
    · exact htj
    · exact (Set.notMem_empty t htj).elim
  have hI' := hI.1.trans (div_le_div_of_nonneg_right hWidth (by positivity : 0 ≤ (i.1 : ℝ) * n))
  have hJ' := hJ.1.trans (div_le_div_of_nonneg_right hWidth (by positivity : 0 ≤ (j.1 : ℝ) * n))
  obtain ⟨hQ, hA⟩ := reduced_centers_eq_of_common_point hSep
    (mem_Icc.mp hiQ).1 (mem_Icc.mp hjQ).1 (mem_Icc.mp hiQ).2 (mem_Icc.mp hjQ).2
    (mem_filter.mp hiA).2 (mem_filter.mp hjA).2 hI' hJ'
  cases i
  cases j
  simp_all

private theorem prime_energy_bound_on_frozen_arcs {n : ℕ} (hn : 1 ≤ n)
    (hSep : 2 * PacketCanonicalDiscrepancy.cutoff n * PacketCanonicalDiscrepancy.cutoff n < n)
    (hWidth : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ)) :
    primeSubarcEnergy n (selectedArc n) ≤ 2 * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
  let g (t : ℝ) := ‖weightedSum n primeWeight t‖ ^ 2
  have hg : Continuous g := (weightedSum_continuous n _).norm.pow 2
  refine (intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_arc_sum n (selectedArc n) (measurable_selectedArc n)
      (fun _ _ => g) (fun _ _ => hg)) (hg.intervalIntegrable 0 1) ?_).trans
      (prime_full_energy_bound n hn)
  intro t _
  change (∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
    (selectedArc n q a).indicator g t) ≤ g t
  rw [show (∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (selectedArc n q a).indicator g t) =
      ∑ i ∈ frozenIndices n, (selectedArc n i.1 i.2).indicator g t by simp only [frozenIndices, sum_sigma] ]
  by_cases h : ∃ i ∈ frozenIndices n, t ∈ selectedArc n i.1 i.2
  · obtain ⟨i, hi, ht⟩ := h
    rw [sum_eq_single_of_mem i hi (fun j hj hji => Set.indicator_of_notMem (fun hjt =>
      hji (selected_arc_unique hSep hWidth hj hi hjt ht)) _), Set.indicator_of_mem ht]
  · rw [sum_eq_zero (fun i hi => Set.indicator_of_notMem (fun ht => h ⟨i, hi, ht⟩) _)]
    exact sq_nonneg _

theorem square_remainder_negligible (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ‖squareRemainder n (selectedArc n)‖ ≤ e * (n : ℝ) := by
  let c := e / 4
  let b := e / (2 * (1 + c⁻¹))
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_separation,
    inner_width_le_contour_cutoff, corrected_wave_on_frozen_arcs b hb] with n hn hSep hWidth hB
  let U := 1 + Real.log (n : ℝ)
  have hU : 1 ≤ U := by dsimp [U]; linarith [Real.log_natCast_nonneg n]
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  let η := c / U ^ 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hA := prime_energy_bound_on_frozen_arcs hn hSep hWidth
  have hBudget1 : η * (2 * (n : ℝ) * U ^ 2) = e * (n : ℝ) / 2 := by
    dsimp only [η, c]
    field_simp [hU0.ne'] <;> ring
  have hBudget2 : (1 + η⁻¹) * (b * (n : ℝ) / U ^ 2) ≤ e * (n : ℝ) / 2 := by
    have hηInv : η⁻¹ = U ^ 2 * c⁻¹ := by simp [η, div_eq_mul_inv, mul_comm]
    have hU2 : 1 ≤ U ^ 2 := by nlinarith
    calc
      _ = (1 / U ^ 2 + c⁻¹) * (b * (n : ℝ)) := by
        rw [hηInv]
        field_simp [hU0.ne'] <;> ring
      _ ≤ (1 + c⁻¹) * (b * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact add_le_add ((div_le_one (sq_pos_of_pos hU0)).mpr hU2) le_rfl
      _ = e * (n : ℝ) / 2 := by
        dsimp only [b]
        have hden : (1 + c⁻¹ : ℝ) ≠ 0 := ne_of_gt (by positivity)
        field_simp [hden] <;> ring
  calc
    _ ≤ η * primeSubarcEnergy n (selectedArc n) +
        (1 + η⁻¹) * correctedWaveEnergy n (selectedArc n) :=
      square_remainder_bound n _ (measurable_selectedArc n) hη
    _ ≤ η * (2 * (n : ℝ) * U ^ 2) + (1 + η⁻¹) * (b * (n : ℝ) / U ^ 2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hA hη.le)
        (mul_le_mul_of_nonneg_left hB (by positivity))
    _ ≤ e * (n : ℝ) := by linarith only [hBudget1, hBudget2]

def frozenBand (n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, lowerEnd n < q ∧ q ≤ upperStart n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ innerWidth n / ((q : ℝ) * n)}

def actualIntegrand (n : ℕ) (t : ℝ) : ℂ :=
  weightedSum n primeWeight t ^ 2 * W7.phase (-(n : ℝ) * t)

def frozenActual (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (frozenBand n).indicator (actualIntegrand n) t

def poleIntegrand (n q a : ℕ) (t : ℝ) : ℂ :=
  PacketNarrowContour.fullPole n q (t - (a : ℝ) / q) ^ 2 * W7.phase (-(n : ℝ) * t)

def frozenPrincipal (n : ℕ) : ℂ :=
  ∑ q ∈ Ioc (lowerEnd n) (upperStart n),
    ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      ∫ t in (0 : ℝ)..1, (arc n q a).indicator (poleIntegrand n q a) t

private def nearIntegrand (n q a : ℕ) (u : ℝ) : ℂ :=
  nearModel n q a u ^ 2 * W7.phase (-(n : ℝ) * u) - poleIntegrand n q a u

def signedNearDifference (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
    ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (selectedArc n q a).indicator (nearIntegrand n q a) t

private theorem frozenBand_iff_member_arc {n : ℕ}
    (hUpper : upperStart n ≤ PacketCanonicalDiscrepancy.cutoff n) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    t ∈ frozenBand n ↔ ∃ i ∈ frozenIndices n, t ∈ selectedArc n i.1 i.2 := by
  constructor
  · rintro ⟨q, a, hqL, hqU, ha, hcop, hr⟩
    refine ⟨⟨q, a⟩, ?_, ?_⟩
    · apply mem_sigma.mpr
      change q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n) ∧ a ∈ (range (q + 1)).filter (fun a => a.Coprime q)
      exact ⟨mem_Icc.mpr ⟨by omega, hqU.trans hUpper⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega), hcop⟩⟩
    · change t ∈ selectedArc n q a
      unfold selectedArc
      rw [ite_eq_left (mem_Ioc.mpr ⟨hqL, hqU⟩)]
      exact ⟨hr, ht⟩
  · rintro ⟨i, hi, hti⟩
    obtain ⟨_, ha⟩ := mem_sigma.mp hi
    obtain ⟨ha, hc⟩ := mem_filter.mp ha
    unfold selectedArc at hti
    split at hti
    next hq =>
      obtain ⟨hL, hR⟩ := mem_Ioc.mp hq
      exact ⟨i.1, i.2, hL, hR, Nat.le_of_lt_succ (mem_range.mp ha), hc, hti.1⟩
    next => exact (Set.notMem_empty t hti).elim

private theorem actual_eq_arc_sum {n : ℕ}
    (hSep : 2 * PacketCanonicalDiscrepancy.cutoff n * PacketCanonicalDiscrepancy.cutoff n < n)
    (hWidth : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ))
    (hUpper : upperStart n ≤ PacketCanonicalDiscrepancy.cutoff n) :
    frozenActual n = ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (selectedArc n q a).indicator (actualIntegrand n) t := by
  unfold frozenActual
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  rw [show (∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (selectedArc n q a).indicator (actualIntegrand n) t) =
      ∑ i ∈ frozenIndices n, (selectedArc n i.1 i.2).indicator (actualIntegrand n) t by
        simp only [frozenIndices, sum_sigma] ]
  by_cases h : t ∈ frozenBand n
  · obtain ⟨i, hi, hti⟩ := (frozenBand_iff_member_arc hUpper ht).mp h
    rw [sum_eq_single_of_mem i hi (fun j hj hji => Set.indicator_of_notMem (fun htj =>
      hji (selected_arc_unique hSep hWidth hj hi htj hti)) _),
      Set.indicator_of_mem hti, Set.indicator_of_mem h]
  · have h' := mt (frozenBand_iff_member_arc hUpper ht).mpr h
    rw [sum_eq_zero (fun i hi => Set.indicator_of_notMem (fun hti => h' ⟨i, hi, hti⟩) _),
      Set.indicator_of_notMem h]

private theorem continuous_poleIntegrand (n q a : ℕ) : Continuous (poleIntegrand n q a) := by
  have hb : Continuous (fun t : ℝ => t - (a : ℝ) / q) := by fun_prop
  have hp : Continuous (fun t => W7.phase (-(n : ℝ) * t)) := by
    unfold W7.phase
    fun_prop
  unfold poleIntegrand PacketNarrowContour.fullPole
  exact ((((weightedSum_continuous n _).const_mul _).comp hb).pow 2).mul hp

private theorem arc_sum_eq_selected_integral {n : ℕ}
    (hUpper : upperStart n ≤ PacketCanonicalDiscrepancy.cutoff n)
    (g : ℕ → ℕ → ℝ → ℂ) (hg : ∀ q a, Continuous (g q a)) :
    (∑ q ∈ Ioc (lowerEnd n) (upperStart n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in (0 : ℝ)..1, (arc n q a).indicator (g q a) t) =
      ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (selectedArc n q a).indicator (g q a) t := by
  let Q := Icc 1 (PacketCanonicalDiscrepancy.cutoff n)
  let A (q : ℕ) := (range (q + 1)).filter (fun a => a.Coprime q)
  let f (q a : ℕ) := (selectedArc n q a).indicator (g q a)
  have hf (q a : ℕ) : IntervalIntegrable (f q a) volume 0 1 := by
    have hi := (hg q a).intervalIntegrable (μ := volume) 0 1
    exact ⟨hi.1.indicator (measurable_selectedArc _ _ _), hi.2.indicator (measurable_selectedArc _ _ _)⟩
  have hInner (q : ℕ) : (∫ t in (0 : ℝ)..1, ∑ a ∈ A q, f q a t) =
      ∑ a ∈ A q, ∫ t in (0 : ℝ)..1, f q a t :=
    intervalIntegral.integral_finsetSum (fun a _ => hf q a)
  have hOuter (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ A q, f q a t) volume 0 1 := by
    simpa only [sum_fn] using IntervalIntegrable.sum (A q) (fun a _ => hf q a)
  change _ = ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ A q, f q a t
  rw [intervalIntegral.integral_finsetSum (fun q _ => hOuter q)]
  simp_rw [hInner]
  calc
    _ = ∑ q ∈ Ioc (lowerEnd n) (upperStart n), ∑ a ∈ A q, ∫ t in (0 : ℝ)..1, f q a t := by
      refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
      simp only [f, selectedArc, ite_eq_left hq]
    _ = _ := by
      apply sum_subset
      · intro q hq
        obtain ⟨hqL, hqU⟩ := mem_Ioc.mp hq
        exact mem_Icc.mpr ⟨by omega, hqU.trans hUpper⟩
      · intro q _ hq
        simp only [f, selectedArc, ite_eq_right hq]
        simp

private theorem principal_eq_arc_sum {n : ℕ}
    (hUpper : upperStart n ≤ PacketCanonicalDiscrepancy.cutoff n) :
    frozenPrincipal n = ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (selectedArc n q a).indicator (poleIntegrand n q a) t := by
  exact arc_sum_eq_selected_integral hUpper (poleIntegrand n) (continuous_poleIntegrand n)

set_option maxHeartbeats 750000 in
theorem frozen_difference_decomposition :
    ∀ᶠ n : ℕ in atTop, frozenActual n - frozenPrincipal n =
      squareRemainder n (selectedArc n) + signedNearDifference n := by
  filter_upwards [eventually_separation, inner_width_le_contour_cutoff,
    eventually_upper_le_contour_cutoff] with n hSep hWidth hUpper
  let sumArcs (f : ℕ → ℕ → ℝ → ℂ) (t : ℝ) :=
    ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (selectedArc n q a).indicator (f q a) t
  let A (_q _a : ℕ) := actualIntegrand n
  let M (q a : ℕ) (t : ℝ) := nearModel n q a t ^ 2 * W7.phase (-(n : ℝ) * t)
  let P := poleIntegrand n
  have phaseContinuous : Continuous (fun t => W7.phase (-(n : ℝ) * t)) := by
    unfold W7.phase
    fun_prop
  have hA : IntervalIntegrable (sumArcs A) volume 0 1 :=
    intervalIntegrable_arc_sum n (selectedArc n) (measurable_selectedArc n) A
      (fun _ _ => ((weightedSum_continuous n _).pow 2).mul phaseContinuous)
  have hM : IntervalIntegrable (sumArcs M) volume 0 1 :=
    intervalIntegrable_arc_sum n (selectedArc n) (measurable_selectedArc n) M
      (fun q a => ((continuous_nearModel n q a).pow 2).mul phaseContinuous)
  have hP : IntervalIntegrable (sumArcs P) volume 0 1 :=
    intervalIntegrable_arc_sum n (selectedArc n) (measurable_selectedArc n) P
      (continuous_poleIntegrand n)
  have hSub (f g : ℕ → ℕ → ℝ → ℂ) (t : ℝ) :
      sumArcs (fun q a u => f q a u - g q a u) t = sumArcs f t - sumArcs g t := by
    simp only [sumArcs, Set.indicator_sub, sum_sub_distrib]
  have hActual : frozenActual n = ∫ t in (0 : ℝ)..1, sumArcs A t :=
    actual_eq_arc_sum hSep hWidth hUpper
  have hPrincipal : frozenPrincipal n = ∫ t in (0 : ℝ)..1, sumArcs P t :=
    principal_eq_arc_sum hUpper
  have hSquare : squareRemainder n (selectedArc n) =
      (∫ t in (0 : ℝ)..1, sumArcs A t) - (∫ t in (0 : ℝ)..1, sumArcs M t) := by
    rw [← intervalIntegral.integral_sub hA hM]
    simp_rw [← hSub A M]
    simp only [sumArcs, A, M, squareRemainder, actualIntegrand, sub_mul]
  have hNear : signedNearDifference n =
      (∫ t in (0 : ℝ)..1, sumArcs M t) - (∫ t in (0 : ℝ)..1, sumArcs P t) := by
    change (∫ t in (0 : ℝ)..1, sumArcs (fun q a u => M q a u - P q a u) t) = _
    simp_rw [hSub M P]
    exact intervalIntegral.integral_sub hM hP
  rw [hActual, hPrincipal, hSquare, hNear]
  ring

theorem frozen_near_approximation (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      ‖frozenActual n - frozenPrincipal n - signedNearDifference n‖ ≤ e * (n : ℝ) := by
  filter_upwards [frozen_difference_decomposition, square_remainder_negligible e he] with n hEq hBound
  rwa [hEq, add_sub_cancel_right]

end FrozenArcs

end GoldbachInteriorAudit

-- Append this fragment to GoldbachProofInteriorAudit.lean.
namespace GoldbachInteriorAudit.FrozenArcs

open Finset Filter MeasureTheory GoldbachTwistedMellin DeepThreeQuarters
open scoped Interval Topology Classical
open Asymptotics

def lowSelectedArc (n q a : ℕ) : Set ℝ :=
  if q ∈ Ioc (narrowLevel n) (lowerEnd n) then arc n q a else ∅

private def lowAdmissibleArc (n q a : ℕ) : Set ℝ :=
  if innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) then lowSelectedArc n q a else ∅

theorem measurable_lowSelectedArc (n q a : ℕ) : MeasurableSet (lowSelectedArc n q a) := by
  unfold lowSelectedArc
  split
  · exact (measurableSet_le (by fun_prop) measurable_const).inter measurableSet_Ioc
  · exact MeasurableSet.empty

private theorem low_admissible_arc_radius (n q : ℕ) (_ : q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n))
    (a : ℕ) (t : ℝ) (ht : t ∈ lowAdmissibleArc n q a) :
    |t - (a : ℝ) / q| ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) / ((q : ℝ) * n) := by
  unfold lowAdmissibleArc lowSelectedArc at ht
  split at ht
  next hwidth =>
    split at ht
    · exact ht.1.trans (div_le_div_of_nonneg_right hwidth (by positivity))
    · exact (Set.notMem_empty t ht).elim
  next => exact (Set.notMem_empty t ht).elim



private theorem eventually_lower_le_contour_cutoff :
    ∀ᶠ n : ℕ in atTop, lowerEnd n ≤ PacketCanonicalDiscrepancy.cutoff n := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hSmall := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (show (0 : ℝ) < 2 / 7 by norm_num)).bound
      (show 0 < Real.log 2 ^ 4 / 16 by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hCast.eventually hSmall,
    hCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)] with n hn hSmall hLog
  let x : ℝ := n
  change 1 ≤ Real.log x at hLog
  have hx : (1 : ℝ) ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hL0 := Real.log_nonneg hx
  have hNat := PacketLargeOddResidual.binaryLog_le_log_scale hn
  change (Nat.log 2 (n + 2) : ℝ) ≤ (1 + Real.log x) / Real.log 2 at hNat
  have hLogBound : (Nat.log 2 (n + 2) : ℝ) ≤ 2 * Real.log x / Real.log 2 :=
    hNat.trans (div_le_div_of_nonneg_right (by linarith only [hLog]) hLog2.le)
  have hSmall' : Real.log x ^ 4 ≤ Real.log 2 ^ 4 / 16 * x ^ (2 / 7 : ℝ) := by
    change ‖Real.log x ^ (4 : ℝ)‖ ≤ Real.log 2 ^ 4 / 16 * ‖x ^ (2 / 7 : ℝ)‖ at hSmall
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] using hSmall
  refine (min_le_right _ _).trans (Nat.le_floor ?_)
  change ((narrowLevel n ^ 2 : ℕ) : ℝ) ≤ x ^ (2 / 7 : ℝ)
  rw [narrowLevel, ← pow_mul, Nat.cast_pow]
  calc
    _ ≤ (2 * Real.log x / Real.log 2) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hLogBound 4
    _ = 16 / Real.log 2 ^ 4 * Real.log x ^ 4 := by field_simp; ring
    _ ≤ 16 / Real.log 2 ^ 4 * (Real.log 2 ^ 4 / 16 * x ^ (2 / 7 : ℝ)) :=
      mul_le_mul_of_nonneg_left hSmall' (by positivity)
    _ = _ := by field_simp


theorem corrected_wave_on_low_arcs (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      correctedWaveEnergy n (lowSelectedArc n) ≤ e * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 2 := by
  have hMask (n q a : ℕ) : MeasurableSet (lowAdmissibleArc n q a) := by
    unfold lowAdmissibleArc
    split
    · exact measurable_lowSelectedArc n q a
    · exact MeasurableSet.empty
  filter_upwards [corrected_wave_eventually_small lowAdmissibleArc hMask low_admissible_arc_radius e he,
    inner_width_le_contour_cutoff] with n hBound hWidth
  have hW : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) := hWidth
  have hEq : lowAdmissibleArc n = lowSelectedArc n := by
    funext q a
    exact ite_eq_left hW
  simpa only [hEq] using hBound


private theorem low_selected_arc_unique {n : ℕ}
    (hSep : 2 * PacketCanonicalDiscrepancy.cutoff n * PacketCanonicalDiscrepancy.cutoff n < n)
    (hWidth : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ))
    {i j : Σ _ : ℕ, ℕ} (hi : i ∈ frozenIndices n) (hj : j ∈ frozenIndices n)
    {t : ℝ} (hti : t ∈ lowSelectedArc n i.1 i.2) (htj : t ∈ lowSelectedArc n j.1 j.2) :
    i = j := by
  obtain ⟨hiQ, hiA⟩ := mem_sigma.mp hi
  obtain ⟨hjQ, hjA⟩ := mem_sigma.mp hj
  have hI : t ∈ arc n i.1 i.2 := by
    unfold lowSelectedArc at hti
    split at hti
    · exact hti
    · exact (Set.notMem_empty t hti).elim
  have hJ : t ∈ arc n j.1 j.2 := by
    unfold lowSelectedArc at htj
    split at htj
    · exact htj
    · exact (Set.notMem_empty t htj).elim
  have hI' := hI.1.trans (div_le_div_of_nonneg_right hWidth (by positivity : 0 ≤ (i.1 : ℝ) * n))
  have hJ' := hJ.1.trans (div_le_div_of_nonneg_right hWidth (by positivity : 0 ≤ (j.1 : ℝ) * n))
  obtain ⟨hQ, hA⟩ := reduced_centers_eq_of_common_point hSep
    (mem_Icc.mp hiQ).1 (mem_Icc.mp hjQ).1 (mem_Icc.mp hiQ).2 (mem_Icc.mp hjQ).2
    (mem_filter.mp hiA).2 (mem_filter.mp hjA).2 hI' hJ'
  cases i
  cases j
  simp_all

private theorem prime_energy_bound_on_low_arcs {n : ℕ} (hn : 1 ≤ n)
    (hSep : 2 * PacketCanonicalDiscrepancy.cutoff n * PacketCanonicalDiscrepancy.cutoff n < n)
    (hWidth : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ)) :
    primeSubarcEnergy n (lowSelectedArc n) ≤ 2 * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
  let g (t : ℝ) := ‖weightedSum n primeWeight t‖ ^ 2
  have hg : Continuous g := (weightedSum_continuous n _).norm.pow 2
  refine (intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_arc_sum n (lowSelectedArc n) (measurable_lowSelectedArc n)
      (fun _ _ => g) (fun _ _ => hg)) (hg.intervalIntegrable 0 1) ?_).trans
      (prime_full_energy_bound n hn)
  intro t _
  change (∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
    (lowSelectedArc n q a).indicator g t) ≤ g t
  rw [show (∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (lowSelectedArc n q a).indicator g t) =
      ∑ i ∈ frozenIndices n, (lowSelectedArc n i.1 i.2).indicator g t by simp only [frozenIndices, sum_sigma] ]
  by_cases h : ∃ i ∈ frozenIndices n, t ∈ lowSelectedArc n i.1 i.2
  · obtain ⟨i, hi, ht⟩ := h
    rw [sum_eq_single_of_mem i hi (fun j hj hji => Set.indicator_of_notMem (fun hjt =>
      hji (low_selected_arc_unique hSep hWidth hj hi hjt ht)) _), Set.indicator_of_mem ht]
  · rw [sum_eq_zero (fun i hi => Set.indicator_of_notMem (fun ht => h ⟨i, hi, ht⟩) _)]
    exact sq_nonneg _

theorem low_square_remainder_negligible (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ‖squareRemainder n (lowSelectedArc n)‖ ≤ e * (n : ℝ) := by
  let c := e / 4
  let b := e / (2 * (1 + c⁻¹))
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_separation,
    inner_width_le_contour_cutoff, corrected_wave_on_low_arcs b hb] with n hn hSep hWidth hB
  let U := 1 + Real.log (n : ℝ)
  have hU : 1 ≤ U := by dsimp [U]; linarith [Real.log_natCast_nonneg n]
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  let η := c / U ^ 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hA := prime_energy_bound_on_low_arcs hn hSep hWidth
  have hBudget1 : η * (2 * (n : ℝ) * U ^ 2) = e * (n : ℝ) / 2 := by
    dsimp only [η, c]
    field_simp [hU0.ne']; ring
  have hBudget2 : (1 + η⁻¹) * (b * (n : ℝ) / U ^ 2) ≤ e * (n : ℝ) / 2 := by
    have hηInv : η⁻¹ = U ^ 2 * c⁻¹ := by simp [η, div_eq_mul_inv, mul_comm]
    have hU2 : 1 ≤ U ^ 2 := by nlinarith
    calc
      _ = (1 / U ^ 2 + c⁻¹) * (b * (n : ℝ)) := by
        rw [hηInv]
        field_simp [hU0.ne']
      _ ≤ (1 + c⁻¹) * (b * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact add_le_add ((div_le_one (sq_pos_of_pos hU0)).mpr hU2) le_rfl
      _ = e * (n : ℝ) / 2 := by
        dsimp only [b]
        have hden : (1 + c⁻¹ : ℝ) ≠ 0 := ne_of_gt (by positivity)
        field_simp [hden]
  calc
    _ ≤ η * primeSubarcEnergy n (lowSelectedArc n) +
        (1 + η⁻¹) * correctedWaveEnergy n (lowSelectedArc n) :=
      square_remainder_bound n _ (measurable_lowSelectedArc n) hη
    _ ≤ η * (2 * (n : ℝ) * U ^ 2) + (1 + η⁻¹) * (b * (n : ℝ) / U ^ 2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hA hη.le)
        (mul_le_mul_of_nonneg_left hB (by positivity))
    _ ≤ e * (n : ℝ) := by linarith only [hBudget1, hBudget2]

def lowBand (n : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, narrowLevel n < q ∧ q ≤ lowerEnd n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ innerWidth n / ((q : ℝ) * n)}


def lowActual (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (lowBand n).indicator (actualIntegrand n) t


def lowPrincipal (n : ℕ) : ℂ :=
  ∑ q ∈ Ioc (narrowLevel n) (lowerEnd n),
    ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      ∫ t in (0 : ℝ)..1, (arc n q a).indicator (poleIntegrand n q a) t


private theorem lowBand_iff_member_arc {n : ℕ}
    (hUpper : lowerEnd n ≤ PacketCanonicalDiscrepancy.cutoff n) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    t ∈ lowBand n ↔ ∃ i ∈ frozenIndices n, t ∈ lowSelectedArc n i.1 i.2 := by
  constructor
  · rintro ⟨q, a, hqL, hqU, ha, hcop, hr⟩
    refine ⟨⟨q, a⟩, ?_, ?_⟩
    · apply mem_sigma.mpr
      change q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n) ∧ a ∈ (range (q + 1)).filter (fun a => a.Coprime q)
      exact ⟨mem_Icc.mpr ⟨by omega, hqU.trans hUpper⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega), hcop⟩⟩
    · change t ∈ lowSelectedArc n q a
      unfold lowSelectedArc
      rw [ite_eq_left (mem_Ioc.mpr ⟨hqL, hqU⟩)]
      exact ⟨hr, ht⟩
  · rintro ⟨i, hi, hti⟩
    obtain ⟨_, ha⟩ := mem_sigma.mp hi
    obtain ⟨ha, hc⟩ := mem_filter.mp ha
    unfold lowSelectedArc at hti
    split at hti
    next hq =>
      obtain ⟨hL, hR⟩ := mem_Ioc.mp hq
      exact ⟨i.1, i.2, hL, hR, Nat.le_of_lt_succ (mem_range.mp ha), hc, hti.1⟩
    next => exact (Set.notMem_empty t hti).elim

private theorem low_actual_eq_arc_sum {n : ℕ}
    (hSep : 2 * PacketCanonicalDiscrepancy.cutoff n * PacketCanonicalDiscrepancy.cutoff n < n)
    (hWidth : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ))
    (hUpper : lowerEnd n ≤ PacketCanonicalDiscrepancy.cutoff n) :
    lowActual n = ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (lowSelectedArc n q a).indicator (actualIntegrand n) t := by
  unfold lowActual
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  rw [show (∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      (lowSelectedArc n q a).indicator (actualIntegrand n) t) =
      ∑ i ∈ frozenIndices n, (lowSelectedArc n i.1 i.2).indicator (actualIntegrand n) t by
        simp only [frozenIndices, sum_sigma] ]
  by_cases h : t ∈ lowBand n
  · obtain ⟨i, hi, hti⟩ := (lowBand_iff_member_arc hUpper ht).mp h
    rw [sum_eq_single_of_mem i hi (fun j hj hji => Set.indicator_of_notMem (fun htj =>
      hji (low_selected_arc_unique hSep hWidth hj hi htj hti)) _),
      Set.indicator_of_mem hti, Set.indicator_of_mem h]
  · have h' := mt (lowBand_iff_member_arc hUpper ht).mpr h
    rw [sum_eq_zero (fun i hi => Set.indicator_of_notMem (fun hti => h' ⟨i, hi, hti⟩) _),
      Set.indicator_of_notMem h]


private theorem arc_sum_eq_low_integral {n : ℕ}
    (hUpper : lowerEnd n ≤ PacketCanonicalDiscrepancy.cutoff n)
    (g : ℕ → ℕ → ℝ → ℂ) (hg : ∀ q a, Continuous (g q a)) :
    (∑ q ∈ Ioc (narrowLevel n) (lowerEnd n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in (0 : ℝ)..1, (arc n q a).indicator (g q a) t) =
      ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (lowSelectedArc n q a).indicator (g q a) t := by
  let Q := Icc 1 (PacketCanonicalDiscrepancy.cutoff n)
  let A (q : ℕ) := (range (q + 1)).filter (fun a => a.Coprime q)
  let f (q a : ℕ) := (lowSelectedArc n q a).indicator (g q a)
  have hf (q a : ℕ) : IntervalIntegrable (f q a) volume 0 1 := by
    have hi := (hg q a).intervalIntegrable (μ := volume) 0 1
    exact ⟨hi.1.indicator (measurable_lowSelectedArc _ _ _), hi.2.indicator (measurable_lowSelectedArc _ _ _)⟩
  have hInner (q : ℕ) : (∫ t in (0 : ℝ)..1, ∑ a ∈ A q, f q a t) =
      ∑ a ∈ A q, ∫ t in (0 : ℝ)..1, f q a t :=
    intervalIntegral.integral_finsetSum (fun a _ => hf q a)
  have hOuter (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ A q, f q a t) volume 0 1 := by
    simpa only [sum_fn] using IntervalIntegrable.sum (A q) (fun a _ => hf q a)
  change _ = ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ A q, f q a t
  rw [intervalIntegral.integral_finsetSum (fun q _ => hOuter q)]
  simp_rw [hInner]
  calc
    _ = ∑ q ∈ Ioc (narrowLevel n) (lowerEnd n), ∑ a ∈ A q, ∫ t in (0 : ℝ)..1, f q a t := by
      refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
      simp only [f, lowSelectedArc, ite_eq_left hq]
    _ = _ := by
      apply sum_subset
      · intro q hq
        obtain ⟨hqL, hqU⟩ := mem_Ioc.mp hq
        exact mem_Icc.mpr ⟨by omega, hqU.trans hUpper⟩
      · intro q _ hq
        simp only [f, lowSelectedArc, ite_eq_right hq]
        simp

private theorem low_principal_eq_arc_sum {n : ℕ}
    (hUpper : lowerEnd n ≤ PacketCanonicalDiscrepancy.cutoff n) :
    lowPrincipal n = ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (lowSelectedArc n q a).indicator (poleIntegrand n q a) t := by
  exact arc_sum_eq_low_integral hUpper (poleIntegrand n) (continuous_poleIntegrand n)



private theorem low_near_eq_principal (n : ℕ)
    (hFree : PacketSmallOddResidual.noSmallNearZeros n 4) :
    ∀ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n), ∀ a t,
      (lowSelectedArc n q a).indicator
        (fun u => nearModel n q a u ^ 2 * W7.phase (-(n : ℝ) * u)) t =
      (lowSelectedArc n q a).indicator (poleIntegrand n q a) t := by
  intro q hq a t
  by_cases hLow : q ∈ Ioc (narrowLevel n) (lowerEnd n)
  · obtain ⟨_, hTop⟩ := mem_Ioc.mp hLow
    have hOdd : PacketPrincipal.poleOddPart q ≤ PacketPrincipal.poleLog n ^ 4 := by
      calc
        _ ≤ q := Nat.le_of_dvd (mem_Icc.mp hq).1 (PacketPrincipal.poleOddPart_dvd q)
        _ ≤ lowerEnd n := hTop
        _ ≤ narrowLevel n ^ 2 := min_le_right _ _
        _ = _ := by rw [narrowLevel, PacketPrincipal.poleLog, ← pow_mul]
    have hSmall : q ∈ PacketSmallOddResidual.smallDenominators n 4 :=
      mem_filter.mpr ⟨hq, hOdd⟩
    have hZero (β : ℝ) := PacketSmallOddResidual.near_arcPart_eq_zero hSmall hFree a β
    unfold poleIntegrand
    simp only [nearModel, hZero, sub_zero]
  · simp [lowSelectedArc, hLow]

theorem lowRemainder_eq_squareRemainder :
    ∀ᶠ n : ℕ in atTop,
      lowActual n - lowPrincipal n = squareRemainder n (lowSelectedArc n) := by
  filter_upwards [eventually_separation, inner_width_le_contour_cutoff,
    eventually_lower_le_contour_cutoff, eventually_no_small_odd_near_zeros 4]
    with n hSep hWidth hUpper hFree
  let sumArcs (f : ℕ → ℕ → ℝ → ℂ) (t : ℝ) :=
    ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (lowSelectedArc n q a).indicator (f q a) t
  let A (_q _a : ℕ) := actualIntegrand n
  let M (q a : ℕ) (t : ℝ) := nearModel n q a t ^ 2 * W7.phase (-(n : ℝ) * t)
  have phaseContinuous : Continuous (fun t => W7.phase (-(n : ℝ) * t)) := by
    unfold W7.phase
    fun_prop
  have hA : IntervalIntegrable (sumArcs A) volume 0 1 :=
    intervalIntegrable_arc_sum n (lowSelectedArc n) (measurable_lowSelectedArc n) A
      (fun _ _ => ((weightedSum_continuous n _).pow 2).mul phaseContinuous)
  have hM : IntervalIntegrable (sumArcs M) volume 0 1 :=
    intervalIntegrable_arc_sum n (lowSelectedArc n) (measurable_lowSelectedArc n) M
      (fun q a => ((continuous_nearModel n q a).pow 2).mul phaseContinuous)
  have hActual : lowActual n = ∫ t in (0 : ℝ)..1, sumArcs A t :=
    low_actual_eq_arc_sum hSep hWidth hUpper
  have hPrincipal : lowPrincipal n = ∫ t in (0 : ℝ)..1, sumArcs M t := by
    rw [low_principal_eq_arc_sum hUpper]
    apply intervalIntegral.integral_congr
    intro t _
    refine sum_congr rfl fun q hq => sum_congr rfl fun a _ => ?_
    exact (low_near_eq_principal n hFree q hq a t).symm
  have hSquare :
      squareRemainder n (lowSelectedArc n) =
        ∫ t in (0 : ℝ)..1, (sumArcs A t - sumArcs M t) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [sumArcs, A, M]
    unfold actualIntegrand
    simp only [sub_mul, Set.indicator_sub, sum_sub_distrib]
  rw [hActual, hPrincipal, hSquare, intervalIntegral.integral_sub hA hM]

theorem low_remainder_small (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ‖lowActual n - lowPrincipal n‖ ≤ e * (n : ℝ) := by
  filter_upwards [lowRemainder_eq_squareRemainder, low_square_remainder_negligible e he]
    with n hEq hBound
  rwa [hEq]

end GoldbachInteriorAudit.FrozenArcs

/- The high-band interval bound and its asymptotic specialization are the
verified statements in Conjectures.Cuts.Task5275d851b385c9f4263fe4f3. -/

open Filter Finset MeasureTheory
open scoped Interval Topology

noncomputable section

namespace GoldbachHighBandAudit

private def phase (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private def primeWeight (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0

private def primeSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (primeWeight k : ℂ) * phase ((k : ℝ) * t)

def realBandSet (W : ℝ) (n A B : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, A < q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ W / ((q : ℝ) * n)}

theorem subsetBound (W : ℝ) (n A B : ℕ) (D : Set ℝ)
    (hW : 0 ≤ W) (hA : 1 ≤ A) (hB : B ^ 2 ≤ n) (hn : 2 ≤ n)
    (hsub : D ⊆ realBandSet W n A B) :
    ‖∫ t in (0 : ℝ)..1, D.indicator
      (fun t => (primeSum n t) ^ 2 * phase (-(n : ℝ) * t)) t‖ ≤
      24 * (n : ℝ) * W * (1 + Real.log (n : ℝ)) ^ 2 / A := by
  by_cases hBpos : 0 < B
  · exact InnerFloorResearch.subsetBound W n A B D hW hA hBpos hB hn hsub
  · have hD : D = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨q, a, haq, hqb, _, _, _⟩ := hsub ht
      omega
    rw [hD]
    simp
    positivity

/-- The actual prime-square integral on the frozen high-denominator band is sublinear. -/
theorem frozen_high_band_norm :
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
    let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * E ((k : ℝ) * t)
    let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
    let A := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
    let Q₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let f := fun (n : ℕ) (t : ℝ) => (S n w t) ^ 2 * E (-(n : ℝ) * t)
    let band := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, A n < q ∧ 1 ≤ q ∧ q ≤ Q₁ n ∧
      a ≤ q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤
        (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}
    ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
      ‖∫ t in (0 : ℝ)..1, (band n).indicator (f n) t‖ ≤ e * (n : ℝ) := by
  intro w E S Q A Q₁ f band e he
  filter_upwards [InnerFloorResearch.highBandLittleO e he] with n hn
  apply hn (band n)
  rintro t ⟨q, a, haq, _, hqb, ha, hcop, hnear⟩
  exact ⟨q, a, haq, hqb, ha, hcop, by simpa only [Q, Nat.cast_pow] using hnear⟩

end GoldbachHighBandAudit

-- Compiled as part of the private audit source.
-- The exact Ramanujan model and arc decomposition follow Task29fa2aa6b48b75de06bb2b25.
namespace GoldbachFrozenAssembly

open Finset Filter MeasureTheory Asymptotics
open scoped Interval Topology ComplexConjugate
open SqrtArcModelProof29fa

open SqrtArcModelProof29fa.GoldbachGRHKernel (kernel mass)
open SqrtArcModelProof29fa.GoldbachGRHArcs (center)
open SqrtArcModelProof29fa.GoldbachGRHModel (model)

open GoldbachInteriorAudit.FrozenArcs (narrowLevel innerWidth lowerEnd upperStart frozenActual frozenPrincipal)

noncomputable section


private theorem narrow_eventually_ge (m : ℕ) : ∀ᶠ n : ℕ in atTop, m ≤ narrowLevel n := by
  exact V72.Vdi m

private theorem mass_nonneg (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ mass n r := by
  unfold mass
  exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)

private theorem width_eventually_le_n :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ narrowLevel n ∧
      0 ≤ innerWidth n ∧ innerWidth n ≤ (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), narrow_eventually_ge 1,
    GoldbachInteriorAudit.inner_width_le_contour_cutoff] with n hn hQ hW
  exact ⟨hn, hQ, by unfold innerWidth; positivity,
    hW.trans (by
      exact_mod_cast (PacketPrincipal.poleCutoff_le n (by omega) : PacketCanonicalDiscrepancy.cutoff n ≤ n))⟩

private noncomputable def signedFactor (n q a : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
    SqrtArcModelProof29fa.GoldbachFourthMoment.phase (-(n : ℝ) * center (q, a))

private theorem model_square_eq (n q a : ℕ) (t : ℝ) :
    model n (q, a) t ^ 2 * SqrtArcModelProof29fa.GoldbachFourthMoment.phase (-(n : ℝ) * t) =
      signedFactor n q a * (↑(‖kernel n (t - center (q, a))‖ ^ 2) : ℂ) := by
  exact V4o.V1u8 n q a t

private theorem sum_signedFactor (n q : ℕ) :
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), signedFactor n q a) =
      SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.coefficient q n := by
  exact V4o.V1bq n q

def middleEnd (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊

def radius (n : ℕ) (W : ℝ) (q : ℕ) : ℝ := W / ((q : ℝ) * (n : ℝ))

def arcModel (n q a : ℕ) (r : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    ({t : ℝ | |t - center (q, a)| ≤ r} ∩ Set.Ioc (0 : ℝ) 1).indicator
      (fun t => model n (q, a) t ^ 2 * SqrtArcModelProof29fa.GoldbachFourthMoment.phase (-(n : ℝ) * t)) t

private theorem arcModel_factor (n q a : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hleft : r ≤ center (q, a)) (hright : center (q, a) + r ≤ 1) :
    arcModel n q a r = signedFactor n q a * (mass n r : ℂ) := by
  let c := center (q, a)
  let A := Set.Icc (c - r) (c + r)
  let F := fun t => model n (q, a) t ^ 2 * SqrtArcModelProof29fa.GoldbachFourthMoment.phase (-(n : ℝ) * t)
  have hA : {t : ℝ | |t - c| ≤ r} = A := by
    ext t
    change |t - c| ≤ r ↔ c - r ≤ t ∧ t ≤ c + r
    rw [abs_le]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  have hmeas : MeasurableSet A := measurableSet_Icc
  have hsub : A ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (sub_nonneg.mpr hleft) hright
  have hclip : A ∩ Set.Ioc (0 : ℝ) 1 =ᵐ[volume] A := by
    have hI : Set.Ioc (0 : ℝ) 1 =ᵐ[volume] Set.Icc (0 : ℝ) 1 := Ioc_ae_eq_Icc
    filter_upwards [hI] with t ht
    change (t ∈ A ∧ t ∈ Set.Ioc (0 : ℝ) 1) ↔ (t ∈ A)
    rw [ht]
    exact ⟨And.left, fun h => ⟨h, hsub h⟩⟩
  change (∫ t in (0 : ℝ)..1, ({t : ℝ | |t - c| ≤ r} ∩ Set.Ioc (0 : ℝ) 1).indicator F t) = _
  rw [hA, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_indicator (hmeas.inter measurableSet_Ioc),
    Measure.restrict_restrict (hmeas.inter measurableSet_Ioc)]
  have hset : (A ∩ Set.Ioc (0 : ℝ) 1) ∩ Set.Ioc (0 : ℝ) 1 =
      A ∩ Set.Ioc (0 : ℝ) 1 := by
    rw [Set.inter_assoc, Set.inter_self]
  rw [hset, setIntegral_congr_set hclip]
  simp_rw [F, model_square_eq]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
  congr 2
  rw [show A = Set.Icc (c - r) (c + r) from rfl,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c - r ≤ c + r)]
  rw [intervalIntegral.integral_comp_sub_right (f := fun t : ℝ => ‖kernel n t‖ ^ 2) c]
  unfold mass
  congr 2 <;> ring

private theorem arc_interior (n q a : ℕ) (W : ℝ) (hn : 0 < n) (hq : 2 ≤ q)
    (ha : a < q) (hcop : a.Coprime q) (hW : W ≤ (n : ℝ)) :
    radius n W q ≤ center (q, a) ∧ center (q, a) + radius n W q ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha1 : 1 ≤ a := by
    by_contra! h
    have hz : a = 0 := by omega
    subst a
    have hc := (Nat.coprime_zero_left q).mp hcop
    omega
  have hr : radius n W q ≤ 1 / (q : ℝ) := by
    unfold radius
    apply (div_le_iff₀ (mul_pos hqR hnR)).mpr
    rw [← mul_assoc, one_div_mul_cancel hqR.ne', one_mul]
    exact hW
  constructor
  · apply hr.trans
    change (1 : ℝ) / q ≤ (a : ℝ) / q
    exact div_le_div_of_nonneg_right (by exact_mod_cast ha1) hqR.le
  · refine (add_le_add_right hr _).trans ?_
    change (a : ℝ) / q + 1 / q ≤ 1
    rw [← add_div]
    apply (div_le_iff₀ hqR).mpr
    simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
      (show ((a + 1 : ℕ) : ℝ) ≤ q by exact_mod_cast ha)

def modelRange (n lower upper : ℕ) : ℂ :=
  ∑ q ∈ Ioc lower upper,
    ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a q),
      arcModel n q a (radius n (innerWidth n) q)

def middleModel (n : ℕ) : ℂ :=
  modelRange n (narrowLevel n) (middleEnd n)

private theorem modelRange_eq (n lower upper : ℕ) (hn : 0 < n) (hLower : 1 ≤ lower)
    (hW0 : 0 ≤ innerWidth n) (hW : innerWidth n ≤ n) :
    modelRange n lower upper =
      ∑ q ∈ Ioc lower upper,
        SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.coefficient q n * (mass n (radius n (innerWidth n) q) : ℂ) := by
  unfold modelRange
  refine sum_congr rfl fun q hq => ?_
  have hq2 : 2 ≤ q := by have := (mem_Ioc.mp hq).1; omega
  have hq1 : q ≠ 1 := by omega
  have hf : ((range (q + 1)).filter (fun a => Nat.Coprime a q)) =
      (range q).filter (fun a => Nat.Coprime a q) := by
    ext a
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨ha, hc⟩
      have hne : a ≠ q := by
        intro heq
        subst a
        exact hq1 (by simpa [Nat.Coprime] using hc)
      exact ⟨by omega, hc⟩
    · rintro ⟨ha, hc⟩
      exact ⟨by omega, hc⟩
  rw [hf, ← sum_signedFactor, Finset.sum_mul]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨haq, hcop⟩ := mem_filter.mp ha
  obtain ⟨hl, hu⟩ := arc_interior n q a (innerWidth n) hn hq2 (mem_range.mp haq) hcop hW
  have hr : 0 ≤ radius n (innerWidth n) q := by
    unfold radius
    exact div_nonneg hW0 (by positivity)
  exact arcModel_factor n q a _ hr hl hu

private theorem middleModel_floor (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, Even n → -(e * (n : ℝ)) ≤ (middleModel n).re := by
  obtain ⟨K, hK⟩ := GoldbachGRHSignedModel.harmonic_suffix_floor (e / 2) (by positivity)
  filter_upwards [width_eventually_le_n, narrow_eventually_ge K] with n hgeom hQK
  intro hnEven
  obtain ⟨hn, hQ, hW0, hW'⟩ := hgeom
  have hn' : 0 < n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [middleModel, modelRange_eq n _ _ hn' hQ hW0 hW', Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  by_cases hQA : narrowLevel n ≤ middleEnd n
  · let w := fun q => mass n (radius n (innerWidth n) q)
    have hrad (q : ℕ) : 0 ≤ radius n (innerWidth n) q :=
      div_nonneg hW0 (by positivity)
    have hmono (q : ℕ) (hq : narrowLevel n ≤ q) : w (q+1) ≤ w q := by
      apply GoldbachGRHKernel.mass_mono n (hrad (q + 1))
      unfold radius
      have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      exact div_le_div_of_nonneg_left hW0 (mul_pos hqR (by linarith))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ q) (by positivity))
    have hpref (i : ℕ) (hi : narrowLevel n ≤ i) (_ : i ≤ middleEnd n) :
        -(e/2) ≤ ∑ q ∈ Ioc (narrowLevel n) i, (SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.coefficient q n).re := by
      have h := hK (narrowLevel n) hQK n i hnEven hi
      rwa [show (∑ q ∈ Ioc (narrowLevel n) i, (SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.coefficient q n).re) =
          ∑ q ∈ Ioc (narrowLevel n) i, BandTail.F n q / (q : ℝ) from
        sum_congr rfl (fun q hq =>
          GoldbachGRHSignedModel.coefficient_re_eq n q
            (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hq).1))]
    have hsum := BandTail.weighted_prefix_lower (narrowLevel n) (middleEnd n)
      (fun q => (SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.coefficient q n).re) w (e/2) hQA (by positivity)
      (fun q _ => mass_nonneg n (hrad q)) hmono hpref
    change -(e * (n : ℝ)) ≤ ∑ q ∈ Ioc (narrowLevel n) (middleEnd n), (SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.coefficient q n).re * w q
    have hqR : (1 : ℝ) ≤ narrowLevel n := by exact_mod_cast hQ
    have htop : radius n (innerWidth n) (narrowLevel n) ≤ 1 := by
      unfold radius
      apply (div_le_iff₀ (by positivity)).mpr
      rw [one_mul]
      exact hW'.trans (by nlinarith)
    have hqTwo : 2 ≤ narrowLevel n := by
      have h := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^2 ≤ n+2)
      unfold narrowLevel
      nlinarith
    have hqTwoR : (2 : ℝ) ≤ narrowLevel n := by exact_mod_cast hqTwo
    have hhalf : radius n (innerWidth n) (narrowLevel n) ≤ 1 / 2 := by
      unfold radius
      apply (div_le_iff₀ (by positivity)).mpr
      exact hW'.trans (by nlinarith)
    have hm := GoldbachGRHKernel.mass_mono n (hrad (narrowLevel n)) hhalf
    have hcap := (GoldbachGRHKernel.mass_loss n (by norm_num : (0 : ℝ) < 1/2) le_rfl).1
    have hwm : w (narrowLevel n) ≤ (n : ℝ) + 1 := by
      dsimp only [w]
      linarith
    refine le_trans ?_ hsum
    have hmul := mul_le_mul_of_nonneg_left hwm (show 0 ≤ e / 2 by positivity)
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr hnR)]
  · rw [Finset.Ioc_eq_empty_of_le (by omega), sum_empty]
    exact neg_nonpos.mpr (mul_nonneg he.le (by positivity))

theorem middleModelFloor :
    let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
    let A := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
    let M := fun n : ℕ =>
      ∑ q ∈ Finset.Ioc (Q n) (A n),
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
          ∫ t in (0 : ℝ)..1,
            ({t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))} ∩ Set.Ioc (0 : ℝ) 1).indicator
              (fun t => (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                ∑ k ∈ Finset.range (n + 1), E ((k : ℝ) * (t - (a : ℝ) / (q : ℝ)))) ^ 2 * E (-(n : ℝ) * t)) t
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤ (M n).re := by
  dsimp only
  intro e he
  simpa only [middleModel, modelRange, innerWidth, middleEnd, radius, arcModel, center, model,
    GoldbachGRHKernel.kernel_eq_sum, narrowLevel, innerWidth, SqrtArcModelProof29fa.GoldbachFourthMoment.phase] using eventually_atTop.mp (middleModel_floor e he)

private theorem kernelMass_le (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    mass n r ≤ 2 * r * ((n : ℝ) + 1)^2 := by
  have hkernel (t : ℝ) : ‖kernel n t‖ ≤ (n : ℝ) + 1 := by
    rw [GoldbachGRHKernel.kernel_eq_sum]
    have hPhase (x : ℝ) : ‖SqrtArcModelProof29fa.GoldbachFourthMoment.phase x‖ = 1 := by
      unfold SqrtArcModelProof29fa.GoldbachFourthMoment.phase
      exact Complex.norm_exp_ofReal_mul_I _
    exact (norm_sum_le ..).trans (by simp [hPhase])
  unfold mass
  calc
    _ ≤ ∫ _ : ℝ in (-r)..r, ((n : ℝ) + 1)^2 := by
      exact intervalIntegral.integral_mono_on (by linarith)
        (((GoldbachGRHKernel.kernel_continuous n).norm.pow 2).intervalIntegrable _ _)
        intervalIntegrable_const
        (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hkernel t) 2)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem coefficient_norm_le (n q : ℕ) (hq : 0 < q) :
    ‖SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.coefficient q n‖ ≤ 1 / (q.totient : ℝ) := by
  have hRam : ‖SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.ram q n‖ ≤ (q.totient : ℝ) := by
    unfold SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.ram
    refine (norm_sum_le ..).trans ?_
    rw [Nat.totient_eq_card_coprime]
    have hPhase (x : ℝ) : ‖SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.phase x‖ = 1 := by
      unfold SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.phase
      exact Complex.norm_exp_ofReal_mul_I _
    simp [hPhase, Nat.coprime_comm]
  have hMu : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hTotient : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.coefficient, SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.ram_one_eq_moebius,
    norm_mul, norm_pow, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (1 / (q.totient : ℝ))^2 * (q.totient : ℝ) := by
      have hConj : ‖(starRingEnd ℂ) (SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.ram q n)‖ ≤
          (q.totient : ℝ) := by
        simpa using hRam
      gcongr
    _ = _ := by field_simp

private theorem modelRange_norm_le (n lower upper : ℕ) (hn : 2 ≤ n)
    (hLower : 1 ≤ lower) (hUpper : upper ≤ n)
    (hW0 : 0 ≤ innerWidth n) (hW : innerWidth n ≤ n) :
    ‖modelRange n lower upper‖ ≤
      32 * (n : ℝ) * innerWidth n * (1 + Real.log n)^2 / (lower : ℝ) := by
  rw [modelRange_eq n lower upper (by omega) hLower hW0 hW]
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hLowerR : (0 : ℝ) < lower := by exact_mod_cast hLower
  let budget := 8 * (n : ℝ) * innerWidth n / (lower : ℝ)
  have hBudget : 0 ≤ budget := by dsimp [budget]; positivity
  have hOne (q : ℕ) (hq : q ∈ Ioc lower upper) :
      ‖SqrtArcModelProof29fa.GoldbachExplicitModeledMajor.coefficient q n * (mass n (radius n (innerWidth n) q) : ℂ)‖ ≤
        budget * (1 / (q.totient : ℝ)) := by
    have hqPos : 0 < q := by have := (mem_Ioc.mp hq).1; omega
    have hqR : (lower : ℝ) ≤ q := by exact_mod_cast (mem_Ioc.mp hq).1.le
    have hRadius : 0 ≤ radius n (innerWidth n) q := by unfold radius; positivity
    have hMass0 := mass_nonneg n hRadius
    have hSquare : ((n : ℝ) + 1)^2 ≤ 4 * (n : ℝ)^2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    have hMass : mass n (radius n (innerWidth n) q) ≤ budget := calc
      _ ≤ 2 * radius n (innerWidth n) q * ((n : ℝ) + 1)^2 :=
        kernelMass_le n _ hRadius
      _ ≤ 2 * (innerWidth n / ((lower : ℝ) * n)) * (4 * (n : ℝ)^2) := by
        have hr : radius n (innerWidth n) q ≤ innerWidth n / ((lower : ℝ) * n) := by
          unfold radius
          exact div_le_div_of_nonneg_left hW0 (mul_pos hLowerR hnR)
            (mul_le_mul_of_nonneg_right hqR hnR.le)
        gcongr
      _ = budget := by dsimp [budget]; field_simp; ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hMass0, mul_comm budget]
    exact mul_le_mul (coefficient_norm_le n q hqPos) hMass hMass0 (by positivity)
  have hSum : (∑ q ∈ Icc 1 upper, 1 / (q.totient : ℝ)) ≤ 4 * (1 + Real.log n)^2 := by
    have hSubset : Icc 1 upper ⊆ Icc 1 n := by
      intro q hq
      exact mem_Icc.mpr ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans hUpper⟩
    have h := PacketCorrectionPartition.multiple_weight_le n 1 1 (by decide)
      (Icc 1 upper) hSubset
    simp only [one_dvd, filter_true, pow_one, Nat.cast_one] at h
    have hTerm (q : ℕ) (hq : q ∈ Icc 1 upper) :
        (q : ℝ) / (q.totient : ℝ) * (1 / (q : ℝ)) = 1 / (q.totient : ℝ) := by
      have hq0 : (q : ℝ) ≠ 0 := by
        exact_mod_cast (show q ≠ 0 by have := (mem_Icc.mp hq).1; omega)
      field_simp
    have hSumEq : (∑ q ∈ Icc 1 upper, (q : ℝ) / (q.totient : ℝ) * (1 / (q : ℝ))) =
        ∑ q ∈ Icc 1 upper, 1 / (q.totient : ℝ) := sum_congr rfl hTerm
    rw [hSumEq] at h
    have hL : 0 ≤ 1 + Real.log (n : ℝ) := by
      linarith only [Real.log_natCast_nonneg n]
    have hLog := PacketLargeOddResidual.log_add_two_le_log_scale hn
    calc
      _ ≤ _ := h
      _ ≤ (4 * (1 + Real.log (n : ℝ))) * (1 + Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (by norm_num)) hL
      _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ Ioc lower upper, budget * (1 / (q.totient : ℝ)) :=
      (norm_sum_le ..).trans (sum_le_sum hOne)
    _ ≤ ∑ q ∈ Icc 1 upper, budget * (1 / (q.totient : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg
        (fun q hq => mem_Icc.mpr ⟨hLower.trans (mem_Ioc.mp hq).1.le, (mem_Ioc.mp hq).2⟩)
        (fun _ _ _ => by positivity)
    _ ≤ budget * (4 * (1 + Real.log n)^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hSum hBudget
    _ = _ := by dsimp [budget]; ring

private theorem upperBandBudget (c e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ upperStart n ∧
        c * (n : ℝ) * innerWidth n * (1 + Real.log n)^2 / (upperStart n : ℝ) ≤
          e * (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hlog.eventually_ge_atTop (c / e)] with n hn hLarge
  have hQ : 0 < narrowLevel n := by
    unfold narrowLevel
    have h := Nat.log_pos (b := 2) (by decide) (by omega : 2 ≤ n + 2)
    positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL : 1 ≤ 1 + Real.log n := by linarith [Real.log_natCast_nonneg n]
  have hCeil : innerWidth n * (1 + Real.log n)^3 ≤ (upperStart n : ℝ) :=
    Nat.le_ceil _
  have hWPos : 0 < innerWidth n := by
    unfold innerWidth
    exact mul_pos (by exact_mod_cast hQ) (Real.rpow_pos_of_pos (by linarith) _)
  have hStart : 1 ≤ upperStart n := Nat.ceil_pos.mpr (by positivity)
  refine ⟨hStart, ?_⟩
  apply (div_le_iff₀ (by exact_mod_cast hStart)).2
  have hBound : c ≤ e * (1 + Real.log n) := by
    have h := (div_le_iff₀ he).mp hLarge
    nlinarith
  calc
    _ ≤ ((n : ℝ) * innerWidth n * (1 + Real.log n)^2) *
        (e * (1 + Real.log n)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hBound
        (by positivity : 0 ≤ (n : ℝ) * innerWidth n * (1 + Real.log n)^2)]
    _ = (e * (n : ℝ)) * (innerWidth n * (1 + Real.log n)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCeil (by positivity)

theorem upperModelSmall (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      ‖modelRange n (upperStart n) (middleEnd n)‖ ≤ e * (n : ℝ) := by
  filter_upwards [width_eventually_le_n, upperBandBudget 32 e he]
    with n hGeometry hBudget
  obtain ⟨hn, _, hW0, hW⟩ := hGeometry
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hEnd : middleEnd n ≤ n := by
    unfold middleEnd
    exact Nat.floor_le_of_le (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (1 / 5 : ℝ) ≤ 1))
  exact (modelRange_norm_le n _ _ hn hBudget.1 hEnd hW0 hW).trans hBudget.2

theorem eventually_upper_le_middleEnd :
    ∀ᶠ n : ℕ in atTop, upperStart n ≤ middleEnd n := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSaving := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (show (0 : ℝ) < 1 / 30 by norm_num)).bound
      (show 0 < Real.log 2 ^ 2 / 64 by positivity)
  have hRoot := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp hCast
  filter_upwards [eventually_ge_atTop (2 : ℕ), hCast.eventually hSaving,
    hCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hRoot.eventually_ge_atTop 2] with n hn hSaving hLog hRoot
  let x : ℝ := n
  let L := Real.log x
  let v := x ^ (1 / 6 : ℝ)
  have hx : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 ≤ L := zero_le_one.trans hLog
  have hSmall : L ^ 5 ≤ Real.log 2 ^ 2 / 64 * x ^ (1 / 30 : ℝ) := by
    change ‖L ^ (5 : ℝ)‖ ≤ Real.log 2 ^ 2 / 64 * ‖x ^ (1 / 30 : ℝ)‖ at hSaving
    simpa only [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] using hSaving
  have hLogNat := PacketLargeOddResidual.binaryLog_le_log_scale hn
  have hNat : (Nat.log 2 (n + 2) : ℝ) ≤ (2 * L) / Real.log 2 :=
    hLogNat.trans (div_le_div_of_nonneg_right (by linarith) hLog2.le)
  have hNarrow : (narrowLevel n : ℝ) ≤ (2 * L / Real.log 2) ^ 2 := by
    unfold narrowLevel
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNat 2
  have hFloor := Nat.lt_floor_add_one (x ^ (1 / 5 : ℝ))
  apply Nat.ceil_le.mpr
  change (narrowLevel n : ℝ) * v * (1 + L) ^ 3 ≤ (middleEnd n : ℝ)
  calc
    _ ≤ (2 * L / Real.log 2) ^ 2 * v * (2 * L) ^ 3 := by
      gcongr
      linarith
    _ = 32 / Real.log 2 ^ 2 * L ^ 5 * v := by field_simp; ring
    _ ≤ 32 / Real.log 2 ^ 2 * (Real.log 2 ^ 2 / 64 * x ^ (1 / 30 : ℝ)) * v := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSmall (by positivity)) (by positivity)
    _ = x ^ (1 / 5 : ℝ) / 2 := by
      dsimp only [v]
      rw [show 32 / Real.log 2 ^ 2 * (Real.log 2 ^ 2 / 64 * x ^ (1 / 30 : ℝ)) *
        x ^ (1 / 6 : ℝ) = (x ^ (1 / 30 : ℝ) * x ^ (1 / 6 : ℝ)) / 2 by
          field_simp; ring, ← Real.rpow_add hx]
      norm_num
    _ ≤ (middleEnd n : ℝ) := by
      change x ^ (1 / 5 : ℝ) / 2 ≤ (⌊x ^ (1 / 5 : ℝ)⌋₊ : ℝ)
      change (2 : ℝ) ≤ x ^ (1 / 5 : ℝ) at hRoot
      linarith only [hRoot, hFloor]

def bandSet (n lower upper : ℕ) : Set ℝ :=
  {t | ∃ q a : ℕ, lower < q ∧ q ≤ upper ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ innerWidth n / ((q : ℝ) * n)}

def actualRange (n lower upper : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (bandSet n lower upper).indicator
    (GoldbachInteriorAudit.FrozenArcs.actualIntegrand n) t

private theorem middleEnd_le_spectral {n : ℕ} (hn : 1 ≤ n) :
    middleEnd n ≤ PacketCanonicalDiscrepancy.cutoff n :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (by norm_num : (1 / 5 : ℝ) ≤ 2 / 7))

private theorem lowerEnd_le_upperStart :
    ∀ᶠ n : ℕ in atTop, lowerEnd n ≤ upperStart n := by
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLog.eventually_ge_atTop (1 / c^2)] with n hn hLarge
  let L := 1 + Real.log (n : ℝ)
  let v := (n : ℝ) ^ (1 / 6 : ℝ)
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_natCast_nonneg n]
  have hInv : 1 / c ^ 2 ≤ L := hLarge.trans (by dsimp only [L]; linarith)
  have hv : 1 ≤ v := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hQ : (narrowLevel n : ℝ) ≤ L ^ 3 := by
    calc
      _ = (Nat.log 2 (n + 2) : ℝ) ^ 2 := by simp only [narrowLevel, Nat.cast_pow]
      _ ≤ (L / c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (PacketLargeOddResidual.binaryLog_le_log_scale hn) _
      _ = L ^ 2 * (1 / c ^ 2) := by ring
      _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left hInv (sq_nonneg _)
      _ = L ^ 3 := by ring
  have hQ0 : (0 : ℝ) ≤ narrowLevel n := Nat.cast_nonneg _
  apply (min_le_right _ _).trans
  have hCeil : (narrowLevel n : ℝ) * v * L ^ 3 ≤ (upperStart n : ℝ) := Nat.le_ceil _
  have hBound : (narrowLevel n : ℝ) ^ 2 ≤ (upperStart n : ℝ) := calc
    _ ≤ (narrowLevel n : ℝ) * L ^ 3 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hQ hQ0
    _ ≤ (narrowLevel n : ℝ) * v * L ^ 3 :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hQ0 hv) (by positivity)
    _ ≤ _ := hCeil
  exact_mod_cast hBound

private theorem ordered_middle_cuts :
    ∀ᶠ n : ℕ in atTop,
      narrowLevel n ≤ lowerEnd n ∧ lowerEnd n ≤ upperStart n ∧
        upperStart n ≤ middleEnd n ∧ middleEnd n ≤ PacketCanonicalDiscrepancy.cutoff n := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), narrow_eventually_ge 1,
    lowerEnd_le_upperStart, eventually_upper_le_middleEnd] with n hn hQ hLower hUpper
  have h13 : middleEnd n ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3))
  have hPow : narrowLevel n ≤ narrowLevel n ^ 2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left (narrowLevel n) hQ
  have hNarrow : narrowLevel n ≤ upperStart n := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hv : 1 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow hnR (by norm_num)
    have hL : 1 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_natCast_nonneg n]
    have hReal : (narrowLevel n : ℝ) ≤ (upperStart n : ℝ) := calc
      _ ≤ (narrowLevel n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hv
      _ ≤ (narrowLevel n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
      _ ≤ _ := Nat.le_ceil _
    exact_mod_cast hReal
  exact ⟨le_min (hNarrow.trans (hUpper.trans h13)) hPow, hLower, hUpper,
    middleEnd_le_spectral (by omega)⟩
private theorem measurableBand (n lower upper : ℕ) :
    MeasurableSet (bandSet n lower upper) := by
  classical
  unfold bandSet
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  let R := innerWidth n / ((q : ℝ) * n)
  let C := lower < q ∧ q ≤ upper ∧ a ≤ q ∧ a.Coprime q
  have hs : {t : ℝ | lower < q ∧ q ≤ upper ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ R} = {t : ℝ | C} ∩ {t : ℝ | |t - (a : ℝ) / q| ≤ R} := by
    ext t
    change (lower < q ∧ q ≤ upper ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ R) ↔ C ∧ |t - (a : ℝ) / q| ≤ R
    unfold C
    tauto
  change MeasurableSet {t : ℝ | lower < q ∧ q ≤ upper ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / q| ≤ R}
  rw [hs]
  have hC : MeasurableSet {t : ℝ | C} := by
    by_cases h : C <;> simp [h]
  apply hC.inter
  exact measurableSet_le (f := fun t : ℝ => |t - (a : ℝ)/q|) (by fun_prop) measurable_const

private theorem split_actualRange {n lower mid upper : ℕ}
    (hLower : lower ≤ mid) (hMid : mid ≤ upper) (hUpper : upper ≤ PacketCanonicalDiscrepancy.cutoff n)
    (hW : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ)) (hSep : 2 * PacketCanonicalDiscrepancy.cutoff n * PacketCanonicalDiscrepancy.cutoff n < n) :
    actualRange n lower upper = actualRange n lower mid + actualRange n mid upper := by
  have hUnion : bandSet n lower upper = bandSet n lower mid ∪ bandSet n mid upper := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hqu, ha, hcop, hrad⟩
      obtain hqm | hqm := le_or_gt q mid
      · exact Or.inl ⟨q, a, hq, hqm, ha, hcop, hrad⟩
      · exact Or.inr ⟨q, a, hqm, hqu, ha, hcop, hrad⟩
    · rintro (⟨q, a, hq, hqm, ha, hcop, hrad⟩ | ⟨q, a, hqm, hqu, ha, hcop, hrad⟩)
      · exact ⟨q, a, hq, hqm.trans hMid, ha, hcop, hrad⟩
      · exact ⟨q, a, hLower.trans_lt hqm, hqu, ha, hcop, hrad⟩
  have hDisjoint : Disjoint (bandSet n lower mid) (bandSet n mid upper) := by
    apply Set.disjoint_left.2
    rintro t ⟨q, a, hq, hqm, _, hcop, hrad⟩ ⟨r, b, hr, hru, _, hcop', hrad'⟩
    have hClose := hrad.trans (div_le_div_of_nonneg_right hW
      (show 0 ≤ (q : ℝ) * n by positivity))
    have hClose' := hrad'.trans (div_le_div_of_nonneg_right hW
      (show 0 ≤ (r : ℝ) * n by positivity))
    obtain ⟨he, _⟩ := GoldbachInteriorAudit.FrozenArcs.reduced_centers_eq_of_common_point hSep
      (by omega) (by omega) (hqm.trans (hMid.trans hUpper)) (hru.trans hUpper)
      hcop hcop' hClose hClose'
    omega
  let F := GoldbachInteriorAudit.FrozenArcs.actualIntegrand n
  have hPhase : Continuous (fun t : ℝ => W7.phase (-(n : ℝ) * t)) := by
    unfold W7.phase
    fun_prop
  have hF : Continuous F :=
    ((GoldbachInteriorAudit.weightedSum_continuous n primeWeight).pow 2).mul hPhase
  have hInt (a b : ℕ) : IntervalIntegrable ((bandSet n a b).indicator F) volume 0 1 :=
    intervalIntegrable_iff.mpr
      ((hF.intervalIntegrable (μ := volume) 0 1).def'.indicator (measurableBand n a b))
  unfold actualRange
  rw [hUnion, Set.indicator_union_of_disjoint hDisjoint,
    intervalIntegral.integral_add (hInt lower mid) (hInt mid upper)]

private theorem split_modelRange (n : ℕ) {lower mid upper : ℕ}
    (hLower : lower ≤ mid) (hMid : mid ≤ upper) :
    modelRange n lower upper = modelRange n lower mid + modelRange n mid upper := by
  unfold modelRange
  exact (Finset.sum_Ioc_consecutive _ hLower hMid).symm

private theorem cutoff_square_le {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ ^ 2 ≤ n := by
  have hReal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hFloor : ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have h : ((⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℕ) : ℝ) ^ 2 ≤ n := calc
    _ ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hFloor 2
    _ = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hReal (by norm_num : (2 / 3 : ℝ) ≤ 1)
  exact_mod_cast h

private theorem upperActualSmall (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      ‖actualRange n (upperStart n) (middleEnd n)‖ ≤ e * (n : ℝ) := by
  filter_upwards [width_eventually_le_n, upperBandBudget 24 e he] with n hWidth hBudget
  obtain ⟨hn, _, hW, _⟩ := hWidth
  have hEnd : middleEnd n ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3))
  have hSq : middleEnd n ^ 2 ≤ n :=
    (pow_le_pow_left' hEnd 2).trans (cutoff_square_le (by omega))
  have hCover : bandSet n (upperStart n) (middleEnd n) ⊆
      GoldbachHighBandAudit.realBandSet (innerWidth n) n (upperStart n) (middleEnd n) :=
    fun _ h => h
  exact (GoldbachHighBandAudit.subsetBound _ _ _ _ _ hW hBudget.1 hSq hn hCover).trans hBudget.2

theorem upperRemainderSmall (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      ‖actualRange n (upperStart n) (middleEnd n) -
        modelRange n (upperStart n) (middleEnd n)‖ ≤ e * (n : ℝ) := by
  filter_upwards [upperActualSmall (e / 2) (by positivity),
    upperModelSmall (e / 2) (by positivity)] with n hActual hModel
  exact (norm_sub_le _ _).trans (by linarith only [hActual, hModel])

private theorem modelRange_eq_pole (n lower upper : ℕ) :
    modelRange n lower upper =
      ∑ q ∈ Ioc lower upper,
        ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
          ∫ t in (0 : ℝ)..1, (GoldbachInteriorAudit.FrozenArcs.arc n q a).indicator
            (GoldbachInteriorAudit.FrozenArcs.poleIntegrand n q a) t := by
  unfold modelRange
  refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => ?_
  let A := GoldbachInteriorAudit.FrozenArcs.arc n q a
  let J (f : ℝ → ℂ) := ∫ t in (0 : ℝ)..1, A.indicator f t
  change J (fun t => model n (q, a) t ^ 2 *
    SqrtArcModelProof29fa.GoldbachFourthMoment.phase (-(n : ℝ) * t)) =
      J (GoldbachInteriorAudit.FrozenArcs.poleIntegrand n q a)
  apply congrArg J
  funext t
  have hKernel (β : ℝ) : kernel n β = weightedSum n (fun _ => 1) β := by
    rw [GoldbachGRHKernel.kernel_eq_sum]
    simp only [weightedSum, Complex.ofReal_one, one_mul]
    rfl
  unfold GoldbachInteriorAudit.FrozenArcs.poleIntegrand PacketNarrowContour.fullPole model
  rw [hKernel]
  rfl

def interiorRemainderFloor : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, Even n →
    -(e * (n : ℝ)) ≤ (frozenActual n - frozenPrincipal n).re

private theorem middleRemainderFloor_of_interior (hInterior : interiorRemainderFloor)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, Even n →
      -(e * (n : ℝ)) ≤
        (actualRange n (narrowLevel n) (middleEnd n) -
          modelRange n (narrowLevel n) (middleEnd n)).re := by
  have he' : 0 < e / 3 := by positivity
  filter_upwards [ordered_middle_cuts, GoldbachInteriorAudit.inner_width_le_contour_cutoff,
    GoldbachInteriorAudit.FrozenArcs.eventually_separation,
    GoldbachInteriorAudit.FrozenArcs.low_remainder_small (e / 3) he',
    hInterior (e / 3) he', upperRemainderSmall (e / 3) he']
    with n hCuts hW hSep hLow hInterior hUpper
  intro hEven
  obtain ⟨hQL, hLU, hUE, hEP⟩ := hCuts
  rw [split_actualRange hQL (hLU.trans hUE) hEP hW hSep,
    split_actualRange hLU hUE hEP hW hSep,
    split_modelRange n hQL (hLU.trans hUE), split_modelRange n hLU hUE]
  have hLowModel : modelRange n (narrowLevel n) (lowerEnd n) =
      GoldbachInteriorAudit.FrozenArcs.lowPrincipal n :=
    modelRange_eq_pole n _ _
  have hInteriorModel : modelRange n (lowerEnd n) (upperStart n) = frozenPrincipal n :=
    modelRange_eq_pole n _ _
  have hLowRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans hLow)).1
  have hUpperRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans hUpper)).1
  have hInteriorRe := hInterior hEven
  rw [hLowModel, hInteriorModel]
  change -(e / 3 * (n : ℝ)) ≤
    (actualRange n (narrowLevel n) (lowerEnd n) -
      GoldbachInteriorAudit.FrozenArcs.lowPrincipal n).re at hLowRe
  change -(e / 3 * (n : ℝ)) ≤
    (actualRange n (lowerEnd n) (upperStart n) - frozenPrincipal n).re at hInteriorRe
  simp only [Complex.sub_re, Complex.add_re] at hLowRe hInteriorRe hUpperRe ⊢
  linarith only [hLowRe, hInteriorRe, hUpperRe]

private def signedMiddleRemainder : Prop :=
  let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
  let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
    ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * E ((k : ℝ) * t)
  let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
  let A := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  let f := fun (n : ℕ) (t : ℝ) => (S n w t) ^ 2 * E (-(n : ℝ) * t)
  let midBand := fun n : ℕ =>
    {t : ℝ | ∃ q a : ℕ, Q n < q ∧ 1 ≤ q ∧ q ≤ A n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}
  let M := fun n : ℕ =>
    ∑ q ∈ Finset.Ioc (Q n) (A n),
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        ∫ t in (0 : ℝ)..1,
          ({t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))} ∩ Set.Ioc (0 : ℝ) 1).indicator
            (fun t => (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
              ∑ k ∈ Finset.range (n + 1), E ((k : ℝ) * (t - (a : ℝ) / (q : ℝ)))) ^ 2 * E (-(n : ℝ) * t)) t
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    -(e * (n : ℝ)) ≤ ((∫ t in (0 : ℝ)..1, (midBand n).indicator (f n) t) - M n).re

private theorem signedMiddleRemainder_of_interior (hInterior : interiorRemainderFloor) :
    signedMiddleRemainder := by
  unfold signedMiddleRemainder
  intro w E S Q A f midBand M e he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (middleRemainderFloor_of_interior hInterior e he)
  refine ⟨N, fun n hn hnEven => ?_⟩
  have hBand : bandSet n (narrowLevel n) (middleEnd n) = midBand n := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hTop, ha, hCoprime, hClose⟩
      exact ⟨q, a, hq, by omega, hTop, ha, hCoprime, hClose⟩
    · rintro ⟨q, a, hq, _, hTop, ha, hCoprime, hClose⟩
      exact ⟨q, a, hq, hTop, ha, hCoprime, hClose⟩
  have hModel : modelRange n (narrowLevel n) (middleEnd n) = M n := by
    simp only [modelRange, arcModel, radius, innerWidth, middleEnd, narrowLevel,
      center, model, GoldbachGRHKernel.kernel_eq_sum,
      SqrtArcModelProof29fa.GoldbachFourthMoment.phase, M, Q, A, E]
  have h := hN n hn hnEven
  unfold actualRange at h
  rw [hBand, hModel] at h
  exact h

private theorem highBandFloor :
  let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
  let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
    Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))
  let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
  let A := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  let Q₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let f := fun (n : ℕ) (t : ℝ) => (S n w t) ^ 2 * E (-(n : ℝ) * t)
  let highBand := fun n : ℕ =>
    {t : ℝ | ∃ q a : ℕ, A n < q ∧ 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    -(e * (n : ℝ)) ≤
      (intervalIntegral (fun t => (highBand n).indicator (f n) t)
        (0 : ℝ) 1 MeasureTheory.volume).re := by
  intro w E S Q A Q₁ f highBand e he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (GoldbachHighBandAudit.frozen_high_band_norm e he)
  refine ⟨N, fun n hn _ => ?_⟩
  have h := hN n hn
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1

def frozenGoal : Prop :=
  (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x8 : ℕ → ℕ := fun (x8 : ℕ) => (256 : ℕ) * x7 x8 * x4 x8; have x9 : ℕ → Set ℝ := fun (x9 : ℕ) => {x10 : ℝ | ∃ (x11 : ℕ) (x12 : ℕ), (1 : ℕ) ≤ x11 ∧ x11 ≤ x7 x9 ∧ x12 ≤ x11 ∧ x12.Coprime x11 ∧ |x10 - (↑x12 : ℝ) / (↑x11 : ℝ)| ≤ (↑(x8 x9) : ℝ) / ((↑x11 : ℝ) * (↑x9 : ℝ))}; have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ x4 x10 ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - (↑x13 : ℝ) / (↑x12 : ℝ)| ≤ (↑(x8 x10) : ℝ) / ((↑x12 : ℝ) * (↑x10 : ℝ))}; have x11 : ℕ → Set ℝ := fun (x11 : ℕ) => x10 x11 \ x5 x11; have x12 : ℕ → Set ℝ := fun (x12 : ℕ) => (x9 x12 \ x5 x12) \ x11 x12; have x13 : ℕ → Set ℝ := fun (x13 : ℕ) => {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x7 x13 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑(x4 x13) : ℝ) * (↑x13 : ℝ) ^ (1 / 6 : ℝ) / ((↑x15 : ℝ) * (↑x13 : ℝ))}; have x14 : ℕ → Set ℝ → ℝ := fun (x14 : ℕ) (x15 : Set ℝ) => (∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), x15.indicator (x6 x14) x16).re; have x15 : (ℕ → Set ℝ) → Prop := fun (x15 : ℕ → Set ℝ) => ∀ (x16 : ℝ), (0 : ℝ) < x16 → ∃ (x18 : ℕ), ∀ (x19 : ℕ), x18 ≤ x19 → Even x19 → -(x16 / (2 : ℝ) * (↑x19 : ℝ)) ≤ x14 x19 (x15 x19); x15 fun (x16 : ℕ) => (x12 x16 ∩ x13 x16) \ x10 x16)

theorem frozenGoal_of_middle
    (hInterior : interiorRemainderFloor) :
    frozenGoal := by
  have hMiddle := Conjectures.Cuts.Cut20e26a8b03dd7de3402dd59c
    (signedMiddleRemainder_of_interior hInterior)
    middleModelFloor
  have hInner := Conjectures.Cuts.Cutcc604e9f57dd2ec952d74370 hMiddle highBandFloor
  unfold frozenGoal
  intro w E S Q narrow f Q₁ H wide lowWide lowPart remainder inner J floor e he
  obtain ⟨N, hN⟩ := hInner (e / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn hEven
  have hmask : (remainder n ∩ inner n) \ lowWide n = remainder n ∩ inner n := by
    ext t
    change (((t ∈ wide n ∧ t ∉ narrow n) ∧ t ∉ (lowWide n \ narrow n)) ∧
      t ∈ inner n) ∧ t ∉ lowWide n ↔
      ((t ∈ wide n ∧ t ∉ narrow n) ∧ t ∉ (lowWide n \ narrow n)) ∧ t ∈ inner n
    simp only [Set.mem_sdiff]
    tauto
  change -(e / 2 * (n : ℝ)) ≤ J n ((remainder n ∩ inner n) \ lowWide n)
  rw [hmask]
  exact hN n hn hEven

end

end GoldbachFrozenAssembly


namespace GoldbachInteriorAudit.FrozenArcs

open Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin PacketCorrectionPartition
open scoped Interval Topology

/-- Primitive nonvanishing only in the exact near window and conductor range
used by the frozen interior arcs. -/
def frozenPrimitiveNearNonvanishing (n : ℕ) : Prop :=
  ∀ (r : ℕ) [NeZero r], r ≤ upperStart n →
    ∀ (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ z : ℂ, near n (PacketCanonicalDiscrepancy.cutoff n) r z → regularizedL χ z ≠ 0

private theorem frozen_near_arcPart_zero {n q : ℕ} (hq₀ : 0 < q) (hq : q ≤ upperStart n)
    (hFree : frozenPrimitiveNearNonvanishing n) (a : ℕ) (β : ℝ) :
    arcPart n q a (near n (PacketCanonicalDiscrepancy.cutoff n)) β = 0 := by
  let _ : NeZero q := ⟨hq₀.ne'⟩
  rw [arcPart, dite_eq_right hq₀.ne', correctionOn_eq_primitive_profiles,
    PacketNearModeExpansion.sum_prefixBlocks_toFinset]
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro χ _
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hCap := (Nat.le_of_dvd hq₀ χ.conductor_dvd_level).trans hq
  have hPrim := χ.primitiveCharacter_isPrimitive
  have hEmpty : blockZerosOn χ.primitiveCharacter p (near n (PacketCanonicalDiscrepancy.cutoff n)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_, _, hZero, hNear⟩ :=
      (mem_blockZerosOn χ.primitiveCharacter p (near n (PacketCanonicalDiscrepancy.cutoff n)) z).mp hz
    rw [(DirichletCharacter.isPrimitive_def χ.primitiveCharacter).mp hPrim] at hNear
    exact hFree χ.conductor hCap χ.primitiveCharacter hPrim z hNear hZero
  simp only [primitiveBlockTermOn, blockTermOn, hEmpty, sum_empty, mul_zero]

theorem signedNearDifference_eq_zero_of_primitive_near_nonvanishing {n : ℕ}
    (hFree : frozenPrimitiveNearNonvanishing n) : signedNearDifference n = 0 := by
  unfold signedNearDifference
  have hZero (t : ℝ) : (∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (selectedArc n q a).indicator (nearIntegrand n q a) t) = 0 := by
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro a _
    by_cases hBand : q ∈ Ioc (lowerEnd n) (upperStart n)
    · have hArc (β : ℝ) := frozen_near_arcPart_zero
        (show 0 < q from (mem_Icc.mp hq).1) (mem_Ioc.mp hBand).2 hFree a β
      simp [nearIntegrand, nearModel, poleIntegrand, hArc]
    · simp [selectedArc, hBand]
  simp_rw [hZero]
  exact intervalIntegral.integral_zero

theorem frozen_difference_small_of_eventual_primitive_near_nonvanishing
    (hFree : ∀ᶠ n : ℕ in atTop, frozenPrimitiveNearNonvanishing n)
    (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ‖frozenActual n - frozenPrincipal n‖ ≤ e * (n : ℝ) := by
  filter_upwards [hFree, frozen_near_approximation e he] with n hn hApprox
  simpa only [signedNearDifference_eq_zero_of_primitive_near_nonvanishing hn, sub_zero] using hApprox

/-- A constant zero-free gap for the nonprincipal primitive L-functions.
The trivial character uses the existing exact near-region nonvanishing theorem. -/
def uniformPrimitiveNonprincipalGap : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
    χ.IsPrimitive → χ ≠ 1 → ∀ z : ℂ, 1 - δ < z.re → z.re ≤ 1 → χ.LFunction z ≠ 0

private theorem frozen_realGap_tendsto_zero :
    Tendsto realGap atTop (𝓝 (0 : ℝ)) := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLog).const_mul (3000 : ℝ)
  simp only [mul_zero] at h
  convert h using 1
  ext n
  simp only [Function.comp_def, id_eq, realGap, mul_div_assoc]

theorem eventual_primitive_near_nonvanishing_of_uniform_gap
    (hGap : uniformPrimitiveNonprincipalGap) :
    ∀ᶠ n : ℕ in atTop, frozenPrimitiveNearNonvanishing n := by
  classical
  obtain ⟨δ, hδ, hFree⟩ := hGap
  filter_upwards [(tendsto_order.1 frozen_realGap_tendsto_zero).2 _ hδ,
    eventually_upper_le_contour_cutoff,
    PacketSmallOddPrincipalQuadratic.eventually_principal_or_quadratic_no_near_zero 0]
    with n hSmall hUpper hPrincipal
  intro r _ hr χ hPrim z hz
  by_cases hχ : χ = 1
  · have hr₁ : r = 1 := by
      have hLevel := (DirichletCharacter.isPrimitive_def χ).mp hPrim
      rw [hχ, DirichletCharacter.conductor_one] at hLevel
      exact hLevel.symm
    have hOdd : PacketPrincipal.poleOddPart r ≤ PacketPrincipal.poleLog n ^ (0 : ℕ) := by
      rw [hr₁, pow_zero]
      norm_num [PacketPrincipal.poleOddPart]
    exact hPrincipal r (hr.trans hUpper) hOdd χ hPrim (Or.inl hχ) z hz
  · by_cases hRe : z.re ≤ 1
    · have hNear : 1 - δ < z.re := by linarith only [hz.2, hSmall]
      simpa only [regularizedL, hχ, ite_false] using hFree r χ hPrim hχ z hNear hRe
    · exact regularizedL_ne_zero_right χ (lt_of_not_ge hRe)

end GoldbachInteriorAudit.FrozenArcs

namespace GoldbachFrozenAssembly

open Filter GoldbachInteriorAudit.FrozenArcs

theorem frozenGoal_of_eventual_primitive_near_nonvanishing
    (hFree : ∀ᶠ n : ℕ in atTop, frozenPrimitiveNearNonvanishing n) : frozenGoal := by
  apply frozenGoal_of_middle
  intro e he
  filter_upwards [frozen_difference_small_of_eventual_primitive_near_nonvanishing hFree e he]
    with n hn
  intro _
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hn)).1

theorem frozenGoal_of_uniform_primitive_nonprincipal_gap
    (hGap : uniformPrimitiveNonprincipalGap) : frozenGoal :=
  frozenGoal_of_eventual_primitive_near_nonvanishing
    (eventual_primitive_near_nonvanishing_of_uniform_gap hGap)

end GoldbachFrozenAssembly




namespace GoldbachFrozenAssembly

open GoldbachInteriorAudit.FrozenArcs

theorem frozenGoal_of_199_div_200_nonvanishing
    (nonvanishing : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ z : ℂ, (199 / 200 : ℝ) < z.re → χ.LFunction z ≠ 0) :
    frozenGoal := by
  apply frozenGoal_of_uniform_primitive_nonprincipal_gap
  refine ⟨1 / 200, by norm_num, ?_⟩
  intro q hq χ _hPrimitive hχ z hz _hUpper
  exact nonvanishing q χ hχ z (by linarith only [hz])

end GoldbachFrozenAssembly

namespace GoldbachFrozenAssembly

open GoldbachInteriorAudit.FrozenArcs

/-- The unchanged frozen statement follows from the split-prime outside moment
at every primitive nonprincipal character in the smaller fixed right strip. -/
theorem frozenGoal_of_split_outside_moment
    (hMoment : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ z : ℂ, (599 / 600 : ℝ) < z.re → z.re ≤ 1 →
        ∃ S : Finset (Ideal OAI.ActualEisensteinCubic.O),
          (∀ P ∈ S, Prime P) ∧
          ∃ hLambda : (Ideal.span {OAI.ConcretePrimeRowBridge.goodLambda} :
              Ideal OAI.ActualEisensteinCubic.O) ∈ S,
            GoldbachSplitUndampedSample.SplitOutsideMeanSquare χ S hLambda
              (GoldbachCompactMellin.weight z)) :
    frozenGoal := by
  apply frozenGoal_of_uniform_primitive_nonprincipal_gap
  refine ⟨1 / 600, by norm_num, ?_⟩
  intro q hq χ hPrimitive hNonprincipal z hz hUpper
  have hLower : (599 / 600 : ℝ) < z.re := by linarith only [hz]
  obtain ⟨S, hS, hLambda, hMean⟩ := hMoment q χ hPrimitive hNonprincipal z hLower hUpper
  exact GoldbachSplitUndampedSample.nonvanishing_of_split_mean_square
    χ hNonprincipal S hS hLambda z hLower hMean

end GoldbachFrozenAssembly

namespace GoldbachFrozenAssembly

open OAI OAI.ConcretePrimeRowBridge
open scoped Classical ContDiff

/-- The row bound stated entirely in the forms used by the actual outside-ideal
proof and the compact test functions. -/
def StockSplitOutsideMoment : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ), Function.support W ⊆ Set.Icc 1 2 → ContDiff ℝ ∞ W →
    ∃ S : Finset (Ideal O), (∀ P ∈ S, Prime P) ∧
      ∃ hLambda : (Ideal.span {goodLambda} : Ideal O) ∈ S,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ) (Z : ℝ), 1 ≤ Z → 2 * Z ≤ (D : ℝ) →
          ∀ T : Finset O,
            (∀ z ∈ T, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Z ^ (1 + 1 / 15 : ℝ)) →
            (∀ z ∈ T, z ≠ 0) →
            (∑ z ∈ T, ‖idealRowSum (outsideIdealsUpTo S D) (outsideIdealsUpTo_ne_bot S D)
              (outsideIdealsUpTo_good S D (badPrime_cover_of_lambdaIdeal_mem S hLambda))
              χ (fun n => W ((n : ℝ) / Z)) z‖ ^ 2) ≤
              C * Z * Z ^ (1 + 1 / 15 : ℝ) * Z ^ (21 / 200 : ℝ)

theorem frozenGoal_of_stock_split_outside_moment
    (hStock : StockSplitOutsideMoment) : frozenGoal := by
  apply frozenGoal_of_split_outside_moment
  intro q hq χ _ _ z _ _
  have hSupport : Function.support (GoldbachCompactMellin.weight z) ⊆ Set.Icc 1 2 := by
    intro y hy
    constructor
    · exact le_of_not_gt (fun h => hy (GoldbachCompactMellin.weight_support z y (Or.inl h.le)))
    · exact le_of_not_gt (fun h => hy (GoldbachCompactMellin.weight_support z y (Or.inr h.le)))
  exact hStock q χ (GoldbachCompactMellin.weight z) hSupport (GoldbachCompactMellin.weight_smooth z)

end GoldbachFrozenAssembly

#print axioms GoldbachFrozenAssembly.frozenGoal_of_stock_split_outside_moment
