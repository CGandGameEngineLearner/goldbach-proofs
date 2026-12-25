module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.RangeEqMax

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SinCosTheory

theorem cosSinEqSin_2 (p : EuclideanPlane) (a b : ℝ) :
    ∫ θ in a..b, cosSin θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  unfold cosSin
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]

theorem cosSinEqZero_2 (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..2 * π, cosSin θ p = 0 := by
  simp [cosSinEqSin_2]

theorem cosSinEqMul (p : EuclideanPlane) : ∫ θ in (0 : ℝ)..π, cosSin θ p = 2 * p 1 := by
  rw [cosSinEqSin_2]; simp; ring

theorem cosSinEqMul_2 (p : EuclideanPlane) : ∫ θ in π..2 * π, cosSin θ p = -(2 * p 1) := by
  rw [cosSinEqSin_2]; simp; ring

theorem cosSinEqSin (d : EuclideanPlane) : ∃ φ : ℝ, ∀ θ, cosSin θ d = ‖d‖ * sin (θ - φ) := by
  let z : ℂ := ⟨d 1, -d 0⟩
  have hz : ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, normEqPow]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1 : ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2 : ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, cosSin]
  linear_combination -sin θ * h1 + cos θ * h2

theorem cosSinEqNorm (d : EuclideanPlane) (a : ℝ) : ∫ θ in a..a + π, |cosSin θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := cosSinEqSin d
  have hper : Function.Periodic (fun θ => |cosSin θ d|) π := fun θ => by
    simp only [cosSinIdentity_2, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have hcongrImpl : ∫ θ in φ..φ + π, |cosSin θ d| = ∫ θ in φ..φ + π, ‖d‖ * sin (θ - φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [hcongrImpl, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring

theorem maxEqSin (p q : EuclideanPlane) (a : ℝ) :
    ∫ θ in a..a + π, max (cosSin θ p) (cosSin θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have hmax : ∀ θ, max (cosSin θ p) (cosSin θ q) = (cosSin θ (p + q) + |cosSin θ (p - q)|) / 2 := fun θ => by
    rw [cosSinIdentity_3, cosSinIdentity]
    rcases le_total (cosSin θ p) (cosSin θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((continuousGtCosSin _).intervalIntegrable _ _)
    ((continuousGtCosSin _).abs.intervalIntegrable _ _), cosSinEqNorm, cosSinEqSin_2, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring

theorem maxEqDist (p q : EuclideanPlane) :
    ∫ θ in (0 : ℝ)..2 * π, max (cosSin θ p) (cosSin θ q) = 2 * dist p q := by
  have hc : Continuous fun θ => max (cosSin θ p) (cosSin θ q) :=
    (continuousGtCosSin p).max (continuousGtCosSin q)
  have h1 := maxEqSin p q 0
  have h2 := maxEqSin p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring

theorem mulEqIntegral_2 {K : Set EuclideanPlane} (hK : IsBounded K) (a : ℝ) :
    2 * sinInProof K = (∫ θ in a..a + π, valueEqZero_7 K θ) + ∫ θ in a + π..a + π + π, valueEqZero_7 K θ := by
  have hc := continuousInProof_3 hK
  have h := (periodicInProof K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), sinInProof, h, add_assoc,
    ← two_mul π]
  ring

theorem mulEqIntegral {K : Set EuclideanPlane} (hK : IsBounded K) :
    2 * sinInProof K = ∫ θ in (0 : ℝ)..0 + π, (valueEqZero_7 K θ + valueEqZero_7 K (θ + π)) := by
  have hc := continuousInProof_3 hK
  rw [mulEqIntegral_2 hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (valueEqZero_7 K) π]

theorem integralBound_4 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integralIdentity_10 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)

theorem mulLeIntegral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integralBound_4 hab continuous_const hf h

theorem addBound_65 {K K' : Set EuclideanPlane} (hK : IsBounded K) (hK' : IsBounded K') (p : EuclideanPlane) (δ : ℝ)
    (h : ∀ θ, valueEqZero_7 K θ ≤ valueEqZero_7 K' θ + cosSin θ p + δ) : sinInProof K ≤ sinInProof K' + π * δ := by
  have hc := continuousInProof_3 hK'
  have hp := continuousGtCosSin p
  have hint := integralBound_4 two_pi_pos.le (continuousInProof_3 hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), cosSinEqZero_2,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold sinInProof
  linarith

theorem subBound_13 {A B C D : Set EuclideanPlane} (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hD : IsBounded D) (h : ∀ θ, valueEqZero_7 A θ - valueEqZero_7 B θ ≤ valueEqZero_7 C θ - valueEqZero_7 D θ) : sinInProof A - sinInProof B ≤ sinInProof C - sinInProof D := by
  have hint := integralBound_4 two_pi_pos.le ((continuousInProof_3 hA).fun_sub (continuousInProof_3 hB))
    ((continuousInProof_3 hC).fun_sub (continuousInProof_3 hD)) fun θ _ => h θ
  rw [integral_sub ((continuousInProof_3 hA).intervalIntegrable _ _) ((continuousInProof_3 hB).intervalIntegrable _ _),
    integral_sub ((continuousInProof_3 hC).intervalIntegrable _ _) ((continuousInProof_3 hD).intervalIntegrable _ _)] at hint
  unfold sinInProof
  linarith

end ArithmeticProofFramework.FlatRealization.SinCosTheory
