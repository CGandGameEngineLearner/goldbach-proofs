module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SubBound

@[expose] public section

open Finset Real
noncomputable section
namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.StarCondition
open FlatRealization FlatRealization.SinCosTheory

private theorem cosEqK (f : EuclideanPlane →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * cosSin θ p := by
  let z : ℂ := ⟨f !₂[1, 0], f !₂[0, 1]⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun p => ?_⟩
  have hp : p = p 0 • !₂[1, 0] + p 1 • !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f !₂[1, 0] := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f !₂[0, 1] := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, ← h0, ← h1, cosSin, smul_eq_mul, smul_eq_mul]
  ring

theorem pMemConvexHull {K : Set EuclideanPlane} (hK : K.Finite) {p : EuclideanPlane}
    (h : ∀ θ, ∃ q ∈ K, cosSin θ p ≤ cosSin θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hf, hu⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ K) (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hθ⟩ := cosEqK f
  obtain ⟨q, hq, hpq⟩ := h θ
  have := hf q (subset_convexHull ℝ K hq)
  rw [hθ] at this hu
  linarith [mul_le_mul_of_nonneg_left hpq hr]

theorem continuousGtRange (n : ℕ) (e : ℕ → EuclideanPlane) : Continuous fun θ => ∑ i ∈ range n, |cosSin θ (e i)| :=
  continuous_finsetSum _ fun i _ => (continuousGtCosSin (e i)).abs

theorem rangeIdentity_139 (n : ℕ) (e : ℕ → EuclideanPlane) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |cosSin θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ => (continuousGtCosSin (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => cosSinEqNorm (e i) 0

theorem continuousGtAdd {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) :
    Continuous fun θ => valueEqZero_7 K θ + valueEqZero_7 K (θ + π) :=
  (continuousInProof_3 hK).add ((continuousInProof_3 hK).comp (continuous_add_const π))

theorem rangeLeMul_4 {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) {n : ℕ} {e : ℕ → EuclideanPlane}
    (h : ∀ φ, ∑ i ∈ range n, |cosSin φ (e i)| ≤ 2 * (valueEqZero_7 K φ + valueEqZero_7 K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * sinInProof K := by
  have hint := integralBound_4 (a := 0) (b := 0 + π) (by linarith [pi_pos]) (continuousGtRange n e)
    (continuous_const.fun_mul (continuousGtAdd hK)) fun θ _ => h θ
  rw [rangeIdentity_139, intervalIntegral.integral_const_mul, ← mulEqIntegral hK] at hint
  linarith

theorem mulLeRange_2 {K : Set EuclideanPlane} (hK : Bornology.IsBounded K) {n : ℕ} {e : ℕ → EuclideanPlane} {δ : ℝ}
    (h : ∀ φ, 2 * (valueEqZero_7 K φ + valueEqZero_7 K (φ + π)) ≤ ∑ i ∈ range n, |cosSin φ (e i)| + δ) :
    2 * sinInProof K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hint := integralBound_4 (a := 0) (b := 0 + π) (by linarith [pi_pos])
    (continuous_const.fun_mul (continuousGtAdd hK)) ((continuousGtRange n e).fun_add continuous_const)
    fun θ _ => h θ
  rw [intervalIntegral.integral_add ((continuousGtRange n e).intervalIntegrable _ _) intervalIntegrable_const,
    rangeIdentity_139, intervalIntegral.integral_const_mul, ← mulEqIntegral hK,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.StarCondition
