module

public import EHP.Deformation.MobiusCriticalCluster
public import EHP.CircleLocalLength

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal ComplexConjugate BigOperators

namespace EHP

theorem unitCircle_closedBall_length_le (v : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (sphere (0 : ℂ) 1 ∩ closedBall v R) ≤ ENNReal.ofReal (2 * Real.pi * R) := by
  have he : lemniscate (X : ℂ[X]) = sphere (0 : ℂ) 1 := by
    ext z; simp only [mem_lemniscate, eval_X, mem_sphere, dist_zero_right]
  simpa only [he, natDegree_X, Nat.cast_one, mul_one] using
    lemniscate_length_in_closedBall (X : ℂ[X]) monic_X (by simp) v R hR

def poleDirectionNeighborhoods (S : Finset ℂ) (R : ℝ) : Set ℂ :=
  ⋃ v ∈ S, sphere (0 : ℂ) 1 ∩ closedBall (conj v) R

theorem measurableSet_poleDirectionNeighborhoods (S : Finset ℂ) (R : ℝ) :
    MeasurableSet (poleDirectionNeighborhoods S R) := by
  classical
  exact S.finite_toSet.measurableSet_biUnion (fun _ _ =>
    isClosed_sphere.measurableSet.inter isClosed_closedBall.measurableSet)

theorem poleDirectionNeighborhoods_length_le (S : Finset ℂ) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (poleDirectionNeighborhoods S R) ≤
      ENNReal.ofReal (2 * Real.pi * S.card * R) := by
  calc
    _ ≤ ∑ v ∈ S, μH[1] (sphere (0 : ℂ) 1 ∩ closedBall (conj v) R) :=
      measure_biUnion_finset_le S _
    _ ≤ ∑ _v ∈ S, ENNReal.ofReal (2 * Real.pi * R) :=
      Finset.sum_le_sum (fun v _ => unitCircle_closedBall_length_le (conj v) R hR)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [show (S.card : ℝ≥0∞) = ENNReal.ofReal (S.card : ℝ) by simp,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem unit_direction_pole_distance (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ξ v : ℂ) (hξ : ‖ξ‖ = 1) (hv : ‖v‖ = 1) :
    dist ξ (conj v) ≤ ‖1 - (r : ℂ) * ξ * v‖ + (1 - r ^ 2) := by
  have hvc : v * conj v = 1 := by rw [mul_conj, normSq_eq_norm_sq, hv]; norm_num
  have hcv : conj v * v = 1 := by simpa only [mul_comm] using hvc
  have he : (ξ - conj v) * v = ξ * v - 1 := by rw [sub_mul, hcv]
  have hdist : dist ξ (conj v) = ‖1 - ξ * v‖ := by
    rw [dist_eq_norm, ← mul_one ‖ξ - conj v‖, ← hv, ← norm_mul, he, norm_sub_rev]
  have hsplit : 1 - ξ * v = (1 - (r : ℂ) * ξ * v) + ((r : ℂ) - 1) * ξ * v := by ring
  rw [hdist, hsplit]
  have hh := norm_add_le (1 - (r : ℂ) * ξ * v) (((r : ℂ) - 1) * ξ * v)
  have habs : |r - 1| = 1 - r := by rw [abs_of_nonpos (by linarith)]; ring
  have hn : ‖((r : ℂ) - 1) * ξ * v‖ = 1 - r := by
    rw [norm_mul, norm_mul, hξ, hv, mul_one, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, habs]
  rw [hn] at hh
  nlinarith [sq_nonneg r]

/-- The exceptional parameters are confined to finitely many shrinking
arcs. No assumption about distinct critical values is required. -/
theorem exists_exceptional_direction_support (n : ℕ) (hn : 2 ≤ n) :
    ∃ R : ℝ, 0 < R ∧ ∀ F : ℂ → ℂ[X],
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) →
      ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ ξ : ℂ, ‖ξ‖ = 1 →
      length (model n) < length
        (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
          (circleNormalizationScale n ((r : ℂ) * ξ))) →
      ∃ v ∈ criticalValues (F 0), dist ξ (conj v) ≤ R * (1 - r ^ 2) := by
  obtain ⟨K, hK, hcomp⟩ := exists_normalized_comparison_outside_poles n hn
  refine ⟨K + 1, by linarith, ?_⟩
  intro F hF hd hcv r hr hr1 ξ hξ hbad
  have hnorm : ‖(r : ℂ) * ξ‖ = r := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hξ, mul_one]
  have hβ : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, hnorm] using hr1
  have hfail : ¬ ∀ v ∈ criticalValues (F 0),
      K * (1 - ‖(r : ℂ) * ξ‖ ^ 2) ≤ ‖1 - ((r : ℂ) * ξ) * v‖ := by
    intro hden
    exact (not_le_of_gt hbad) (hcomp F hF hd hcv _ hβ hden)
  push Not at hfail
  obtain ⟨v, hv, hsmall⟩ := hfail
  have hvnorm : ‖v‖ = 1 := by obtain ⟨ζ, hζ, rfl⟩ := hv; exact hcv ζ hζ
  have H := unit_direction_pole_distance r hr hr1.le ξ v hξ hvnorm
  rw [hnorm] at hsmall
  refine ⟨v, hv, ?_⟩
  nlinarith

end EHP
