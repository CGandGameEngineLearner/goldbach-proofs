module

public import EHP.CriticalClusterComparison
public import EHP.Deformation.NormalizedFlow

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

namespace EHP

theorem criticalValues_nonempty_of_two_le (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (criticalValues p).Nonempty := by
  have hd : 0 < p.derivative.natDegree := by rw [natDegree_derivative]; omega
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root p.derivative
    (natDegree_pos_iff_degree_pos.mp hd).ne'
  exact ⟨p.eval ζ, ζ, hζ, rfl⟩

theorem normalized_mobius_critical_value (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) (w : ℂ)
    (hw : w ∈ criticalValues
      (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β))) :
    ∃ v ∈ criticalValues (F 0),
      w + star β = ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hnorm : ‖β‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hβ
  obtain ⟨ha, hpow⟩ := circleNormalizationScale_spec n (by omega) β hnorm
  obtain ⟨ζ, hζ, rfl⟩ := hw
  have hz := (circleNormalizedPolynomial_critical (F β) β ζ _ ha.ne').mp hζ
  obtain ⟨η, hη, he⟩ := critical_value_of_mobius_flow n hn F (ball (0 : ℂ) 1)
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
    (fun t ht z hz => mobius_denominator_ne_zero (by simpa using ht)
      (hcv z ((mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega))).mp hz)).le)
    β hβ _ hz
  refine ⟨(F 0).eval η, ⟨η, hη, rfl⟩, ?_⟩
  have hpowc : (circleNormalizationScale n β : ℂ) ^ n =
      ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) := by exact_mod_cast hpow
  dsimp only
  rw [circleNormalizedPolynomial_eval, (hF β hβ).2.1, hpowc, he, sub_add_cancel]

theorem normalized_critical_values_in_ball (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) (R : ℝ) (hR : 0 < R)
    (hden : ∀ v ∈ criticalValues (F 0), (1 - ‖β‖ ^ 2) / R ≤ ‖1 - β * v‖) :
    criticalValues (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)) ⊆
      closedBall (-star β) R := by
  intro w hw
  obtain ⟨v, hv, he⟩ := normalized_mobius_critical_value n hn F hF hder hcv β hβ w hw
  have hvnorm : ‖v‖ = 1 := by obtain ⟨ζ, hζ, rfl⟩ := hv; exact hcv ζ hζ
  have hnorm : ‖β‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hβ
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have hdz : 0 < ‖1 - β * v‖ := norm_pos_iff.mpr (mobius_denominator_ne_zero hnorm hvnorm.le)
  have hb := (div_le_iff₀ hR).mp (hden v hv)
  simp only [mem_closedBall, dist_eq_norm, sub_neg_eq_add, he, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos ht, mobius, norm_div, hvnorm, mul_one_div]
  exact (div_le_iff₀ hdz).mpr (by nlinarith)

/-- Outside small denominator neighborhoods, the normalized polynomial is
in the already proved critical-cluster comparison region. -/
theorem exists_normalized_comparison_outside_poles (n : ℕ) (hn : 2 ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ F : ℂ → ℂ[X],
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) →
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) →
      (∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) →
      ∀ β ∈ ball (0 : ℂ) 1,
      (∀ v ∈ criticalValues (F 0), K * (1 - ‖β‖ ^ 2) ≤ ‖1 - β * v‖) →
      length (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)) ≤
        length (model n) := by
  obtain ⟨δ, hδ, hcomp⟩ := exists_critical_cluster_comparison n hn
  refine ⟨4 / δ, by positivity, ?_⟩
  intro F hF hd hcv β hβ hden
  obtain ⟨hp, hdeg, hc, hcrit⟩ := normalized_mobius_flow_spec n hn F hF hd hcv β hβ
  let q := circleNormalizedPolynomial (F β) β (circleNormalizationScale n β)
  have hball : criticalValues q ⊆ closedBall (-star β) (δ / 4) := by
    apply normalized_critical_values_in_ball n hn F hF hd hcv β hβ (δ / 4) (by positivity)
    intro v hv
    convert hden v hv using 1; field_simp
  have hdiam : diam (criticalValues q) < δ :=
    (diam_le_of_subset_closedBall (by positivity : 0 ≤ δ / 4) hball).trans_lt (by linarith)
  obtain ⟨v, hv⟩ := criticalValues_nonempty_of_two_le q (by rw [show q.natDegree = n from hdeg]; exact hn)
  have hvnorm : ‖v‖ = 1 := by obtain ⟨ζ, hζ, rfl⟩ := hv; exact hcrit ζ hζ
  exact (hcomp q hp hdeg hc v hv hvnorm hdiam).1

end EHP
