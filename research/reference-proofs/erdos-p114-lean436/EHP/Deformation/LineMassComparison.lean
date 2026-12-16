module

public import EHP.Deformation.MeanLineDeficit
public import EHP.UniversalMassBound

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal

namespace EHP

theorem compact_diameter_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    simpa only [Set.mem_ofPred_eq, dist_eq_norm] using! hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)

/-- Quantitative line bounds are retained, rather than discarded, in the
circle mass inequality. This step applies in every degree. -/
theorem length_add_critical_diameter_le_of_line_bound
    (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (hL : 0 ≤ L)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree = n → IsCentered p →
      (∃ v₁ ∈ criticalValues p, ∃ v₂ ∈ criticalValues p, v₁ ≠ v₂) →
      ∀ w₀ u : ℂ, ‖u‖ = 1 →
        criticalValues p ⊆ range (fun t : ℝ => w₀ + u * (t : ℂ)) →
        L * (Metric.diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹ ≤ affineLineDeficit p w₀ u)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    length p + ENNReal.ofReal (L * (Metric.diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹) ≤
      ENNReal.ofReal (mobiusUniversalBound n) := by
  have hnpos : 0 < p.natDegree := by rw [hd]; omega
  by_cases hdiam : Metric.diam (criticalValues p) = 0
  · simpa only [hdiam, zero_div, Real.zero_rpow (show (n : ℝ)⁻¹ ≠ 0 by
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))), mul_zero,
      ENNReal.ofReal_zero, add_zero] using length_le_mobiusUniversalBound n hn p hp hd
  obtain ⟨v₁, hv₁, v₂, hv₂, hdist⟩ := compact_diameter_pair (criticalValues p)
    (criticalValues_finite p hnpos).isCompact (criticalValues_nonempty_of_two_le p (by rw [hd]; exact hn))
  have hne : v₁ ≠ v₂ := by
    intro he
    apply hdiam
    simpa only [he, sub_self, norm_zero] using hdist.symm
  obtain ⟨F, hF0, hF, hder⟩ := exists_global_mobius_polynomial_flow n hn p hp hd hc
    (fun ζ hζ => (hcv ζ hζ).le)
  have hcvF : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1 := by simpa only [hF0] using hcv
  have Hmass := mobius_boundary_mass_bound n hn F hF hder hcvF
  have Hmean := mean_boundary_deficit_of_line_bound n hn L hL hline F hF hder hcvF
    v₁ v₂ (by simpa only [hF0] using hv₁) (by simpa only [hF0] using hv₂) hne
  rw [hdist] at Hmean
  have Hdrop : length (F 0) + (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤
      ENNReal.ofReal (mobiusUniversalBound n) := by
    have hbase : length (F 0) ≤ length (F 0) +
        (∑' k : ℕ, ENNReal.ofReal
          (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1))) :=
      le_add_right le_rfl
    exact (add_le_add hbase le_rfl).trans Hmass
  have H := (add_le_add (le_refl (length (F 0))) Hmean).trans Hdrop
  simpa only [hF0] using H

end EHP
