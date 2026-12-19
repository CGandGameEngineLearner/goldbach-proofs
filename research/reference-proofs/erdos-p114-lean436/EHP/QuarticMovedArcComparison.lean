module

public import EHP.QuarticShortArcFamily
public import EHP.Deformation.InteriorCriticalImage
public import EHP.Deformation.FlowRestart

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric MeasureTheory
open scoped Topology ENNReal

namespace EHP

/-- Reversing the autonomous Möbius flow covers every polynomial with
the prescribed moved-interval critical values, not just a preselected family. -/
theorem quartic_moved_arc_normalized_strict (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree = 4) (hc : IsCentered G)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/72)
    (hcv : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ))
    (hminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G)
    (hplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G)
    (σ : ℂ) (hpow : σ^4 = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial G σ) < length (model 4) := by
  let β : ℂ := (τ:ℂ)*I
  have hβ : ‖β‖ < 1 := by
    simp only [β, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hτ]
    linarith
  have hβneg : -β ∈ ball (0:ℂ) 1 := by simpa only [mem_ball, dist_zero_right, norm_neg] using hβ
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hunit (ζ : ℂ) (hζ : IsCriticalPoint G ζ) : ‖G.eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hcv ζ hζ
    rw [he]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  obtain ⟨H, hH0, hH, hdH⟩ := exists_global_mobius_polynomial_flow 4 (by norm_num)
    G hG hd hc hunit
  have himage := unit_disk_mobius_critical_values_image 4 (by norm_num) H hH hdH
    (by simpa only [hH0] using hunit) (-β) (by simpa only [norm_neg] using hβ)
  rw [hH0] at himage
  have hreal (ζ : ℂ) (hζ : IsCriticalPoint (H (-β)) ζ) :
      ∃ r : ℝ, |r| ≤ 1 ∧ (H (-β)).eval ζ = (r:ℂ) := by
    have hw : (H (-β)).eval ζ ∈ criticalValues (H (-β)) := ⟨ζ, hζ, rfl⟩
    rw [himage] at hw
    obtain ⟨v, ⟨η, hη, hev⟩, he⟩ := hw
    obtain ⟨r, hr, her⟩ := hcv η hη
    have hv : v = mobius β (r:ℂ) := hev.symm.trans her
    rw [hv, mobius_inverse (imaginary_mobius_real_no_pole τ r)] at he
    exact ⟨r, hr, he.symm⟩
  have hepoints (r : ℝ) (hr : mobius β (r:ℂ) ∈ criticalValues G) :
      (r:ℂ) ∈ criticalValues (H (-β)) := by
    rw [himage]
    exact ⟨mobius β (r:ℂ), hr, mobius_inverse (imaginary_mobius_real_no_pole τ r)⟩
  have hdiam : diam (criticalValues (H (-β))) = 2 := by
    apply le_antisymm
    · apply diam_le_of_forall_dist_le (by norm_num)
      rintro x ⟨ζ, hζ, rfl⟩ y ⟨η, hη, rfl⟩
      obtain ⟨r, hr, her⟩ := hreal ζ hζ
      obtain ⟨s, hs, hes⟩ := hreal η hη
      dsimp only
      rw [her, hes, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub r s).trans (by linarith)
    · have hh := dist_le_diam_of_mem
        (criticalValues_finite (H (-β)) (by rw [(hH _ hβneg).2.1]; norm_num)).isCompact.isBounded
        (hepoints (-1) (by simpa [β] using hminus)) (hepoints 1 (by simpa [β] using hplus))
      norm_num [dist_eq_norm] at hh
      exact hh
  have hunit0 (ζ : ℂ) (hζ : IsCriticalPoint (H (-β)) ζ) : ‖(H (-β)).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hreal ζ hζ
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using hr
  obtain ⟨F, hF0, hF, hdF⟩ := exists_global_mobius_polynomial_flow 4 (by norm_num)
    (H (-β)) (hH _ hβneg).1 (hH _ hβneg).2.1 (hH _ hβneg).2.2 hunit0
  have hback : F β = G := (mobius_flow_restart 4 (by norm_num) F H
    (fun z hz => ⟨(hF z hz).1, (hF z hz).2.1⟩)
    (fun z hz => ⟨(hH z hz).1, (hH z hz).2.1⟩) hdF hdH β hβ hF0).trans hH0
  have hh := quartic_short_arc_family_strict F hF hdF
    (by simpa only [hF0] using hreal) (by simpa only [hF0] using hdiam)
    τ hτ hsmall σ hpow
  change length (shortArcNormalizedPolynomial (F β) σ) < _ at hh
  rwa [hback] at hh

end EHP
