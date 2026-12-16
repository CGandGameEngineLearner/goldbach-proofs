module

public import EHP.ShortArcLineTransfer
public import EHP.Deformation.InteriorCriticalImage
public import EHP.Deformation.FlowRestart

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric MeasureTheory
open scoped Topology ENNReal

namespace EHP

/-- Comparison after deforming a normalized polynomial whose critical
values lie in the real unit interval and have diameter two. -/
def ShortArcFamilyStrict (n : ℕ) (τ : ℝ) : Prop :=
  ∀ (F : ℂ → ℂ[X]),
    (∀ β∈ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β)) →
    (∀ j β, β∈ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β) →
    (∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r|≤1 ∧ (F 0).eval ζ=(r:ℂ)) →
    diam (criticalValues (F 0))=2 → ∀ σ : ℂ, σ^n=((2*τ:ℝ):ℂ)*I →
    length (shortArcNormalizedPolynomial (F ((τ:ℂ)*I)) σ) < length (model n)

/-- Reversing the autonomous Möbius flow covers every polynomial with
the prescribed moved-interval critical values, not just a preselected family. -/
theorem moved_arc_strict_of_real_family (n : ℕ) (hn : 2≤n)
    (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree = n) (hc : IsCentered G)
    (τ : ℝ) (hτ : 0 < τ) (ht : τ < 1) (hfamily : ShortArcFamilyStrict n τ)
    (hcv : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ))
    (hminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G)
    (hplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G)
    (σ : ℂ) (hpow : σ^n = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial G σ) < length (model n) := by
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
  obtain ⟨H, hH0, hH, hdH⟩ := exists_global_mobius_polynomial_flow n (by omega)
    G hG hd hc hunit
  have himage := unit_disk_mobius_critical_values_image n (by omega) H hH hdH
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
        (criticalValues_finite (H (-β)) (by rw [(hH _ hβneg).2.1]; omega)).isCompact.isBounded
        (hepoints (-1) (by simpa [β] using hminus)) (hepoints 1 (by simpa [β] using hplus))
      norm_num [dist_eq_norm] at hh
      exact hh
  have hunit0 (ζ : ℂ) (hζ : IsCriticalPoint (H (-β)) ζ) : ‖(H (-β)).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hreal ζ hζ
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using hr
  obtain ⟨F, hF0, hF, hdF⟩ := exists_global_mobius_polynomial_flow n (by omega)
    (H (-β)) (hH _ hβneg).1 (hH _ hβneg).2.1 (hH _ hβneg).2.2 hunit0
  have hback : F β = G := (mobius_flow_restart n (by omega) F H
    (fun z hz => ⟨(hF z hz).1, (hF z hz).2.1⟩)
    (fun z hz => ⟨(hH z hz).1, (hH z hz).2.1⟩) hdF hdH β hβ hF0).trans hH0
  have hh := hfamily F hF hdF (by simpa only [hF0] using hreal)
    (by simpa only [hF0] using hdiam) σ hpow
  change length (shortArcNormalizedPolynomial (F β) σ) < _ at hh
  rwa [hback] at hh

theorem moved_arc_strict_of_energy_error (n : ℕ) (hn : 6≤n)
    (L : ℝ) (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → L<lineDeficit p)
    (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree = n) (hc : IsCentered G)
    (τ : ℝ) (hτ : 0 < τ) (ht : τ ≤ 1/1000)
    (hmargin : shortArcLengthError n τ ≤ L)
    (hcv : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ))
    (hminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G)
    (hplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G)
    (σ : ℂ) (hpow : σ^n = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial G σ) < length (model n) := by
  refine moved_arc_strict_of_real_family n (by omega) G hG hd hc τ hτ (by linarith)
    ?_ hcv hminus hplus σ hpow
  intro F hF hdF hreal hdiam a ha
  have hf := hF 0 (mem_ball_self zero_lt_one)
  exact short_arc_family_strict_of_energy_error n hn F hF hdF hreal L
    (hline (F 0) hf.1 hf.2.1 hdiam hreal) τ hτ ht hmargin a ha

theorem moved_arc_strict_of_error (n : ℕ) (hn : 6≤n)
    (L : ℝ) (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → L<lineDeficit p)
    (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree = n) (hc : IsCentered G)
    (τ : ℝ) (hτ : 0 < τ) (ht : τ ≤ 1/1000)
    (hmargin : 64*(n:ℝ)^2*τ+8*(n:ℝ)*Real.sqrt n*τ^(1-(n:ℝ)⁻¹) ≤ L)
    (hcv : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ))
    (hminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G)
    (hplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G)
    (σ : ℂ) (hpow : σ^n = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial G σ) < length (model n) := by
  exact moved_arc_strict_of_energy_error n hn L hline G hG hd hc τ hτ ht
    ((shortArcLengthError_le_large n hn τ hτ ht).trans hmargin) hcv hminus hplus σ hpow

theorem moved_arc_strict_of_normalized_line_bound (n : ℕ) (hn : 6≤n)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → 3/4<lineDeficit p)
    (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree = n) (hc : IsCentered G)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/(128*(n:ℝ)^2))
    (hcv : ∀ ζ, IsCriticalPoint G ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ))
    (hminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G)
    (hplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G)
    (σ : ℂ) (hpow : σ^n = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial G σ) < length (model n) := by
  exact moved_arc_strict_of_error n hn (3/4) hline G hG hd hc τ hτ
    (hsmall.trans (degree_short_arc_cutoff_le n hn))
    (large_short_arc_error_cutoff n τ (by exact_mod_cast hn) hτ hsmall) hcv hminus hplus σ hpow

end EHP
