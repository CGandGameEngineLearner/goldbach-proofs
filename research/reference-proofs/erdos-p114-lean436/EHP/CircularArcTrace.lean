module

public import EHP.CircularArcCoefficientArea
public import EHP.SmallDegreeChordCoefficients
public import EHP.DiameterChordDisk

@[expose] public section
noncomputable section

open Complex Polynomial Metric Set Finset
open scoped InnerProductSpace Topology BigOperators

namespace EHP
open Certificates.ExteriorTrace

/-- A set of unit critical values of half-diameter at most 6/7 has
a common lower bound on their projection in the direction of a
diameter chord's midpoint. The bound includes its two endpoints. -/
theorem critical_circle_arc_projection (p : ℂ[X]) (hn : 2≤p.natDegree)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (δ : ℝ) (hδ : δ=diam (criticalValues p)/2) (hp : 0<δ) (hb : δ≤6/7)
    (C : ℝ) (hC : 0≤C) (hsq : C^2+δ^2≤1) :
    ∃ u : ℂ, ‖u‖=1 ∧ ∀ ζ, IsCriticalPoint p ζ → C ≤ ⟪p.eval ζ,u⟫_ℝ := by
  obtain ⟨c, hmid, hball⟩ := unit_circle_diameter_disk_of_sq_lt_three (criticalValues p)
    (criticalValues_finite p (by omega)).isCompact (criticalValues_nonempty_of_two_le p hn)
    (by rintro v ⟨ζ,hζ,rfl⟩; exact hu ζ hζ) (by
      have he : diam (criticalValues p)=2*δ := by linarith only [hδ]
      rw [he,mul_pow]
      have h := pow_le_pow_left₀ hp.le hb 2
      linarith only [h])
  rw [←hδ] at hmid hball
  have hc : 0<‖c‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg c)
    rw [hz] at hmid
    have h' := pow_le_pow_left₀ hp.le hb 2
    linarith only [hmid,h']
  let u := ‖c‖⁻¹ • c
  have hunit : ‖u‖=1 := by
    rw [show ‖u‖=‖(‖c‖⁻¹:ℝ)‖*‖c‖ by exact norm_smul _ _,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_cancel₀ hc.ne']
  have he : ‖c‖ • u=c := by simp [u,hc.ne']
  have hl : C≤‖c‖ := (sq_le_sq₀ hC hc.le).mp (by linarith only [hmid,hsq])
  refine ⟨u,hunit,fun ζ hζ => hl.trans ?_⟩
  apply (shifted_chord_disk_geometry u _ _ δ hunit (hu ζ hζ) hc hp hmid ?_).1
  rw [he]
  exact hball _ ⟨ζ,hζ,rfl⟩

private theorem norm_of_laurent_first_moment (n : ℕ) (hn : 2≤n) (R : (ℕ → ℂ) → ℂ)
    (htrace : LaurentFirstMoment n R)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (u : ℂ) (hu : ‖u‖=1) (C T : ℝ)
    (hproj : ∀ ζ, IsCriticalPoint p ζ → C ≤ ⟪p.eval ζ,u⟫_ℝ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t)
    (hR : ‖R (fun j => PowerSeries.coeff j (analyticTaylorSeries g))‖≤T) :
    ((1-(n:ℝ)⁻¹)/2)*C-T ≤ ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖ := by
  obtain ⟨ζ,hζ,hcoef⟩ := htrace p hp hd hc g H hg0 hga hg hH0 hHa hH
  let e := R (fun j => PowerSeries.coeff j (analyticTaylorSeries g))
  have hs : ∑ _i : Fin (n-1), C ≤ ∑ i, ⟪p.eval (ζ i),u⟫_ℝ :=
    sum_le_sum fun i _ => hproj (ζ i) (hζ i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hs
  have hm := mul_le_mul_of_nonneg_left hs (show 0≤1/(2*n:ℝ) by positivity)
  have hfac : 1/(2*n:ℝ)*(((n:ℝ)-1)*C)=((1-(n:ℝ)⁻¹)/2)*C := by
    have hn₀ : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [hfac] at hm
  have he := (abs_le.mp (abs_real_inner_le_norm e u)).1
  rw [hu,mul_one] at he
  have hinner := real_inner_le_norm (iteratedDeriv n H 0/(n.factorial:ℂ)) u
  rw [hu,mul_one] at hinner
  conv_lhs at hinner => rw [hcoef,inner_add_left,real_inner_smul_left,sum_inner]
  change ‖e‖≤T at hR
  change 1/(2*n:ℝ)*(∑ i, ⟪p.eval (ζ i),u⟫_ℝ)+⟪e,u⟫_ℝ ≤ _ at hinner
  linarith only [hm,he,hR,hinner]

/-- Lower bound on the actual degree-n coefficient in the exterior
Jacobian square root, retaining the first moment of the critical
values and the circular-arc estimate for the remainder. -/
theorem circular_arc_nth_coefficient_lower (n : ℕ) (K : ℝ)
    (hnK : (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hunit : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (u : ℂ) (hu : ‖u‖=1) (C r s : ℝ)
    (hr : 0<r) (hr1 : r<1) (hs : 0<s) (hs1 : s≤1)
    (hchord : 2-2*C≤4*r^2) (hcube : 2*r^3≤s^3)
    (hproj : ∀ ζ, IsCriticalPoint p ζ → C ≤ ⟪p.eval ζ,u⟫_ℝ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    ((1-(n:ℝ)⁻¹)/2)*C-K*s ≤ ‖iteratedDeriv n H 0/(n.factorial:ℂ)‖ := by
  have hv (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-u‖≤2*r := by
    refine ⟨hunit ζ hζ,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    rw [norm_sub_sq_real, hunit ζ hζ,hu]
    linarith only [hchord,hproj ζ hζ]
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hgp : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t) = 1 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds h0) (fun t ht => hg t ht)
  rcases hnK with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply norm_of_laurent_first_moment 6 (by decide) _ sextic_laurent_first_moment
      p hp hd hc u hu C _ hproj g H hg0 hga hg hH0 hHa hH
    exact sextic_laurent_remainder_on_arc p hp hd hc u hu r s hr hr1 hs hs1 hcube
      hv g hg0 (hga 0 h0) hgp
  · apply norm_of_laurent_first_moment 7 (by decide) _ septic_laurent_first_moment
      p hp hd hc u hu C _ hproj g H hg0 hga hg hH0 hHa hH
    exact septic_laurent_remainder_on_arc p hp hd hc u hu r s hr hr1 hs hs1 hcube
      hv g hg0 (hga 0 h0) hgp

end EHP
