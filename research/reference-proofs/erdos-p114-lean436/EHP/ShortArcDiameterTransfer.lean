module

public import EHP.MovedArcLineTransfer
public import EHP.MobiusArcDiameter
public import EHP.UnitCircleMobiusArc
public import EHP.ShortArcPolynomialInverse

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric
open scoped Topology ENNReal

namespace EHP

/-- Return from the normalized real interval to every centered unit-circle
configuration in the specified diameter range. -/
theorem short_arc_strict_of_chord_family (n : ℕ) (hn : 2≤n)
    (D : ℝ) (hsize : 2*D ≤ 32/625)
    (hfamily : ∀ τ : ℝ, 0 < τ → τ ≤ 1/72 → 2*τ/(1+τ^2) ≤ D → ShortArcFamilyStrict n τ)
    (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hsmall : diam (criticalValues p)/2≤D) :
    length p < length (model n) := by
  obtain ⟨u,hu,τ,hτ,hτs,hvals,hm,hplus⟩ :=
    compact_unit_circle_mobius_arc (criticalValues p)
      (criticalValues_finite p (by omega)).isCompact
      (criticalValues_nonempty_of_two_le p (by omega))
      (by rintro v ⟨ζ,hζ,rfl⟩; exact hcv ζ hζ) hpos
      (by linarith only [hsmall,hsize])
  have hch := mobius_arc_chord_le_diameter (criticalValues p)
    (criticalValues_finite p (by omega)).isCompact.isBounded u hu τ hτ hm hplus
  have hu0 : u≠0 := by intro he; simp [he] at hu
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (by omega : 0<n)
  have han : ‖a‖=1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by omega : n≠0)).mp
    rw [← norm_pow,ha,norm_inv,hu,inv_one]
  have ha0 : a≠0 := by intro he; simp [he] at han
  let q := affineNormalizedPolynomial p a 0
  have hq : q.Monic := affineNormalizedPolynomial_monic p hp a 0 ha0
  have hdq : q.natDegree=n := (affineNormalizedPolynomial_natDegree p a 0 ha0).trans hd
  have hcq : IsCentered q := affineNormalizedPolynomial_centered_zero p hc a ha0
  have hlq : length q=length p := affineNormalizedPolynomial_unit_length p a han
  have hqimage : criticalValues q=(fun w=>u*w) '' criticalValues p := by
    rw [criticalValues_affineNormalizedPolynomial p a 0 ha0,hd,ha,inv_inv]
  have hqvals (v : ℂ) (hv : v∈criticalValues q) : ∃ r : ℝ, |r|≤1 ∧
      v=1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (r:ℂ) := by
    rw [hqimage] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    exact hvals w hw
  obtain ⟨σ,hpow⟩ := IsAlgClosed.exists_pow_nat_eq (((2*τ:ℝ):ℂ)*I)
    (by omega : 0<n)
  have hτC : ((2*τ:ℝ):ℂ)*I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero
  have hσ : σ≠0 := by intro he; rw [he,zero_pow (by omega : n≠0)] at hpow; exact hτC hpow.symm
  let G := affineNormalizedPolynomial (q-1) σ 0
  have hdsub : (q-1).natDegree=q.natDegree := natDegree_sub_C
  have hG : G.Monic := affineNormalizedPolynomial_monic (q-1)
    (monic_sub_C_of_positive_degree q hq (by omega) 1) σ 0 hσ
  have hdG : G.natDegree=n :=
    (affineNormalizedPolynomial_natDegree (q-1) σ 0 hσ).trans (hdsub.trans hdq)
  have hcG : IsCentered G := affineNormalizedPolynomial_centered_zero (q-1)
    (isCentered_sub_C q (by omega) hcq 1) σ hσ
  have hGimage := criticalValues_shortArc_inverse q σ hσ
  have hcancel (v : ℂ) :
      (σ^q.natDegree)⁻¹*((1+((2*τ:ℝ):ℂ)*I*v)-1)=v := by
    rw [hdq,hpow]
    have he : (1+((2*τ:ℝ):ℂ)*I*v)-1=(((2*τ:ℝ):ℂ)*I)*v := by ring
    rw [he,inv_mul_cancel_left₀ hτC]
  have hGcv (ζ : ℂ) (hζ : IsCriticalPoint G ζ) : ∃ r : ℝ, |r|≤1 ∧
      G.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ) := by
    have hh : G.eval ζ∈criticalValues G := ⟨ζ,hζ,rfl⟩
    rw [hGimage] at hh
    obtain ⟨v,hv,hev⟩ := hh
    obtain ⟨r,hr,her⟩ := hqvals v hv
    dsimp only at hev
    rw [her,hcancel] at hev
    exact ⟨r,hr,hev.symm⟩
  have hGminus : mobius ((τ:ℂ)*I) (-1) ∈ criticalValues G := by
    rw [hGimage]
    exact ⟨1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (-1),
      by rwa [hqimage], hcancel _⟩
  have hGplus : mobius ((τ:ℂ)*I) 1 ∈ criticalValues G := by
    rw [hGimage]
    exact ⟨1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) 1,
      by rwa [hqimage], hcancel _⟩
  have hlt := moved_arc_strict_of_real_family n hn G hG hdG hcG τ hτ (by linarith only [hτs])
    (hfamily τ hτ hτs (hch.trans hsmall)) hGcv hGminus hGplus σ hpow
  rw [shortArcNormalizedPolynomial_inverse q σ hσ,hlq] at hlt
  exact hlt

theorem short_arc_strict_of_chord_energy_error (n : ℕ) (hn : 6≤n)
    (D L : ℝ) (hsize : 2*D ≤ 32/625)
    (hcut : ∀ τ : ℝ, 0 < τ → τ ≤ 1/72 → 2*τ/(1+τ^2) ≤ D →
      τ ≤ 1/1000 ∧ shortArcLengthError n τ ≤ L)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → L<lineDeficit p)
    (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hsmall : diam (criticalValues p)/2≤D) :
    length p < length (model n) := by
  refine short_arc_strict_of_chord_family n (by omega) D hsize ?_ p hp hd hc hcv hpos hsmall
  intro τ hτ ht hch F hF hdF hreal hdiam σ hpow
  obtain ⟨hτcut,hmargin⟩ := hcut τ hτ ht hch
  have hf := hF 0 (mem_ball_self zero_lt_one)
  exact short_arc_family_strict_of_energy_error n hn F hF hdF hreal L
    (hline (F 0) hf.1 hf.2.1 hdiam hreal) τ hτ hτcut hmargin σ hpow

theorem short_arc_strict_of_chord_cutoff (n : ℕ) (hn : 6≤n)
    (D L : ℝ) (hcut : ShortArcCutoff n D L)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → L<lineDeficit p)
    (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hsmall : diam (criticalValues p)/2≤D) :
    length p < length (model n) := by
  refine short_arc_strict_of_chord_energy_error n hn D L hcut.1 ?_ hline
    p hp hd hc hcv hpos hsmall
  intro τ hτ ht hch
  obtain ⟨hτcut,herr⟩ := hcut.2 τ hτ ht hch
  exact ⟨hτcut,(shortArcLengthError_le_large n hn τ hτ hτcut).trans herr⟩

theorem short_arc_strict_of_normalized_line_bound (n : ℕ) (hn : 6≤n)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree=n → diam (criticalValues p)=2 →
      (∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=(r:ℂ)) → 3/4<lineDeficit p)
    (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hsmall : diam (criticalValues p)/2≤1/(128*(n:ℝ)^2)) :
    length p < length (model n) := by
  exact short_arc_strict_of_chord_cutoff n hn _ (3/4)
    (shortArcCutoff_of_old_cutoff n hn _ _ le_rfl le_rfl) hline p hp hd hc hcv hpos hsmall

end EHP
