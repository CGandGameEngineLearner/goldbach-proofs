module

public import EHP.QuarticMovedArcComparison
public import EHP.UnitCircleMobiusArc
public import EHP.ShortArcPolynomialInverse

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric
open scoped Topology ENNReal

namespace EHP

/-- The small-diameter case covers arbitrary centered monic quartics
with unit-circle critical values, without a symmetry hypothesis. -/
theorem quartic_small_diameter_strict (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hsmall : diam (criticalValues p)≤32/625) :
    length p < length (model 4) := by
  obtain ⟨u,hu,τ,hτ,hτs,hvals,hm,hplus⟩ :=
    compact_unit_circle_mobius_arc (criticalValues p)
      (criticalValues_finite p (by omega)).isCompact
      (criticalValues_nonempty_of_two_le p (by omega))
      (by rintro v ⟨ζ,hζ,rfl⟩; exact hcv ζ hζ) hpos hsmall
  have hu0 : u≠0 := by intro he; simp [he] at hu
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (by norm_num : 0< (4:ℕ))
  have han : ‖a‖=1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num : (4:ℕ)≠0)).mp
    rw [← norm_pow,ha,norm_inv,hu,inv_one]
  have ha0 : a≠0 := by intro he; simp [he] at han
  let q := affineNormalizedPolynomial p a 0
  have hq : q.Monic := affineNormalizedPolynomial_monic p hp a 0 ha0
  have hdq : q.natDegree=4 := (affineNormalizedPolynomial_natDegree p a 0 ha0).trans hd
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
    (by norm_num : 0<(4:ℕ))
  have hτC : ((2*τ:ℝ):ℂ)*I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero
  have hσ : σ≠0 := by intro he; rw [he,zero_pow (by norm_num : (4:ℕ)≠0)] at hpow; exact hτC hpow.symm
  let G := affineNormalizedPolynomial (q-1) σ 0
  have hdsub : (q-1).natDegree=q.natDegree := natDegree_sub_C
  have hG : G.Monic := affineNormalizedPolynomial_monic (q-1)
    (monic_sub_C_of_positive_degree q hq (by omega) 1) σ 0 hσ
  have hdG : G.natDegree=4 :=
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
  have hlt := quartic_moved_arc_normalized_strict G hG hdG hcG τ hτ hτs
    hGcv hGminus hGplus σ hpow
  rw [shortArcNormalizedPolynomial_inverse q σ hσ,hlq] at hlt
  exact hlt

end EHP

