module

public import EHP.ArcCubic
public import EHP.ExteriorCompositionArea
public import EHP.SmallLaurentRemainders

@[expose] public section
noncomputable section

open Complex Polynomial Filter Metric Set Finset
open scoped Topology BigOperators

namespace EHP
open Certificates.ExteriorTrace

/-- A finite-degree enclosure of the exterior coefficients for a circular
arc. Its chordal radius from its midpoint on the unit circle is `2*r`.
The scale `s` may be any upper bound for the cube root of `2*r^3`
up to one. -/
theorem circular_arc_exterior_area (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (r s : ℝ) (hr : 0<r) (hr1 : r<1) (hs : 0<s) (hs1 : s≤1) (hcube : 2*r^3≤s^3)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-u‖≤2*r)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) (hN : N+1<p.natDegree) :
    let a := s^((p.natDegree:ℝ)⁻¹)
    ∑ j∈range N, (j+1:ℝ)*(‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖/a^(j+2))^2 ≤ 1 := by
  let Q := (arcCubicPolynomial r).scaleRoots u
  obtain ⟨hm,hd⟩ := arcCubic_monic_degree r
  have hQ : Q.Monic := (monic_scaleRoots_iff u).mpr hm
  have hdQ : Q.natDegree=3 := (natDegree_scaleRoots _ _).trans hd
  let a := s^((p.natDegree:ℝ)⁻¹)
  have han : a^p.natDegree=s := Real.rpow_inv_natCast_pow hs.le (by omega)
  apply exterior_area_of_target_composition p Q hp hQ hn (by omega) hc a
    (Real.rpow_pos_of_pos hs _) (Real.rpow_le_one hs.le hs1 (by positivity)) _ g hg0 hga hg N hN
  intro ζ hζ
  rw [Nat.mul_comm Q.natDegree p.natDegree,pow_mul,han,hdQ]
  exact (rotated_arcCubic_norm_critical_comp r hr hr1 u hu p hcv ζ hζ).trans hcube

/-- The factor `s` enters to the first power because every term of
the sixth logarithmic remainder has total weight six in the Laurent
coefficients. -/
theorem sextic_laurent_remainder_on_arc (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6)
    (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (r s : ℝ) (hr : 0<r) (hr1 : r<1) (hs : 0<s) (hs1 : s≤1) (hcube : 2*r^3≤s^3)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-u‖≤2*r)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1) :
    ‖laurentRemainder6 (fun j => PowerSeries.coeff j (analyticTaylorSeries g))‖ ≤ (27/100)*s := by
  let a : ℝ := s^((p.natDegree:ℝ)⁻¹)
  have ha : 0<a := Real.rpow_pos_of_pos hs _
  have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha6 : a^6=s := by dsimp only [a]; rw [hd]; exact Real.rpow_inv_natCast_pow hs.le (by decide)
  let G := fun j => PowerSeries.coeff j (analyticTaylorSeries g)
  let U := fun j : ℕ => G j/(a:ℂ)^j
  have harea := circular_arc_exterior_area p hp (by omega) hc u hu r s hr hr1 hs hs1 hcube
    hcv g hg0 hga hg 3 (by omega)
  have he : ∑ j∈range 3, (j+1:ℝ)*‖U (j+2)‖^2 ≤ 1 := by
    simpa only [U,G,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using harea
  have hhom : laurentRemainder6 G = (a:ℂ)^6 * laurentRemainder6 U := by
    dsimp only [laurentRemainder6,U]
    field_simp
  rw [show (fun j => PowerSeries.coeff j (analyticTaylorSeries g))=G from rfl,hhom,norm_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,ha6,mul_comm (27/100:ℝ)]
  exact mul_le_mul_of_nonneg_left (sextic_laurent_remainder_bound U he) hs.le

/-- The corresponding homogeneous bound in degree seven. -/
theorem septic_laurent_remainder_on_arc (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7)
    (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (r s : ℝ) (hr : 0<r) (hr1 : r<1) (hs : 0<s) (hs1 : s≤1) (hcube : 2*r^3≤s^3)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1 ∧ ‖p.eval ζ-u‖≤2*r)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1) :
    ‖laurentRemainder7 (fun j => PowerSeries.coeff j (analyticTaylorSeries g))‖ ≤ (9/25)*s := by
  let a : ℝ := s^((p.natDegree:ℝ)⁻¹)
  have ha : 0<a := Real.rpow_pos_of_pos hs _
  have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha7 : a^7=s := by dsimp only [a]; rw [hd]; exact Real.rpow_inv_natCast_pow hs.le (by decide)
  let G := fun j => PowerSeries.coeff j (analyticTaylorSeries g)
  let U := fun j : ℕ => G j/(a:ℂ)^j
  have harea := circular_arc_exterior_area p hp (by omega) hc u hu r s hr hr1 hs hs1 hcube
    hcv g hg0 hga hg 4 (by omega)
  have he : ∑ j∈range 4, (j+1:ℝ)*‖U (j+2)‖^2 ≤ 1 := by
    simpa only [U,G,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] using harea
  have hhom : laurentRemainder7 G = (a:ℂ)^7 * laurentRemainder7 U := by
    dsimp only [laurentRemainder7,U]
    field_simp
  rw [show (fun j => PowerSeries.coeff j (analyticTaylorSeries g))=G from rfl,hhom,norm_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,ha7,mul_comm (9/25:ℝ)]
  exact mul_le_mul_of_nonneg_left (septic_laurent_remainder_bound U he) hs.le

end EHP
