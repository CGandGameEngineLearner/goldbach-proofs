module

public import EHP.LargeShortArcFamily
public import EHP.ShortArcNormalization
public import EHP.Deformation.MovedRealCircle

@[expose] public section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal

namespace EHP

theorem degree_short_arc_cutoff_le (n : ℕ) (hn : 6≤n) :
    1/(128*(n:ℝ)^2) ≤ 1/1000 := by
  have hnR : (6:ℝ)≤n := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<1000)).mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0≤(n:ℝ)-6 by linarith)]

/-- The endpoint chord restricts the arc parameter. An admissible cutoff
also bounds the two analytic errors by the stated normalized line loss. -/
def ShortArcCutoff (n : ℕ) (D L : ℝ) : Prop :=
  2*D≤32/625 ∧ ∀ τ : ℝ, 0<τ → τ≤1/72 → 2*τ/(1+τ^2)≤D →
    τ≤1/1000 ∧ 64*(n:ℝ)^2*τ+8*(n:ℝ)*Real.sqrt n*τ^(1-(n:ℝ)⁻¹)≤L

theorem shortArcCutoff_of_chord (n : ℕ) (hn : 6≤n) (D L : ℝ)
    (hD : D≤2/(129*(n:ℝ)^2)) (hL : 3/4≤L) : ShortArcCutoff n D L := by
  have hnR : (6:ℝ)≤n := by exact_mod_cast hn
  have hs := (le_div_iff₀ (by positivity : (0:ℝ)<129*(n:ℝ)^2)).mp hD
  have hn2 : 36≤(n:ℝ)^2 := by nlinarith only [sq_nonneg ((n:ℝ)-6),hnR]
  constructor
  · by_cases hd : 0≤D
    · nlinarith only [hs,mul_le_mul_of_nonneg_right hn2 hd]
    · linarith
  · intro τ hτ h₇₂ hch
    have hsq : τ^2≤(1/72:ℝ)^2 := pow_le_pow_left₀ hτ.le h₇₂ _
    have htD := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp (hch.trans hD)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ)<129*(n:ℝ)^2)] at htD
    have ht : τ≤1/(128*(n:ℝ)^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [htD,hsq]
    exact ⟨ht.trans (degree_short_arc_cutoff_le n hn),
      (large_short_arc_error_cutoff n τ hnR hτ ht).trans hL⟩

theorem shortArcCutoff_of_old_cutoff (n : ℕ) (hn : 6≤n) (D L : ℝ)
    (hD : D≤1/(128*(n:ℝ)^2)) (hL : 3/4≤L) : ShortArcCutoff n D L := by
  apply shortArcCutoff_of_chord n hn D L (hD.trans _) hL
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq_nonneg (n:ℝ)]

/-- Retain a separate upper bound for the error in the circle comparison. -/
theorem short_arc_family_strict_of_energy_error (n : ℕ) (hn : 6≤n) (F : ℂ → ℂ[X])
    (hF : ∀ β∈ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β))
    (hder : ∀ j β, β∈ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r|≤1 ∧ (F 0).eval ζ=(r:ℂ))
    (L : ℝ) (hline : L < lineDeficit (F 0))
    (τ : ℝ) (hτ : 0<τ) (ht' : τ≤1/1000)
    (hmargin : shortArcLengthError n τ ≤ L)
    (σ : ℂ) (hpow : σ^n=((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial (F ((τ:ℂ)*I)) σ) < length (model n) := by
  let β : ℂ := (τ:ℂ)*I
  have hnorm : ‖β‖=τ := by simp [β,abs_of_pos hτ]
  have hβ : β∈ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right,hnorm]; linarith
  have hd := (hF β hβ).2.1
  have hcomp := short_arc_family_comparison_by_energy n hn F hF hder hcv τ hτ ht'
  have hmodel := inverse_moved_real_length_eq_circle (X^n : ℂ[X])
    (by rw [natDegree_X_pow]; omega) τ hτ
  simp only [eval_pow,eval_X] at hmodel
  rw [hmodel,inverse_moved_real_length_eq_circle (F β) (by omega) τ hτ] at hcomp
  have hσ : σ≠0 := by
    intro he
    rw [he,zero_pow (by omega : n≠0)] at hpow
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero) hpow.symm
  have h := shortArcNormalizedPolynomial_strict_of_circle (F β) (hF β hβ).1 (by omega)
    τ hτ σ hσ (by rwa [hd]) (by rw [hd]; linarith only [hcomp,hline,hmargin])
  simpa only [hd] using h

theorem short_arc_family_strict_of_error (n : ℕ) (hn : 6≤n) (F : ℂ → ℂ[X])
    (hF : ∀ β∈ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β))
    (hder : ∀ j β, β∈ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r|≤1 ∧ (F 0).eval ζ=(r:ℂ))
    (L : ℝ) (hline : L < lineDeficit (F 0))
    (τ : ℝ) (hτ : 0<τ) (ht' : τ≤1/1000)
    (hmargin : 64*(n:ℝ)^2*τ+8*(n:ℝ)*Real.sqrt n*τ^(1-(n:ℝ)⁻¹) ≤ L)
    (σ : ℂ) (hpow : σ^n=((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial (F ((τ:ℂ)*I)) σ) < length (model n) := by
  exact short_arc_family_strict_of_energy_error n hn F hF hder hcv L hline τ hτ ht'
    ((shortArcLengthError_le_large n hn τ hτ ht').trans hmargin) σ hpow

/-- A normalized deficit of three quarters suffices at the explicit
degree-dependent short-arc cutoff. -/
theorem short_arc_family_strict_of_line_bound (n : ℕ) (hn : 6≤n) (F : ℂ → ℂ[X])
    (hF : ∀ β∈ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ IsCentered (F β))
    (hder : ∀ j β, β∈ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r|≤1 ∧ (F 0).eval ζ=(r:ℂ))
    (hline : 3/4 < lineDeficit (F 0))
    (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/(128*(n:ℝ)^2))
    (σ : ℂ) (hpow : σ^n=((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial (F ((τ:ℂ)*I)) σ) < length (model n) := by
  exact short_arc_family_strict_of_error n hn F hF hder hcv (3/4) hline τ hτ
    (ht.trans (degree_short_arc_cutoff_le n hn))
    (large_short_arc_error_cutoff n τ (by exact_mod_cast hn) hτ ht) σ hpow

end EHP
