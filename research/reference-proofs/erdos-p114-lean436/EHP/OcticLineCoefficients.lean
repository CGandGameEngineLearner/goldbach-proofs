module

public import EHP.ConditionalDescentStep
public import EHP.Certificates.Generated.ConditionalDescent.Step8Order3
public import EHP.Certificates.Generated.ConditionalDescent.Step8Order2
public import EHP.Certificates.OcticDescentCaps
public import EHP.ExactCriticalVariance

@[expose] public section
noncomputable section

open Polynomial Metric Set
open EHP.Certificates EHP.Certificates.ConditionalDescent

namespace EHP

/-- A small deficit on any target line bounds the coefficients of the
original octic from the third and second derivatives. -/
theorem octic_coefficients_of_small_affine_deficit (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=8) (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1)
    (hsmall : affineLineDeficit p w u ≤ 39/50) :
    ∀ j, 2≤j → j≤8 → ‖p.coeff j‖ ≤ (octicDescentCaps j:ℝ) := by
  have hinit : CoefficientsWithin p 8 #[] := by intro j _ hj; simp at hj
  have hsmall' : affineLineDeficit p w u ≤ ((39/50:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hsmall
  have h3 := step8_3.propagate 8 #[] (39/50) (by norm_num) checked8_3 p hp hd hc w u hu hsmall' hinit
  have h2 : CoefficientsWithin p 8 bounds8_2 :=
    step8_2.propagate 8 bounds8_3 (39/50) (by norm_num) checked8_2 p hp hd hc w u hu hsmall' h3
  have hround : ∀ i : Fin 5, descentEntry bounds8_2 (8-(i.val+2)) ≤ octicDescentCaps (i.val+2) := by
    decide +kernel
  intro j hj hj'
  by_cases h7 : j≤6
  · have hsize : bounds8_2.size=7 := by decide
    have h := h2 (8-j) (by omega) (by rw [hsize]; omega)
    rw [show 8-(8-j)=j by omega] at h
    have hi := hround ⟨j-2,by omega⟩
    simp only [Nat.sub_add_cancel hj] at hi
    exact h.trans (Rat.cast_le.mpr hi)
  · have h₇ : p.coeff 7=0 := by simpa only [IsCentered,hd] using hc
    have h₈ : p.coeff 8=1 := hd ▸ hp.coeff_natDegree
    rcases (by omega : j=7 ∨ j=8) with rfl|rfl <;> norm_num [octicDescentCaps,h₇,h₈]

/-- The signed variance excludes the whole small-linear-coefficient
region simultaneously, for arbitrary phases and repeated critical points. -/
theorem octic_linear_coefficient_from_signed_variance (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=8) (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a≠0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (hcap : ∀ j, 2≤j → j≤6 → ‖p.coeff j‖ ≤ (octicDescentCaps j:ℝ)) :
    227/500 < ‖p.coeff 1‖ := by
  by_contra! h₁
  have hc' : p.coeff 7=0 := by simpa only [IsCentered,hd] using hc
  obtain ⟨S,hS,hV⟩ := exists_signed_critical_variance p 8 (by decide) hp hd hdiam v a ha hcol
  rw [SignedVariance.expansion8 p hc' S hS] at hV
  have hall (i : Fin 6) : ‖p.coeff (i.val+1)‖ ≤ (octicDescentCaps (i.val+1):ℝ) := by
    by_cases hi : i.val=0
    · simpa [hi,octicDescentCaps] using h₁
    · exact hcap _ (by omega) (by omega)
  have hu := norm_variancePolynomialValue_le _ _ hall SignedVariance.terms8
  exact (not_lt_of_ge (hV.trans hu)) (by exact_mod_cast octic_descent_variance_lt_two)

end EHP
