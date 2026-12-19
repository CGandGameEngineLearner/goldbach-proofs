module

public import EHP.ConditionalDescentStep
public import EHP.Certificates.Generated.ConditionalDescent.Step9Order4
public import EHP.Certificates.Generated.ConditionalDescent.Step9Order3
public import EHP.Certificates.Generated.ConditionalDescent.Step9Order2
public import EHP.NonicAngularDeficit
public import EHP.Certificates.Generated.NonicDescentStrips.Degree009
public import EHP.UnitTargetLine
public import EHP.CollinearCircleMass

@[expose] public section
noncomputable section

open Polynomial Metric Set
open EHP.Certificates EHP.Certificates.ConditionalDescent

namespace EHP

/-- A small deficit on any target line bounds the coefficients of the
original nonic, by applying the fourth, third and second derivative tests. -/
theorem nonic_coefficients_of_small_affine_deficit (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=9) (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1)
    (hsmall : affineLineDeficit p w u ≤ 41/50) :
    ∀ j, 2≤j → j≤9 → ‖p.coeff j‖ ≤ (nonicDescentCaps j:ℝ) := by
  have hinit : CoefficientsWithin p 9 #[] := by intro j _ hj; simp at hj
  have hsmall' : affineLineDeficit p w u ≤ ((41/50:ℚ):ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using hsmall
  have h4 := step9_4.propagate 9 #[] (41/50) (by norm_num) checked9_4 p hp hd hc w u hu hsmall' hinit
  have h3 := step9_3.propagate 9 bounds9_4 (41/50) (by norm_num) checked9_3 p hp hd hc w u hu hsmall' h4
  have h2 : CoefficientsWithin p 9 bounds9_2 :=
    step9_2.propagate 9 bounds9_3 (41/50) (by norm_num) checked9_2 p hp hd hc w u hu hsmall' h3
  have hround : ∀ i : Fin 6, descentEntry bounds9_2 (9-(i.val+2)) ≤ nonicDescentCaps (i.val+2) := by
    decide +kernel
  intro j hj hj'
  by_cases h7 : j≤7
  · have hsize : bounds9_2.size=8 := by decide
    have h := h2 (9-j) (by omega) (by rw [hsize]; omega)
    rw [show 9-(9-j)=j by omega] at h
    have hi := hround ⟨j-2,by omega⟩
    simp only [Nat.sub_add_cancel hj] at hi
    exact h.trans (Rat.cast_le.mpr hi)
  · have h₈ : p.coeff 8=0 := by simpa only [IsCentered,hd] using hc
    have h₉ : p.coeff 9=1 := hd ▸ hp.coeff_natDegree
    rcases (by omega : j=8 ∨ j=9) with rfl|rfl <;> norm_num [nonicDescentCaps,h₈,h₉]

/-- The signed variance excludes the whole small-linear-coefficient
region simultaneously, for arbitrary phases and repeated critical points. -/
theorem nonic_linear_coefficient_from_signed_variance (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=9) (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a≠0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (hcap : ∀ j, 2≤j → j≤7 → ‖p.coeff j‖ ≤ (nonicDescentCaps j:ℝ)) :
    4/13 < ‖p.coeff 1‖ := by
  by_contra! h₁
  have hc' : p.coeff 8=0 := by simpa only [IsCentered,hd] using hc
  obtain ⟨S,hS,hV⟩ := exists_signed_critical_variance p 9 (by decide) hp hd hdiam v a ha hcol
  rw [SignedVariance.expansion9 p hc' S hS] at hV
  have hall (i : Fin 7) : ‖p.coeff (i.val+1)‖ ≤ (nonicDescentCaps (i.val+1):ℝ) := by
    by_cases hi : i.val=0
    · simpa [hi,nonicDescentCaps] using h₁
    · exact hcap _ (by omega) (by omega)
  have hu := norm_variancePolynomialValue_le _ _ hall SignedVariance.terms9
  exact (not_lt_of_ge (hV.trans hu)) (by exact_mod_cast nonic_descent_variance_lt_two)

/-- Collinear finite critical values of diameter two force a deficit
strictly above 41/50 on every affine target line in degree nine. -/
theorem nonic_affine_line_comparison (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9)
    (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a≠0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (w u : ℂ) (hu : ‖u‖=1) : 41/50 < affineLineDeficit p w u := by
  by_contra! hsmall
  have hcap := nonic_coefficients_of_small_affine_deficit p hp hd hc w u hu hsmall
  have h₁ := nonic_linear_coefficient_from_signed_variance p hp hd hc hdiam v a ha hcol
    (fun j hj hj' => hcap j hj (by omega))
  obtain ⟨q,hq,hdq,hcq,hnorm,_,_,hline⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  have hq₁ : ((4/13:ℚ):ℝ) ≤ ‖q.coeff 1‖ := by
    rw [hnorm 1 (by decide)]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using h₁.le
  have hqcap (j : ℕ) (hj : 2≤j) (hj' : j≤9) : ‖q.coeff j‖ ≤ (nonicDescentCaps j:ℝ) :=
    (hnorm j (by omega)).le.trans (hcap j hj hj')
  have h := nonic_line_deficit_of_grid nonicDescentCaps (4/13) 512 (by decide) q hq
    (hdq.trans hd) hcq hq₁ hqcap NonicDescentStrips.cellHeight 9661
    (fun k _ i _ => NonicDescentStrips.height_checked _ _ (stripGridX_lt i) (stripGridY_lt k i))
    (fun k hk => NonicDescentStrips.area_checked ⟨k,hk⟩)
  rw [hline] at h
  push_cast at h
  linarith only [h, hsmall, Real.pi_gt_d2]

theorem collinear_line_bound_nine : CollinearLineBound 9 (41/50) := by
  intro p hp hd hc hdiam w u hu hcol
  exact nonic_affine_line_comparison p hp hd hc hdiam w u
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol w u hu

end EHP
