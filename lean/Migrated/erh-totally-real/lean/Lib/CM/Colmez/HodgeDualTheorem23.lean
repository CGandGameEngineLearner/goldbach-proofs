import Lib.CM.Colmez.HodgeDualMarked

/-!
# Theorem 2.3 of Yuan–Zhang in charts

`h(Φ) − Σ_τ h(Φ, τ) = −(log [𝓛 : 𝓞^ι] + log [𝓛' : 𝓞^ι]) / (2 [K : ℚ])` for a Hodge dual pair
`(A, A')` in eigen-charts whose coordinate vectors are integral, with diagonal period data, when
the two members have the same height (`sub_sum_hodgeMarkedHeight_eq`).

It is `sum_hodgeMarkedHeight_eq` with `h(A') = h(A)`. The equality of the heights is Colmez's
isogeny invariance (`IsFaltingsHeight.eq_of_cm_lifts`) together with the invariance of the height
under conjugation of the base field: the dual member `(Φ̄, I^∨)` is the complex conjugate of
`(Φ, \bar{I^∨})`. The two indices are the discriminants `d_Φ`, `d_{Φᶜ}` of the type by the index
theorem (erh-15, carbon-4); the source's hypothesis that `𝓞_{E,p}` is monogenic is not used.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Module

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (A : Over (Spec (of (𝓞 K)))) [AddObj A] {V : A.left.Opens} (z : ι → Γ(A.left, V))
  (A' : Over (Spec (of (𝓞 K)))) [AddObj A'] {V' : A'.left.Opens} (z' : ι → Γ(A'.left, V'))

/-- **Theorem 2.3 of Yuan–Zhang in charts.** -/
theorem sub_sum_hodgeMarkedHeight_eq (t t' : (K →+* ℂ) → ι → ℂ)
    (ht : ∀ σ i, t σ i ≠ 0) (ht' : ∀ σ i, t' σ i ≠ 0)
    (hP : ∀ σ, (Matrix.diagonal (t σ)).det ≠ 0) (hP' : ∀ σ, (Matrix.diagonal (t' σ)).det ≠ 0)
    (κ κ' : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) (hκ' : ∀ σ, 0 < κ' σ)
    (hκκ : ∀ σ, κ σ * κ' σ = 1)
    (hE : (lieLattice A z).FG) (h : ∀ i, (Pi.single i 1 : ι → K) ∈ lieLattice A z)
    (hE' : (lieLattice A' z').FG) (h' : ∀ i, (Pi.single i 1 : ι → K) ∈ lieLattice A' z')
    (hh : faltingsHeightInChart A' z' (fun σ ↦ Matrix.diagonal (t' σ)) hP' κ' hκ' =
      faltingsHeightInChart A z (fun σ ↦ Matrix.diagonal (t σ)) hP κ hκ) :
    faltingsHeightInChart A z (fun σ ↦ Matrix.diagonal (t σ)) hP κ hκ -
        ∑ i, hodgeMarkedHeight K t t' i =
      -(Real.log ((Submodule.span (𝓞 K) (Set.range fun i : ι ↦
          (Pi.single i 1 : ι → K))).toAddSubgroup.relIndex (lieLattice A z).toAddSubgroup : ℝ) +
        Real.log ((Submodule.span (𝓞 K) (Set.range fun i : ι ↦
          (Pi.single i 1 : ι → K))).toAddSubgroup.relIndex (lieLattice A' z').toAddSubgroup : ℝ)) /
        (2 * finrank ℚ K) := by
  have hs := sum_hodgeMarkedHeight_eq A z A' z' t t' ht ht' hP hP' κ κ' hκ hκ' hκκ hE h hE' h'
  rw [hs, hh]
  ring

end New.Arakelov
