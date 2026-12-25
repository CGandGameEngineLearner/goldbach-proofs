import Mathlib
import Conjectures.CenterManuscripts.SingleFromGenusBranches
import Conjectures.CenterManuscripts.PlaneHighFiniteness
import Conjectures.CenterManuscripts.GenusOnePullbackTable
import Conjectures.CenterManuscripts.SparseSingularEnumeration
import Conjectures.CenterManuscripts.SingleStrictSingularBound
import Conjectures.CenterManuscripts.PlaneOneDegree
import Conjectures.CenterManuscripts.SingleEffectiveDeletion
import Conjectures.CenterManuscripts.PlaneGenusZeroOpen
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VendorGenusOneMapSearch
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VendorGenusOneFiniteImageTarget
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VendorJdMain
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreStripNoMazur
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluBridge
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.QueryReduction

/-!
# HilbertRationalSingleQuery (`L-center-manuscripts-hilbert-rational-single-query`)

Unconditional zero-Mazur proof of Main Theorem 1.2 of Taoyu Zhu, *Hilbert's Tenth Problem in
Two Variables over the Rationals* (v7.2, `6a1c1f1dbf`), via `SingleFromGenusBranches
PlaneHighFiniteness hGen`, bundling pure-Mathlib Vélu descent + elementary 5-adic torsion bounds
(`Velu*`, `Core*`, `QueryReduction`) and the vendored Apache-2.0 `FieldMordellWeil` /
`JacobianDescent` / `GenusOne*` modules (with `finite_setOf_valuation_ne_one` renamed to avoid
upstream collision with `Erdos.MerelAllDimensions.M003`).
-/

theorem Conjectures.CenterManuscripts.HilbertRationalSingleQuery : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; ∃ T : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable T ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (T l)).Nonempty) ∧ ((Z (T l)).Nonempty ↔ (Z (T l)).Infinite) ∧ (0 < D → (poly (T l)).totalDegree ≤ D * (16 + (D - 1).choose 2)))) := by
  classical
  have hStrip := CoreHilbert.strip_to_16_no_mazur
    (fun {_ _ _ _} hE₁ hE₂ φ hfin =>
      @HilbertVendor.JacobianDescent.finite_of_algHom_elliptic
        _ _ _ _ hE₁ hE₂ φ hfin)
  have hSing : ∃ s : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec s ∧
      ∀ l, QueryReduction.one l → ∃ v ∈ s l, v.Nodup ∧ ∀ u, u ∈ v ↔ QueryReduction.bad l u := by
    obtain ⟨s, hs, hss⟩ := Conjectures.CenterManuscripts.SparseSingularEnumeration
    exact ⟨s, hs, fun l hl => hss l (PlaneG0.rational_irred (l := l) hl.1)⟩
  have hGen := QueryReduction.hgen_of_strip
    HilbertVendor.GenusOneMapSearch
    HilbertVendor.GenusOneFiniteImageTarget
    (fun {_} h1 A B hE r₁ d₁ r₂ d₂ hd₁ hd₂ hnc hwe hfin =>
      @HilbertVendor.JacobianDescent.finite_zeros_of_finite_elliptic
        _ h1 A B hE r₁ d₁ r₂ d₂ hd₁ hd₂ hnc hwe hfin)
    Conjectures.CenterManuscripts.GenusOnePullbackTable
    hSing
    Conjectures.CenterManuscripts.SingleStrictSingularBound
    Conjectures.CenterManuscripts.PlaneOneDegree
    Conjectures.CenterManuscripts.SingleEffectiveDeletion
    hStrip
    VeluBridge.curve_delete_xs
  exact Conjectures.CenterManuscripts.SingleFromGenusBranches
    Conjectures.CenterManuscripts.PlaneHighFiniteness hGen
