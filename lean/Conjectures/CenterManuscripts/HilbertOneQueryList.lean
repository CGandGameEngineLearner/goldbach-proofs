import Mathlib
import Conjectures.CenterManuscripts.PlaneNegativeReply
import Conjectures.CenterManuscripts.HilbertOneQueryList.VendorPlaneCandidateTables
import Conjectures.CenterManuscripts.HilbertHeightEnumeration
import Conjectures.CenterManuscripts.SingleFromGenusBranches
import Conjectures.CenterManuscripts.PlaneHighFiniteness
import Conjectures.CenterManuscripts.HilbertOneQueryList.VendorGenusOneMapSearch
import Conjectures.CenterManuscripts.HilbertOneQueryList.VendorGenusOneFiniteImageTarget
import Conjectures.CenterManuscripts.GenusOnePullbackTable
import Conjectures.CenterManuscripts.SparseSingularEnumeration
import Conjectures.CenterManuscripts.SingleStrictSingularBound
import Conjectures.CenterManuscripts.PlaneOneDegree
import Conjectures.CenterManuscripts.SingleEffectiveDeletion
import Conjectures.CenterManuscripts.PlaneGenusZeroOpen
import Conjectures.CenterManuscripts.HilbertOneQueryList.VendorJdMain
import Conjectures.CenterManuscripts.HilbertOneQueryList.CoreStripNoMazur
import Conjectures.CenterManuscripts.HilbertOneQueryList.VeluBridge
import Conjectures.CenterManuscripts.HilbertOneQueryList.QueryReduction

/-!
# HilbertOneQueryList (`L-center-manuscripts-hilbert-one-query-list`)

Zero-Mazur proof of Corollary 5.2 of Taoyu Zhu, *Hilbert's Tenth Problem in Two
Variables over the Rationals* (v7.2, `6a1c1f1dbf`), combining:
- `PlaneNegativeReply`, `PlaneCandidateTables`, `HilbertHeightEnumeration`,
  `SingleFromGenusBranches`, `PlaneHighFiniteness`, `GenusOneMapSearch`,
  `GenusOneFiniteImageTarget`, `GenusOnePullbackTable`, `SparseSingularEnumeration`,
  `SingleStrictSingularBound`, `PlaneOneDegree`, `SingleEffectiveDeletion`,
  `PlaneGenusZeroOpen`, and `PlaneCandidateTables.JacobianDescent` from `goldbach-proofs`;
- `VeluDefs`, `VeluPoly`, `VeluLocal`, `VeluStrip` (pure-Mathlib odd-order Vélu isogeny engine);
- `CoreFiveAdicAdditive`, `CoreFiveAdicDescent`, `CoreFiveAdicMain`, `CoreFiveAdicTorsion20`
  (elementary `5`-adic torsion bounds `< 30` for good / non-split mult / `5`-minimal additive
  curves and `p * v_5(j(E / ⟨P⟩)) = v_5(j(E)) < 0` for all odd primes `p ≥ 3` on split mult);
- `CoreTwoIso`, `CoreTwoIsoDrop`, `CoreStripNoMazur` (explicit `1`-, `3`-, and `5`-step rational
  `2`-isogeny chains for `2`-groups of size `≥ 30`, terminating stripping at `xs.length ≤ 15`
  with zero Mazur imports, zero Faltings, zero Tate curves, and zero Néron models);
- `VeluBridge` and `QueryReduction` (computable curve helpers, curve emission, Case A/B `hgen`).
-/

theorem Conjectures.CenterManuscripts.HilbertOneQueryList : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let M := ∃ b : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec b ∧ ∀ l, high l → ∃ v ∈ b l, v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l); let ht := fun x : ℚ => Real.log (max (x.num.natAbs : ℝ) (x.den : ℝ)); let H := ∀ l, high l → ∀ u ∈ Z l, (let D : ℝ := (poly l).totalDegree; let C : ℝ := ↑(max 1 ((poly l).support.sup fun i => ((poly l).coeff i).natAbs)); max (ht u.1) (ht u.2) ≤ (15 * D)^(2 * 10^9 : ℕ) * (1 + Real.log C) + (15 * D)^(4 * 10^16 : ℕ)); (M ∨ H) → (∃ T : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), ∃ b : List (ℤ × ℕ × ℕ) → List (ℚ × ℚ), Computable T ∧ Computable b ∧ ∀ l, (let D := (poly l).totalDegree; ((Z (T l)).Nonempty ↔ (Z l).Infinite) ∧ (0 < D → (poly (T l)).totalDegree ≤ D * (16 + (D - 1).choose 2)) ∧ (¬ (Z (T l)).Nonempty → (b l).Nodup ∧ (∀ u, u ∈ b l ↔ u ∈ Z l))))) := by
  classical
  intro poly Z high M ht H hMH
  have hM := hMH.elim id Conjectures.CenterManuscripts.HilbertHeightEnumeration
  have hTable := HilbertVendor.PlaneCandidateTables hM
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
  have hSingle := Conjectures.CenterManuscripts.SingleFromGenusBranches
    Conjectures.CenterManuscripts.PlaneHighFiniteness hGen
  exact Conjectures.CenterManuscripts.PlaneNegativeReply hSingle hTable
