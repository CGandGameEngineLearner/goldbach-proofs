import Mathlib
import Conjectures.CenterManuscripts.PlaneMutualQueries
import Conjectures.CenterManuscripts.PlaneReverseFromTable
import Conjectures.CenterManuscripts.HilbertHeightEnumeration
import Conjectures.CenterManuscripts.PlaneLinearFromModel
import Conjectures.CenterManuscripts.PlaneGenusOneTest
import Conjectures.CenterManuscripts.PlaneRationalityDecision
import Conjectures.CenterManuscripts.PlaneHighFiniteness
import Conjectures.CenterManuscripts.PlaneGenusOneModel
import Conjectures.CenterManuscripts.PlaneCandidateTables.TableReduction
import Conjectures.CenterManuscripts.PlaneCandidateTables.PullbackSearch
import Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz

set_option maxHeartbeats 4200000 in
theorem Conjectures.CenterManuscripts.HilbertManyOneEquivalence : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let M := ∃ b : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec b ∧ ∀ l, high l → ∃ v ∈ b l, v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l); let ht := fun x : ℚ => Real.log (max (x.num.natAbs : ℝ) (x.den : ℝ)); let H := ∀ l, high l → ∀ u ∈ Z l, (let D : ℝ := (poly l).totalDegree; let C : ℝ := ↑(max 1 ((poly l).support.sup fun i => ((poly l).coeff i).natAbs)); max (ht u.1) (ht u.2) ≤ (15 * D)^(2 * 10^9 : ℕ) * (1 + Real.log C) + (15 * D)^(4 * 10^16 : ℕ)); (M ∨ H) → (∃ L R : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable L ∧ Computable R ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (L l)).Nonempty) ∧ ((Z l).Nonempty ↔ (Z (R l)).Infinite) ∧ (0 < D → 3 * (poly (L l)).totalDegree ≤ 16 * D ∧ (poly (R l)).totalDegree ≤ D)))) := by
  classical
  intro poly Z high M ht H hMH
  have hM : M := hMH.elim id Conjectures.CenterManuscripts.HilbertHeightEnumeration
  refine Conjectures.CenterManuscripts.PlaneMutualQueries
    (Conjectures.CenterManuscripts.PlaneLinearFromModel
      (Conjectures.CenterManuscripts.PlaneGenusOneTest
        Conjectures.CenterManuscripts.PlaneRationalityDecision)
      Conjectures.CenterManuscripts.PlaneHighFiniteness
      Conjectures.CenterManuscripts.PlaneGenusOneModel)
    (Conjectures.CenterManuscripts.PlaneReverseFromTable ?_)
  -- Adapted from goldbach-proofs b9e3e81 PlaneCandidateTables, Apache-2.0.
  -- Use the descent lemmas shared with the forward model.
  refine Conjectures.CenterManuscripts.PlaneCandidateTables.TableReduction.tables_of_genus_one_smooth ?_ hM
  refine Conjectures.CenterManuscripts.PlaneCandidateTables.PullbackSearch.exists_genus_one_smooth_table
    Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList
    Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.computable_shortTorsionList
    (fun A B _ x y =>
      Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.mem_shortTorsionList_iff A B x y)
    (fun l hl => by
      obtain ⟨A, B, r₁, d₁, r₂, d₂, hE, hd₁, hd₂, hnc, hwe⟩ :=
        Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.exists_rational_map_to_elliptic hl
      exact ⟨A, B, r₁, d₁, r₂, d₂, ⟨hE, hd₁, hd₂, hnc, hwe⟩⟩)
    (fun l hl A B r₁ d₁ r₂ d₂ hw hfin hsmooth P => by
      have : (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve A B).IsElliptic :=
        hw.isElliptic
      have : Finite (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve A B).toAffine.Point :=
        Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.finite_elliptic_of_finite_zeros
          hl A B r₁ d₁ r₂ d₂ hw.ndvd_d₁ hw.ndvd_d₂ hw.nonconst hw.weierstrass_dvd hfin hsmooth
      have hord : IsOfFinAddOrder P := isOfFinAddOrder_of_finite P
      exact ⟨addOrderOf P, hord.addOrderOf_pos, addOrderOf_nsmul_eq_zero P⟩)
