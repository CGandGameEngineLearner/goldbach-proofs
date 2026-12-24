import Mathlib
import Conjectures.CenterManuscripts.PlaneCandidateTables.TableReduction
import Conjectures.CenterManuscripts.PlaneCandidateTables.PullbackSearch
import Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz
import Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

theorem Conjectures.CenterManuscripts.PlaneCandidateTables : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let M := ∃ b : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec b ∧ ∀ l, high l → ∃ v ∈ b l, v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l); M → ∃ f : List (ℤ × ℕ × ℕ) → List (ℚ × ℚ), Computable f ∧ ∀ l, (Z l).Finite → (f l).Nodup ∧ ∀ u, (u ∈ f l ↔ u ∈ Z l)) := by
  refine Conjectures.CenterManuscripts.PlaneCandidateTables.TableReduction.tables_of_genus_one_smooth ?_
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
