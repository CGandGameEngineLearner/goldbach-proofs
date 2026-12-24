import Mathlib
import Conjectures.CenterManuscripts.PlaneSingleAssembly
import Conjectures.CenterManuscripts.PlaneRationalFactors
import Conjectures.CenterManuscripts.PlaneSplitPointTable
import Conjectures.CenterManuscripts.PlaneGenusZeroQuery
import Conjectures.CenterManuscripts.PlaneRationalityDecision
import Conjectures.CenterManuscripts.PlaneHighDecision
import Conjectures.CenterManuscripts.PlaneAbsoluteDecision

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals
   §5 (v7.2, 6a1c1f1dbf). Verified dependencies are the seven Plane modules
   listed above, CGandGameEngineLearner/goldbach-proofs, Apache-2.0, commit
   0016342, lean/Conjectures/CenterManuscripts.
   Our irreducible branch first discards split and high-genus factors,
   without running any point enumeration for those factors. -/

open Conjectures.CenterManuscripts MvPolynomial
set_option maxHeartbeats 2200000 in

theorem Conjectures.CenterManuscripts.SingleFromGenusBranches : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; (∀ l, high l → (Z l).Finite) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l, one l → ∃ w ∈ f l, ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z w).Nonempty ↔ (Z w).Infinite) ∧ (poly w).totalDegree ≤ (poly l).totalDegree * (16 + ((poly l).totalDegree - 1).choose 2)) → (∃ T : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable T ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (T l)).Nonempty) ∧ ((Z (T l)).Nonempty ↔ (Z (T l)).Infinite) ∧ (0 < D → (poly (T l)).totalDegree ≤ D * (16 + (D - 1).choose 2))))) := by
  classical
  intro poly Z absq high K par one bad hhigh hgen
  apply PlaneSingleAssembly PlaneRationalFactors
  obtain ⟨ab,cab,sab⟩ := PlaneAbsoluteDecision
  obtain ⟨hi,chi,shi⟩ := PlaneHighDecision
  obtain ⟨ra,cra,sra⟩ := PlaneRationalityDecision
  obtain ⟨points,_,sp⟩ := PlaneSplitPointTable
  obtain ⟨rat,crat,srat⟩ := PlaneGenusZeroQuery
  obtain ⟨ell,cell,sell⟩ := hgen
  let skip : List (ℤ × ℕ × ℕ) := [(1,0,0)]
  let go := fun l => cond (ab l)
    (cond (hi l) (Part.some skip) (cond (ra l) (rat l) (ell l))) (Part.some skip)
  have cp : Partrec go := Partrec.cond cab
    (Partrec.cond chi (Partrec.const' _) (Partrec.cond cra crat cell)) (Partrec.const' _)
  refine ⟨go,cp,?_⟩
  intro l hir
  have noneCase (hf : (Z l).Finite) :
      ((Z l).Infinite ↔ (Z skip).Nonempty) ∧ ((Z skip).Nonempty ↔ (Z skip).Infinite) ∧
      (poly skip).totalDegree ≤ (poly l).totalDegree * (16 + ((poly l).totalDegree - 1).choose 2) := by
    have en : Z skip = ∅ := by
      ext u
      simp [Z,poly,skip]
    rw [en]
    simp [Set.Infinite,hf,poly,skip]
  cases e : ab l with
  | false =>
    have nabs : ¬ absq l := fun h => Bool.false_ne_true (e.symm.trans ((sab l).mpr h))
    obtain ⟨v,_,_,sv⟩ := sp l hir nabs
    have hf : (Z l).Finite := (List.finite_toSet v).subset fun u hu => (sv u).mpr hu
    exact ⟨skip,by simp [go,e],noneCase hf⟩
  | true =>
    have abs : absq l := (sab l).mp e
    cases h : hi l with
    | true => exact ⟨skip,by simp [go,e,h],noneCase (hhigh l ((shi l).mp h))⟩
    | false =>
      have nHi : ¬ high l := fun hh => Bool.false_ne_true (h.symm.trans ((shi l).mpr hh))
      cases r : ra l with
      | false =>
        have nRa : ¬ par l := fun hr => Bool.false_ne_true (r.symm.trans ((sra l abs).mpr hr))
        simpa only [go,e,h,r,Bool.cond_false,Bool.cond_true] using sell l ⟨abs,nHi,nRa⟩
      | true =>
        obtain ⟨w,hw,d,iff₁,iff₂⟩ := srat l abs ((sra l abs).mp r)
        refine ⟨w,by simpa only [go,e,h,r,Bool.cond_false,Bool.cond_true] using hw,iff₁,iff₂,d.trans ?_⟩
        have pos : 0 < (poly l).totalDegree := by
          by_contra! hd
          have c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
          have hp : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (poly l)) := hir
          rw [c,map_C] at hp
          have hn : Int.castRingHom ℚ ((poly l).coeff 0) ≠ 0 := by
            intro hz
            rw [hz,map_zero] at hp
            exact hp.ne_zero rfl
          exact hp.not_isUnit ((isUnit_iff_ne_zero.mpr hn).map _)
        exact Nat.mul_pos pos (by omega)
