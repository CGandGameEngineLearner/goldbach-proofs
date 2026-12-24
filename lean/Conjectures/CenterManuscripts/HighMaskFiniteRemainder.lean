import Mathlib

/- Source of the question: Taoyu Zhu, Hilbert's Tenth Problem in Two
   Variables over the Rationals, §5, v7.2 (6a1c1f1dbf).
   The no-root condition at y = c already certifies that every deleted
   vertical specialization is nonzero. We use this directly. -/

namespace CMMask

open MvPolynomial

private noncomputable def fibre (F : MvPolynomial (Fin 2) ℤ) (x : ℚ) : Polynomial ℚ :=
  aeval ![Polynomial.C x, Polynomial.X] F

private lemma fibre_eval (F : MvPolynomial (Fin 2) ℤ) (x y : ℚ) :
    Polynomial.aeval y (fibre F x) = aeval ![x,y] F := by
  let e := (Polynomial.aeval y : Polynomial ℚ →ₐ[ℚ] ℚ).restrictScalars ℤ
  have he : (fun i => e (![Polynomial.C x, Polynomial.X] i)) = ![x,y] := by
    funext i
    fin_cases i <;> simp [e]
  change e (aeval ![Polynomial.C x, Polynomial.X] F) = _
  rw [MvPolynomial.comp_aeval_apply, he]

private lemma at_constant (F : MvPolynomial (Fin 2) ℤ) (h : Polynomial ℤ) (c : ℤ)
    (good : ∀ x : AlgebraicClosure ℚ, Polynomial.aeval x h = 0 →
      ¬ aeval ![x,(c : AlgebraicClosure ℚ)] F = 0)
    (x : ℚ) (hx : Polynomial.aeval x h = 0) :
    aeval ![x,(c : ℚ)] F ≠ 0 := by
  let e := IsScalarTower.toAlgHom ℤ ℚ (AlgebraicClosure ℚ)
  intro he
  apply good (e x) (by rw [Polynomial.aeval_algHom_apply, hx, map_zero])
  have eq : (fun i => e (![x,(c : ℚ)] i)) = ![e x,(c : AlgebraicClosure ℚ)] := by
    funext i
    fin_cases i
    · rfl
    · exact map_intCast e c
  rw [← eq, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private lemma eval_sub (F : MvPolynomial (Fin 2) ℤ) (h : Polynomial ℤ) (c : ℤ)
    (x y : ℚ) :
    aeval ![x,y] (bind₁ ![X 0,C c + Polynomial.eval₂ C (X 0) h * X 1] F) =
      aeval ![x,(c : ℚ) + Polynomial.aeval x h * y] F := by
  have hh : aeval ![x,y] (Polynomial.eval₂ C (X 0) h) = Polynomial.aeval x h := by
    rw [← MvPolynomial.algebraMap_eq, ← Polynomial.aeval_def,
      ← Polynomial.aeval_algHom_apply, aeval_X]
    rfl
  rw [aeval_bind₁]
  have eq : (fun i => aeval ![x,y] (![X 0, C c + Polynomial.eval₂ C (X 0) h * X 1] i)) =
      ![x,(c : ℚ) + Polynomial.aeval x h * y] := by
    funext i
    fin_cases i <;> simp [aeval_C, hh]
  rw [eq]

end CMMask

theorem Conjectures.CenterManuscripts.HighMaskFiniteRemainder : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; let mask := fun (h : Polynomial ℤ) (x : K) => Polynomial.aeval x h; let good := fun l (h : Polynomial ℤ) (c : ℤ) => h ≠ 0 ∧ (∀ x y, root l x y → ¬ regular l x y → mask h x = 0) ∧ (∀ x, mask h x = 0 → ¬ root l x (c : K)); let sub := fun l (h : Polynomial ℤ) (c : ℤ) => let X : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0; MvPolynomial.bind₁ ![X,MvPolynomial.C c + Polynomial.eval₂ MvPolynomial.C X h * MvPolynomial.X 1] (poly l); ∀ l h c, high l → good l h c → ∀ w, poly w = sub l h c → ((Z w).Finite ↔ (Z l).Finite)) := by
  classical
  intro poly Z high K root regular smooth mask good sub l h c _high hg w hw
  have hx0 (x : ℚ) (hx : Polynomial.aeval x h = 0) :
      MvPolynomial.aeval ![x,(c : ℚ)] (poly l) ≠ 0 :=
    CMMask.at_constant (poly l) h c hg.2.2 x hx
  have evalw (x y : ℚ) : (x,y) ∈ Z w ↔ (x,(c : ℚ) + Polynomial.aeval x h * y) ∈ Z l := by
    change MvPolynomial.aeval ![x,y] (poly w) = 0 ↔
      MvPolynomial.aeval ![x,(c : ℚ) + Polynomial.aeval x h * y] (poly l) = 0
    rw [hw]
    unfold sub
    rw [CMMask.eval_sub]
  constructor
  · intro hwf
    have hf : (⋃ x ∈ h.rootSet ℚ, Prod.mk x '' ((CMMask.fibre (poly l) x).rootSet ℚ)).Finite :=
      (h.rootSet_finite ℚ).biUnion fun x _ =>
        ((CMMask.fibre (poly l) x).rootSet_finite ℚ).image (Prod.mk x)
    refine ((hwf.image (fun u : ℚ × ℚ =>
      (u.1,(c : ℚ) + Polynomial.aeval u.1 h * u.2))).union hf).subset ?_
    rintro ⟨x,y⟩ hxy
    by_cases hx : Polynomial.aeval x h = 0
    · right
      refine Set.mem_iUnion₂.mpr ⟨x, Polynomial.mem_rootSet.mpr ⟨hg.1,hx⟩, y, ?_, rfl⟩
      refine Polynomial.mem_rootSet.mpr ⟨?_, ?_⟩
      · intro hz
        apply hx0 x hx
        rw [← CMMask.fibre_eval, hz, map_zero]
      · rw [CMMask.fibre_eval]
        exact hxy
    · left
      have hy : (c : ℚ) + Polynomial.aeval x h * ((y - c) / Polynomial.aeval x h) = y := by
        rw [mul_div_cancel₀ _ hx]
        ring
      refine ⟨(x,(y - c) / Polynomial.aeval x h), (evalw _ _).mpr ?_, ?_⟩
      · rwa [hy]
      · exact Prod.ext rfl hy
  · intro hlf
    refine (hlf.image (fun u : ℚ × ℚ =>
      (u.1,(u.2 - c) / Polynomial.aeval u.1 h))).subset ?_
    rintro ⟨x,y⟩ hxy
    have hy := (evalw x y).mp hxy
    have hx : Polynomial.aeval x h ≠ 0 := by
      intro hz
      rw [hz, zero_mul, add_zero] at hy
      exact hx0 x hz hy
    refine ⟨(x,(c : ℚ) + Polynomial.aeval x h * y), hy, ?_⟩
    exact Prod.ext rfl (by simp [hx])
