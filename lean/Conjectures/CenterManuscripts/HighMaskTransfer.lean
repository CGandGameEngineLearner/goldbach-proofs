import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Adjoin.Field
import Mathlib.Tactic.FinCases

/-
Problem and substitution argument from Taoyu Zhu, Hilbert's Tenth Problem in Two
Variables over the Rationals, §5 (v7.2, 6a1c1f1dbf), as stated in the desk brief.
The following proof works uniformly over any extension of an algebraically closed field.
-/
namespace CMTransferProof

open MvPolynomial

private theorem recover {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra ℤ F]
    (P : MvPolynomial (Fin 2) ℤ) (h : Polynomial ℤ) (c : ℤ)
    (avoid : ∀ a : K, Polynomial.aeval a h = 0 → ¬ MvPolynomial.aeval ![a,(c : K)] P = 0)
    (high : ∀ x y : F, MvPolynomial.aeval ![x,y] P = 0 →
      IsAlgebraic K x ∧ IsAlgebraic K y)
    (x y : F)
    (hp : MvPolynomial.aeval ![x,y] (MvPolynomial.bind₁
      ![X 0,C c + Polynomial.eval₂ C (X 0) h * X 1] P) = 0) :
    IsAlgebraic K x ∧ IsAlgebraic K y := by
  have heval : MvPolynomial.aeval ![x,y]
      (Polynomial.eval₂ C (X 0 : MvPolynomial (Fin 2) ℤ) h) = Polynomial.aeval x h := by
    rw [← MvPolynomial.algebraMap_eq, ← Polynomial.aeval_def,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    rfl
  have hxy : MvPolynomial.aeval ![x,(c : F) + Polynomial.aeval x h * y] P = 0 := by
    rw [MvPolynomial.aeval_bind₁] at hp
    have he : (fun i : Fin 2 => MvPolynomial.aeval ![x,y]
        (![X 0,C c + Polynomial.eval₂ C (X 0) h * X 1] i : MvPolynomial (Fin 2) ℤ)) =
        ![x,(c : F) + Polynomial.aeval x h * y] := by
      funext i
      fin_cases i
      · exact MvPolynomial.aeval_X _ 0
      · change MvPolynomial.aeval ![x,y] (C c + Polynomial.eval₂ C (X 0) h * X 1) = _
        rw [map_add, map_mul, MvPolynomial.aeval_C, heval, MvPolynomial.aeval_X]
        have hcast : algebraMap ℤ F c = (c : F) := by simp
        rw [hcast]
        rfl
    rw [he] at hp
    exact hp
  obtain ⟨hx, hz⟩ := high _ _ hxy
  refine ⟨hx, ?_⟩
  obtain ⟨a, ha⟩ := hx.isIntegral.mem_range_algebraMap_of_minpoly_splits
    (K := K) (IsAlgClosed.splits _)
  obtain ⟨b, hb⟩ := hz.isIntegral.mem_range_algebraMap_of_minpoly_splits
    (K := K) (IsAlgClosed.splits _)
  let f : K →ₐ[ℤ] F := {
    (algebraMap K F) with
    commutes' := fun z => by simp
  }
  have fa : f a = x := ha
  have hm : algebraMap K F (Polynomial.aeval a h) = Polynomial.aeval x h := by
    change f _ = _
    rw [← Polynomial.aeval_algHom_apply, fa]
  have hn : Polynomial.aeval x h ≠ 0 := by
    intro hzero
    have ha0 : Polynomial.aeval a h = 0 := (algebraMap K F).injective
      ((hm.trans hzero).trans (map_zero _).symm)
    apply avoid a ha0
    apply (algebraMap K F).injective
    rw [map_zero]
    change f _ = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hv : (fun i : Fin 2 => f (![a,(c : K)] i)) = ![x,(c : F)] := by
      funext i
      fin_cases i
      · exact fa
      · exact map_intCast f c
    rw [hv]
    rw [hzero, zero_mul, add_zero] at hxy
    exact hxy
  have hy : algebraMap K F ((b - c) / Polynomial.aeval a h) = y := by
    rw [map_div₀, map_sub, map_intCast, hb, hm, add_sub_cancel_left, mul_div_cancel_left₀ _ hn]
  exact hy ▸ isAlgebraic_algebraMap (A := F) ((b - c) / Polynomial.aeval a h)

end CMTransferProof


theorem Conjectures.CenterManuscripts.HighMaskTransfer : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; let mask := fun (h : Polynomial ℤ) (x : K) => Polynomial.aeval x h; let good := fun l (h : Polynomial ℤ) (c : ℤ) => h ≠ 0 ∧ (∀ x y, root l x y → ¬ regular l x y → mask h x = 0) ∧ (∀ x, mask h x = 0 → ¬ root l x (c : K)); let sub := fun l (h : Polynomial ℤ) (c : ℤ) => let X : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0; MvPolynomial.bind₁ ![X,MvPolynomial.C c + Polynomial.eval₂ MvPolynomial.C X h * MvPolynomial.X 1] (poly l); ∀ l h c, high l → good l h c → ∀ w, poly w = sub l h c → Irreducible (MvPolynomial.map (Int.castRingHom K) (poly w)) → high w) := by
  intro poly Z high K root regular smooth mask good sub l h c hl hg w hw hi
  refine ⟨hi, ?_⟩
  intro E hE x y hxy
  rw [hw] at hxy
  exact CMTransferProof.recover (K := K) (F := E.toAffine.FunctionField) (poly l) h c hg.2.2 (hl.2 E) x y hxy
