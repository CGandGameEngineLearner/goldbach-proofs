import Mathlib
import Conjectures.CenterManuscripts.PlaneSaturatedGenus
import Conjectures.CenterManuscripts.PlaneOneDegree

/-!
# Task L-center-manuscripts-single-strict-singular-bound

Source of the statement: Taoyu Zhu, Hilbert tenth problem for two variables over the rational
field. The proof uses two verified community modules:
Conjectures.CenterManuscripts.PlaneSaturatedGenus (the genus bound with multiplicities, with a
rational parametrization in the case of equality) and
Conjectures.CenterManuscripts.PlaneOneDegree (the degree of a curve of the class is at least 3).

Steps of the proof. If the set of singular rational points is infinite, its `ncard` is zero
and the bound is positive. If it is finite, send each point into the algebraic closure. At a
singular point the translate of the polynomial has no constant term and no linear term, so
the multiplicity 2 is allowed for each point in the saturated genus bound. The sum of the
terms `choose 2 2` is the number of points. The bound gives a strict inequality, or equality
with a rational parametrization that has a transcendental first coordinate. The second case
contradicts the hypothesis that the curve has no rational parametrization.
-/

namespace SingleStrictSingularBoundAux

open MvPolynomial

/-- The constant coefficient and the linear coefficients of a translate. -/
theorem shift_coeff {K : Type} [Field K] (z : Fin 2 → K) (p : MvPolynomial (Fin 2) K) :
    (aeval (fun j : Fin 2 => (X j : MvPolynomial (Fin 2) K) + C (z j)) p).coeff 0 = eval z p ∧
    ∀ i : Fin 2, (aeval (fun j : Fin 2 => (X j : MvPolynomial (Fin 2) K) + C (z j)) p).coeff
      (Finsupp.single i 1) = eval z (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨by simp, fun i => ?_⟩
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h
      have h1 := DFunLike.congr_fun h i
      simp at h1
    rw [aeval_C, algebraMap_eq, coeff_C, if_neg hne, pderiv_C, map_zero]
  | add p q hp hq =>
    refine ⟨by rw [map_add, MvPolynomial.coeff_add, hp.1, hq.1, map_add], fun i => ?_⟩
    rw [map_add, MvPolynomial.coeff_add, hp.2 i, hq.2 i, map_add, map_add]
  | mul_X q k hq =>
    obtain ⟨h0, h1⟩ := hq
    constructor
    · rw [map_mul, aeval_X, mul_add, MvPolynomial.coeff_add, coeff_mul_X', mul_comm _ (C (z k)),
        coeff_C_mul, h0, map_mul, eval_X]
      simp [mul_comm]
    · intro i
      rw [map_mul, aeval_X, mul_add, MvPolynomial.coeff_add, coeff_mul_X', mul_comm _ (C (z k)),
        coeff_C_mul, h1 i, Derivation.leibniz]
      by_cases hik : k = i
      · subst hik
        have hs : k ∈ (Finsupp.single k 1 : Fin 2 →₀ ℕ).support := by simp
        rw [if_pos hs, tsub_self, h0, pderiv_X_self]
        simp only [smul_eq_mul, map_add, map_mul, eval_X, mul_one]
      · have hs : k ∉ (Finsupp.single i 1 : Fin 2 →₀ ℕ).support := by
          simp [hik]
        rw [if_neg hs, pderiv_X_of_ne hik]
        simp only [smul_eq_mul, map_add, map_mul, eval_X, mul_zero, zero_add]

/-- Evaluation of an integer polynomial at a rational point, seen in the algebraic closure. -/
theorem eval_cast (q : MvPolynomial (Fin 2) ℤ) (a b : ℚ) :
    eval ![algebraMap ℚ (AlgebraicClosure ℚ) a, algebraMap ℚ (AlgebraicClosure ℚ) b]
      (map (Int.castRingHom (AlgebraicClosure ℚ)) q) =
      algebraMap ℚ (AlgebraicClosure ℚ) (aeval ![a, b] q) := by
  have hv : (![algebraMap ℚ (AlgebraicClosure ℚ) a, algebraMap ℚ (AlgebraicClosure ℚ) b] :
      Fin 2 → AlgebraicClosure ℚ) = (algebraMap ℚ (AlgebraicClosure ℚ)) ∘ ![a, b] := by
    funext k
    fin_cases k <;> rfl
  have e1 : Int.castRingHom (AlgebraicClosure ℚ) =
      (algebraMap ℚ (AlgebraicClosure ℚ)).comp (algebraMap ℤ ℚ) := RingHom.ext_int _ _
  rw [hv, eval_map, aeval_def, eval₂_comp_left, e1]

theorem small_exponent (a : Fin 2 →₀ ℕ) (ha : a 0 + a 1 < 2) :
    a = 0 ∨ a = Finsupp.single 0 1 ∨ a = Finsupp.single 1 1 := by
  have h01 : (a 0 = 0 ∧ a 1 = 0) ∨ (a 0 = 1 ∧ a 1 = 0) ∨ (a 0 = 0 ∧ a 1 = 1) := by omega
  rcases h01 with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩
  · left
    ext k
    fin_cases k <;> simp [e0, e1]
  · right
    left
    ext k
    fin_cases k <;> simp [e0, e1]
  · right
    right
    ext k
    fin_cases k <;> simp [e0, e1]

theorem main (p : MvPolynomial (Fin 2) ℤ)
    (hirr : Irreducible (map (Int.castRingHom (AlgebraicClosure ℚ)) p))
    (hdeg : 3 ≤ p.totalDegree)
    (hnpar : ¬ ∃ x y : RatFunc (AlgebraicClosure ℚ), aeval ![x, y] p = 0 ∧
      ¬ (IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y)) :
    {u : ℚ × ℚ | aeval ![u.1, u.2] p = 0 ∧
      ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i p) = 0}.ncard <
      (p.totalDegree - 1).choose 2 := by
  classical
  have hBpos : 0 < (p.totalDegree - 1).choose 2 := Nat.choose_pos (by omega)
  by_cases hfin : {u : ℚ × ℚ | aeval ![u.1, u.2] p = 0 ∧
      ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i p) = 0}.Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    exact hBpos
  have hft : Fintype ↥{u : ℚ × ℚ | aeval ![u.1, u.2] p = 0 ∧
      ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i p) = 0} := hfin.fintype
  have hdegK : (map (Int.castRingHom (AlgebraicClosure ℚ)) p).totalDegree = p.totalDegree := by
    unfold MvPolynomial.totalDegree
    rw [support_map_of_injective p (RingHom.injective_int (Int.castRingHom (AlgebraicClosure ℚ)))]
  have hz : Function.Injective (fun u : ↥{u : ℚ × ℚ | aeval ![u.1, u.2] p = 0 ∧
      ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i p) = 0} =>
      (![algebraMap ℚ (AlgebraicClosure ℚ) u.1.1, algebraMap ℚ (AlgebraicClosure ℚ) u.1.2] :
        Fin 2 → AlgebraicClosure ℚ)) := by
    intro u v huv
    have h0 : algebraMap ℚ (AlgebraicClosure ℚ) u.1.1 = algebraMap ℚ (AlgebraicClosure ℚ) v.1.1 :=
      congrFun huv 0
    have h1 : algebraMap ℚ (AlgebraicClosure ℚ) u.1.2 = algebraMap ℚ (AlgebraicClosure ℚ) v.1.2 :=
      congrFun huv 1
    exact Subtype.ext (Prod.ext ((algebraMap ℚ (AlgebraicClosure ℚ)).injective h0)
      ((algebraMap ℚ (AlgebraicClosure ℚ)).injective h1))
  have hcoef : ∀ (u : ↥{u : ℚ × ℚ | aeval ![u.1, u.2] p = 0 ∧
      ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i p) = 0}) (a : Fin 2 →₀ ℕ), a 0 + a 1 < 2 →
      (aeval (fun j : Fin 2 => (X j : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) +
        C ((![algebraMap ℚ (AlgebraicClosure ℚ) u.1.1,
          algebraMap ℚ (AlgebraicClosure ℚ) u.1.2] : Fin 2 → AlgebraicClosure ℚ) j))
        (map (Int.castRingHom (AlgebraicClosure ℚ)) p)).coeff a = 0 := by
    intro u a ha
    obtain ⟨h0, h1⟩ := shift_coeff
      (![algebraMap ℚ (AlgebraicClosure ℚ) u.1.1, algebraMap ℚ (AlgebraicClosure ℚ) u.1.2] :
        Fin 2 → AlgebraicClosure ℚ) (map (Int.castRingHom (AlgebraicClosure ℚ)) p)
    have hu := u.2
    rcases small_exponent a ha with rfl | rfl | rfl
    · rw [h0, eval_cast, hu.1, map_zero]
    · rw [h1 0, pderiv_map, eval_cast, hu.2 0, map_zero]
    · rw [h1 1, pderiv_map, eval_cast, hu.2 1, map_zero]
  have key : (∑ _i : ↥{u : ℚ × ℚ | aeval ![u.1, u.2] p = 0 ∧
        ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i p) = 0}, (2 : ℕ).choose 2) <
        ((map (Int.castRingHom (AlgebraicClosure ℚ)) p).totalDegree - 1).choose 2 ∨
      ((∑ _i : ↥{u : ℚ × ℚ | aeval ![u.1, u.2] p = 0 ∧
        ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i p) = 0}, (2 : ℕ).choose 2) =
        ((map (Int.castRingHom (AlgebraicClosure ℚ)) p).totalDegree - 1).choose 2 ∧
        ∃ y : Fin 2 → RatFunc (AlgebraicClosure ℚ),
          aeval y (map (Int.castRingHom (AlgebraicClosure ℚ)) p) = 0 ∧
          Transcendental (AlgebraicClosure ℚ) (y 0)) :=
    Conjectures.CenterManuscripts.PlaneSaturatedGenus (AlgebraicClosure ℚ)
      (map (Int.castRingHom (AlgebraicClosure ℚ)) p) hirr (by rw [hdegK]; omega) _ _ hz
      (fun _ => 2) (fun _ => le_refl 2) hcoef
  rw [hdegK] at key
  simp only [Nat.choose_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at key
  have hcard : {u : ℚ × ℚ | aeval ![u.1, u.2] p = 0 ∧
      ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i p) = 0}.ncard =
      Fintype.card ↥{u : ℚ × ℚ | aeval ![u.1, u.2] p = 0 ∧
      ∀ i : Fin 2, aeval ![u.1, u.2] (pderiv i p) = 0} := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hcard]
  rcases key with h | ⟨_, y, hy, hty⟩
  · exact h
  · exfalso
    apply hnpar
    refine ⟨y 0, y 1, ?_, fun h => hty h.1⟩
    have hvec : (![y 0, y 1] : Fin 2 → RatFunc (AlgebraicClosure ℚ)) = y := by
      funext k
      fin_cases k <;> rfl
    have e1 : algebraMap ℤ (RatFunc (AlgebraicClosure ℚ)) =
        (algebraMap (AlgebraicClosure ℚ) (RatFunc (AlgebraicClosure ℚ))).comp
          (Int.castRingHom (AlgebraicClosure ℚ)) := RingHom.ext_int _ _
    rw [hvec, aeval_def, e1, ← eval₂_map, ← aeval_def]
    exact hy

end SingleStrictSingularBoundAux

theorem Conjectures.CenterManuscripts.SingleStrictSingularBound : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∀ l, one l → {u | bad l u}.ncard < ((poly l).totalDegree - 1).choose 2) := by
  classical
  intro poly Z absq high K par one bad l hl
  have hdeg : 3 ≤ (poly l).totalDegree := Conjectures.CenterManuscripts.PlaneOneDegree l hl
  exact SingleStrictSingularBoundAux.main (poly l) hl.1 hdeg hl.2.2
