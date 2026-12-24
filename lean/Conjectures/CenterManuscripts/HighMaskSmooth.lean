import Mathlib

/- Statement and proof outline from Taoyu Zhu, Hilbert's Tenth Problem in Two
Variables over the Rationals, §5 (v7.2, commit 6a1c1f1dbf), as specified in
L-center-manuscripts-high-mask-smooth. The two-variable chain rule is proved
here directly by polynomial induction. -/

namespace CMSmooth

open MvPolynomial

private abbrev R := MvPolynomial (Fin 2) ℤ
private abbrev K := AlgebraicClosure ℚ

private theorem chain (g : Fin 2 → R) (i : Fin 2) (p : R) :
    pderiv i (bind₁ g p) =
      bind₁ g (pderiv 0 p) * pderiv i (g 0) +
      bind₁ g (pderiv 1 p) * pderiv i (g 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    fin_cases j <;> simp [hp, pderiv_X] <;> ring

private theorem mask_eval (h : Polynomial ℤ) (x y : K) :
    aeval ![x,y] (Polynomial.eval₂ C (X 0 : R) h) = Polynomial.aeval x h := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    simp

private theorem mask_deriv (h : Polynomial ℤ) :
    pderiv 1 (Polynomial.eval₂ C (X 0 : R) h) = 0 := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, zero_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    simp [pderiv_X]

private theorem smooth (p : R) (h : Polynomial ℤ) (c : ℤ)
    (covers : ∀ x y : K, aeval ![x,y] p = 0 →
      ¬ (∃ i : Fin 2, aeval ![x,y] (pderiv i p) ≠ 0) → Polynomial.aeval x h = 0)
    (safe : ∀ x : K, Polynomial.aeval x h = 0 → ¬ aeval ![x,(c : K)] p = 0)
    (x y : K) (q : R)
    (hq : q = bind₁ ![X 0, C c + Polynomial.eval₂ C (X 0) h * X 1] p)
    (hz : aeval ![x,y] q = 0) : ∃ i : Fin 2, aeval ![x,y] (pderiv i q) ≠ 0 := by
  let g : Fin 2 → R := ![X 0, C c + Polynomial.eval₂ C (X 0) h * X 1]
  let t := (c : K) + Polynomial.aeval x h * y
  have ev (r : R) : aeval ![x,y] (bind₁ g r) = aeval ![x,t] r := by
    rw [aeval_bind₁]
    have e : (fun j => aeval ![x,y] (g j)) = ![x,t] := by
      funext j
      fin_cases j <;> simp [g, t, mask_eval]
    rw [e]
  change q = bind₁ g p at hq
  subst q
  rw [ev] at hz
  have hn : Polynomial.aeval x h ≠ 0 := by
    intro he
    apply safe x he
    simpa [t, he] using hz
  by_contra bad
  have vanish (i : Fin 2) : aeval ![x,y] (pderiv i (bind₁ g p)) = 0 := by
    by_contra hi
    exact bad ⟨i, hi⟩
  have vy := vanish 1
  rw [chain, map_add, map_mul, map_mul, ev, ev] at vy
  have py : aeval ![x,t] (pderiv 1 p) = 0 := by
    apply (mul_eq_zero.mp (_ : aeval ![x,t] (pderiv 1 p) * Polynomial.aeval x h = 0)).resolve_right hn
    simpa [g, pderiv_mul, pderiv_X, mask_deriv, mask_eval] using vy
  have vx := vanish 0
  rw [chain, map_add, map_mul, map_mul, ev, ev, py, zero_mul, add_zero] at vx
  have px : aeval ![x,t] (pderiv 0 p) = 0 := by simpa [g] using vx
  apply hn (covers x t hz ?_)
  rintro ⟨i, hi⟩
  fin_cases i
  · exact hi px
  · exact hi py

end CMSmooth

theorem Conjectures.CenterManuscripts.HighMaskSmooth : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; let mask := fun (h : Polynomial ℤ) (x : K) => Polynomial.aeval x h; let good := fun l (h : Polynomial ℤ) (c : ℤ) => h ≠ 0 ∧ (∀ x y, root l x y → ¬ regular l x y → mask h x = 0) ∧ (∀ x, mask h x = 0 → ¬ root l x (c : K)); let sub := fun l (h : Polynomial ℤ) (c : ℤ) => let X : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0; MvPolynomial.bind₁ ![X,MvPolynomial.C c + Polynomial.eval₂ MvPolynomial.C X h * MvPolynomial.X 1] (poly l); ∀ l h c, good l h c → ∀ w, poly w = sub l h c → smooth w) := by
  classical
  intro poly Z high K root regular smooth mask good sub l h c hg w hw x y hxy
  exact CMSmooth.smooth (poly l) h c hg.2.1 hg.2.2 x y _ hw hxy
