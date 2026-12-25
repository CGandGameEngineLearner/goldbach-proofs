import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CompletionDivisibility
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CubicChartCongruence
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748EisensteinCubicCriterion

/-! The coordinate decision procedure for a normalized cubic at the Eisenstein prime. -/

namespace OEIS.A060748

open IsDedekindDomain IsLocalRing
open scoped NumberField

private def coordsOfResidue (p : Fin 9 × Fin 9) : ℤ × ℤ := (p.1.val, p.2.val)

private def coordAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)

private def coordMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)

private def coordPow (a : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => coordMul (coordPow a n) a

private def coeffResidual (a b c : ℤ × ℤ) (d : ℕ) (i j k : Fin 9 × Fin 9) : ℤ × ℤ :=
  coordAdd
    (coordAdd (coordMul a (coordPow (coordsOfResidue i) 3))
      (coordMul b (coordPow (coordsOfResidue j) 3)))
    (coordMul (coordMul (coordPow (1, -1) d) c) (coordPow (coordsOfResidue k) 3))

private def coordChartTest (a b c : ℤ × ℤ) (d : ℕ) : Bool :=
  decide (∃ i j k : Fin 9 × Fin 9, divideLambda (coordsOfResidue k) = none ∧
    divideLambdaPow (d + 4) (coeffResidual a b c d i j k) = true)

/-- For integral coordinate pairs `b` and `c` that are local units, test the
three charts of the cubic with coefficients `1`, `λ ^ r * b`, and `λ ^ s * c`. -/
def lambdaCubicSoluble (r s : Fin 3) (b c : ℤ × ℤ) : Bool :=
  let b' := coordMul (coordPow (1, -1) r.val) b
  let c' := coordMul (coordPow (1, -1) s.val) c
  coordChartTest b' c' (1, 0) 0 ||
    (coordChartTest (1, 0) c' b r.val || coordChartTest (1, 0) b' c s.val)

private def coordEval {R : Type*} [CommRing R] (w : R) (p : ℤ × ℤ) : R :=
  (p.1 : R) + (p.2 : R) * w

private theorem coordEval_add {R : Type*} [CommRing R] (w : R) (a b : ℤ × ℤ) :
    coordEval w (coordAdd a b) = coordEval w a + coordEval w b := by
  simp only [coordEval, coordAdd, Int.cast_add]
  ring

private theorem coordEval_mul {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 + w + 1 = 0)
    (a b : ℤ × ℤ) : coordEval w (coordMul a b) = coordEval w a * coordEval w b := by
  simp only [coordEval, coordMul, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination -(a.2 : R) * (b.2 : R) * hw

private theorem coordEval_pow {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 + w + 1 = 0)
    (a : ℤ × ℤ) (n : ℕ) : coordEval w (coordPow a n) = coordEval w a ^ n := by
  induction n with
  | zero => simp [coordPow, coordEval]
  | succ n ih => rw [coordPow, coordEval_mul hw, ih, pow_succ]

private theorem coordEval_lambda {R : Type*} [CommRing R] (w : R) :
    coordEval w (1, -1) = 1 - w := by simp [coordEval, sub_eq_add_neg]

section Completion

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

private theorem coordChartTest_correct {ω : K} (hω : IsPrimitiveRoot ω 3)
    (a b c : ℤ × ℤ) (d : ℕ)
    (u : ((eisensteinPrime hω).adicCompletionIntegers K)ˣ)
    (hu : (u : (eisensteinPrime hω).adicCompletionIntegers K) =
      algebraMap (𝓞 K) _ ((c.1 : 𝓞 K) + c.2 * hω.toInteger)) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    let rep := fun p : Fin 9 × Fin 9 => algebraMap (𝓞 K) R (eisensteinModNineRep hω p)
    cubicChartTest (Ideal.span ({(9 : R)} : Set R)) (1 - w) rep
        (coordEval w a) (coordEval w b) u d ↔ coordChartTest a b c d = true := by
  let R := (eisensteinPrime hω).adicCompletionIntegers K
  let f := algebraMap (𝓞 K) R
  let w := f hω.toInteger
  let π := 1 - w
  let rep := fun p : Fin 9 × Fin 9 => f (eisensteinModNineRep hω p)
  have hw : w ^ 2 + w + 1 = 0 := eisensteinCompletionRoot_relation hω
  have hw₃ : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hwu : IsUnit w := .of_mul_eq_one (w ^ 2) (by simpa only [pow_succ'] using hw₃)
  have hπ₂ : π ^ 2 = -3 * w := by dsimp only [π]; linear_combination hw
  have hπ₄ : π ^ 4 = (9 : R) * w ^ 2 := by
    calc
      _ = (π ^ 2) ^ 2 := by rw [← pow_mul]
      _ = _ := by rw [hπ₂]; ring
  have hI : Ideal.span ({π ^ 4} : Set R) = Ideal.span ({(9 : R)} : Set R) := by
    rw [hπ₄]
    exact Ideal.span_singleton_mul_right_unit (hwu.pow 2) 9
  have hrep : Function.Surjective fun i =>
      Ideal.Quotient.mk (Ideal.span ({π ^ 4} : Set R)) (rep i) := by
    rw [hI]
    exact eisensteinCompletionModNineRep_surjective hω
  have hmap (p : ℤ × ℤ) : coordEval w p = f ((p.1 : 𝓞 K) + p.2 * hω.toInteger) := by
    simp only [coordEval, w, map_add, map_intCast, map_mul]
  have hrep_eval (i : Fin 9 × Fin 9) : coordEval w (coordsOfResidue i) = rep i := by
    rw [hmap]
    simp only [rep, coordsOfResidue, eisensteinModNineRep, Int.cast_natCast]
  have hunit (k : Fin 9 × Fin 9) : IsUnit (rep k) ↔ divideLambda (coordsOfResidue k) = none := by
    rw [← hrep_eval, hmap]
    exact eisenstein_completion_isUnit_iff_divideLambda_eq_none hω _
  have heval (i j k : Fin 9 × Fin 9) :
      coordEval w (coeffResidual a b c d i j k) =
        coordEval w a * (rep i) ^ 3 + coordEval w b * (rep j) ^ 3 +
          π ^ d * (u : R) * (rep k) ^ 3 := by
    rw [show (u : R) = coordEval w c from hu.trans (hmap c).symm]
    simp only [coeffResidual, coordEval_add, coordEval_mul hw, coordEval_pow hw,
      coordEval_lambda, hrep_eval, π]
  have hdiv (i j k : Fin 9 × Fin 9) :
      divideLambdaPow (d + 4) (coeffResidual a b c d i j k) = true ↔
        π ^ (d + 4) ∣ coordEval w a * (rep i) ^ 3 + coordEval w b * (rep j) ^ 3 +
          π ^ d * (u : R) * (rep k) ^ 3 := by
    rw [← heval, hmap]
    exact divideLambdaPow_correct hω _ _
  change cubicChartTest (Ideal.span ({(9 : R)} : Set R)) π rep
    (coordEval w a) (coordEval w b) u d ↔ _
  rw [← hI, cubicChartTest_iff_pow_dvd (eisensteinCompletionRoot_sub_one_mem_maximalIdeal hω)
    rep hrep, coordChartTest, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, k, hk, hd⟩
    exact ⟨i, j, k, (hunit k).mp hk, (hdiv i j k).mpr hd⟩
  · rintro ⟨i, j, k, hk, hd⟩
    exact ⟨i, j, k, (hunit k).mpr hk, (hdiv i j k).mp hd⟩

/-- The coordinate decision procedure is equivalent to solubility in the
completion. The two supplied coordinates must represent local units. -/
theorem lambdaCubicSoluble_correct {ω : K} (hω : IsPrimitiveRoot ω 3) (r s : Fin 3)
    (b c : ℤ × ℤ) (hb : divideLambda b = none) (hc : divideLambda c = none) :
    let v := eisensteinPrime hω
    let R := v.adicCompletionIntegers K
    let C := v.adicCompletion K
    let f := algebraMap (𝓞 K) R
    let g := algebraMap R C
    let π := 1 - f hω.toInteger
    lambdaCubicSoluble r s b c = true ↔
      ∃ x y z : C, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 3 +
        g π ^ r.val * g (f ((b.1 : 𝓞 K) + b.2 * hω.toInteger)) * y ^ 3 +
        g π ^ s.val * g (f ((c.1 : 𝓞 K) + c.2 * hω.toInteger)) * z ^ 3 = 0 := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let f := algebraMap (𝓞 K) R
  have hB := (eisenstein_completion_isUnit_iff_divideLambda_eq_none hω b).mpr hb
  have hC := (eisenstein_completion_isUnit_iff_divideLambda_eq_none hω c).mpr hc
  let B : Rˣ := hB.unit
  let C : Rˣ := hC.unit
  have hBu : (B : R) = f ((b.1 : 𝓞 K) + b.2 * hω.toInteger) := hB.unit_spec
  have hCu : (C : R) = f ((c.1 : 𝓞 K) + c.2 * hω.toInteger) := hC.unit_spec
  have h1 : (↑(1 : Rˣ) : R) = f (((1 : ℤ) : 𝓞 K) + (0 : ℤ) * hω.toInteger) := by simp
  let b' := coordMul (coordPow (1, -1) r.val) b
  let c' := coordMul (coordPow (1, -1) s.val) c
  have hx := (coordChartTest_correct hω b' c' (1, 0) 0 1 h1).symm
  have hy := (coordChartTest_correct hω (1, 0) c' b r.val B hBu).symm
  have hz := (coordChartTest_correct hω (1, 0) b' c s.val C hCu).symm
  have hEval (p : ℤ × ℤ) :
      coordEval (algebraMap (𝓞 K) ((eisensteinPrime hω).adicCompletionIntegers K)
        hω.toInteger) p = f ((p.1 : 𝓞 K) + p.2 * hω.toInteger) := by
    change coordEval (f hω.toInteger) p = _
    simp only [coordEval, map_add, map_intCast, map_mul]
  have hEvalOne : coordEval (algebraMap (𝓞 K) ((eisensteinPrime hω).adicCompletionIntegers K)
      hω.toInteger) (1, 0) = 1 := by simp [coordEval]
  have hlocal := eisenstein_completion_cubic_iff_mod_nine hω B C r.isLt s.isLt
  dsimp only at hx hy hz hlocal ⊢
  rw [hBu, hCu] at hlocal
  rw [lambdaCubicSoluble, Bool.or_eq_true, Bool.or_eq_true, hx, hy, hz]
  refine Iff.trans ?_ hlocal.symm
  simp only [b', c', coordEval_mul (eisensteinCompletionRoot_relation hω),
    coordEval_pow (eisensteinCompletionRoot_relation hω), coordEval_lambda]
  simp only [hEval b, hEval c, hEvalOne]

end Completion

end OEIS.A060748

#print axioms OEIS.A060748.lambdaCubicSoluble_correct
