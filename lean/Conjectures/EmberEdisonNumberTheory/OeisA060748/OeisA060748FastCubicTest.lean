import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CubicTwoCoordinateChart
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaClassDecision
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748FastCubicArithmetic
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748UnitClassLifting

/-! A cubic test using the 21 distinct cube residues modulo 27. -/

namespace OEIS.A060748

open IsDedekindDomain IsLocalRing NumberField
open scoped NumberField

private theorem eisensteinSearchDivisible_eq (n : ℕ) (p : ℤ × ℤ) :
    eisensteinSearchDivisible n p = divideLambdaPow n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases h : divideLambda p <;> simp [eisensteinSearchDivisible, divideLambdaPow, h, ih]

private theorem pairEval_add {R : Type*} [CommRing R] (w : R) (a b : ℤ × ℤ) :
    eisensteinPairEval w (eisensteinSearchAdd a b) = eisensteinPairEval w a + eisensteinPairEval w b := by
  simp only [eisensteinPairEval, eisensteinSearchAdd, Int.cast_add]
  ring

private theorem pairEval_uniformizerPow {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 2 + w + 1 = 0) (n : ℕ) :
    eisensteinPairEval w (eisensteinUniformizerPow n) = (1 - w) ^ n := by
  induction n with
  | zero => simp [eisensteinUniformizerPow, eisensteinPairEval]
  | succ n ih =>
    have h : eisensteinPairEval w (1, -1) = 1 - w := by
      simp [eisensteinPairEval, sub_eq_add_neg]
    rw [eisensteinUniformizerPow, eisensteinPairEval_mul hw, h, ih, pow_succ]

private theorem pairEval_cube {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 2 + w + 1 = 0) (x : ℤ × ℤ) :
    eisensteinPairEval w (eisensteinCoordCube x) = eisensteinPairEval w x ^ 3 := by
  simp only [eisensteinCoordCube, eisensteinPairEval_mul hw]
  ring

private theorem pairEval_dvd_reduce {R : Type*} [CommRing R] (w : R) (x : ℤ × ℤ) :
    (27 : R) ∣ eisensteinPairEval w (eisensteinReduceTwentySeven x) - eisensteinPairEval w x := by
  have hx (a : ℤ) : ((a % 27 : ℤ) : R) - (a : R) = -(27 : R) * ((a / 27 : ℤ) : R) := by
    have h : a % 27 - a = -(27 : ℤ) * (a / 27) := by omega
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
      using congrArg (fun t : ℤ => (t : R)) h
  refine ⟨-(eisensteinPairEval w (x.1 / 27, x.2 / 27)), ?_⟩
  simp only [eisensteinPairEval, eisensteinReduceTwentySeven]
  linear_combination hx x.1 + w * hx x.2

private theorem pairEval_completion {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ω : K} (hω : IsPrimitiveRoot ω 3) (p : ℤ × ℤ) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let f := algebraMap (𝓞 K) R
    eisensteinPairEval (f hω.toInteger) p = f ((p.1 : 𝓞 K) + p.2 * hω.toInteger) := by
  simp only [eisensteinPairEval, map_add, map_intCast, map_mul]

section Completion

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

set_option maxHeartbeats 1500000 in
private theorem fastChart_correct {ω : K} (hω : IsPrimitiveRoot ω 3) (a b c : ℤ × ℤ)
    (d : ℕ) (hd : d < 3) (hc : divideLambda c = none) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    lambdaCubicChartFast a b c d = true ↔
      ∃ x y z : R, IsUnit z ∧ eisensteinPairEval w a * x ^ 3 +
        eisensteinPairEval w b * y ^ 3 + (1 - w) ^ d * eisensteinPairEval w c * z ^ 3 = 0 := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let f := algebraMap (𝓞 K) R
  let w := f hω.toInteger
  let π := 1 - w
  let rep := fun p : EisensteinModNine => eisensteinPairEval w (eisensteinLiftNine p)
  let _ : HenselianLocalRing R := adicCompletionIntegers_henselianLocalRing (K := K) v
  have hw : w ^ 2 + w + 1 = 0 := eisensteinCompletionRoot_relation hω
  have hw₃ : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hwu : IsUnit w := .of_mul_eq_one (w ^ 2) (by simpa only [pow_succ'] using hw₃)
  have hπ₂ : π ^ 2 = -3 * w := by dsimp only [π]; linear_combination hw
  have hπ₄ : π ^ 4 = (9 : R) * w ^ 2 := by
    calc
      _ = (π ^ 2) ^ 2 := by rw [← pow_mul]
      _ = _ := by rw [hπ₂]; ring
  have hπ₆ : π ^ 6 = -(27 : R) := by
    calc
      _ = (π ^ 2) ^ 3 := by rw [← pow_mul]
      _ = _ := by rw [hπ₂, mul_pow, hw₃, mul_one]; norm_num
  have hI : Ideal.span ({π ^ 4} : Set R) = Ideal.span ({(9 : R)} : Set R) := by
    rw [hπ₄]
    exact Ideal.span_singleton_mul_right_unit (hwu.pow 2) 9
  have hrep : Function.Surjective fun p =>
      Ideal.Quotient.mk (Ideal.span ({π ^ 4} : Set R)) (rep p) := by
    rw [hI]
    change Function.Surjective fun p : EisensteinModNine =>
      Ideal.Quotient.mk (Ideal.span ({(9 : R)} : Set R))
        (eisensteinPairEval (f hω.toInteger) (eisensteinLiftNine p))
    have hEval (p : EisensteinModNine) :
        eisensteinPairEval (f hω.toInteger) (eisensteinLiftNine p) =
          f (eisensteinModNineRep hω p) := by
      simpa only [eisensteinLiftNine, eisensteinModNineRep, Int.cast_natCast]
        using pairEval_completion hω (eisensteinLiftNine p)
    simp only [hEval]
    exact eisensteinCompletionModNineRep_surjective hω
  have hunit : IsUnit (-(w ^ 2)) := (hwu.pow 2).neg
  have hthree : (3 : R) = π ^ 2 * (hunit.unit : R) := by
    rw [hunit.unit_spec, hπ₂]
    calc
      (3 : R) = (3 : R) * w ^ 3 := by rw [hw₃, mul_one]
      _ = _ := by ring
  have hc' : IsUnit (eisensteinPairEval w c) := by
    rw [show w = f hω.toInteger from rfl, pairEval_completion hω]
    exact (eisenstein_completion_isUnit_iff_divideLambda_eq_none hω c).mpr hc
  have h := cubic_chart_unit_iff_two_coordinate_congruence
    (eisensteinCompletionRoot_sub_one_mem_maximalIdeal hω) hunit.unit hthree rep hrep
    (eisensteinPairEval w a) (eisensteinPairEval w b) hc'.unit d hd
  rw [hc'.unit_spec] at h
  change lambdaCubicChartFast a b c d = true ↔ _
  rw [h, lambdaCubicChartFast, List.any_eq_true]
  simp only [List.any_eq_true, mem_lambdaSearchCubes, eisensteinSearchDivisible_eq]
  have hdiv (p q : EisensteinModNine) :
      divideLambdaPow (d + 4)
        (eisensteinSearchAdd (eisensteinSearchAdd
          (eisensteinCoordMul a
            (eisensteinReduceTwentySeven (eisensteinCoordCube (eisensteinLiftNine p))))
          (eisensteinCoordMul b
            (eisensteinReduceTwentySeven (eisensteinCoordCube (eisensteinLiftNine q)))))
          (eisensteinCoordMul (eisensteinUniformizerPow d) c)) = true ↔
      π ^ (d + 4) ∣ eisensteinPairEval w a * (rep p) ^ 3 +
        eisensteinPairEval w b * (rep q) ^ 3 + π ^ d * eisensteinPairEval w c := by
    have hdiv' (u : ℤ × ℤ) :
        divideLambdaPow (d + 4) u = true ↔ π ^ (d + 4) ∣ eisensteinPairEval w u := by
      simpa only [π, w, ← pairEval_completion hω] using divideLambdaPow_correct hω (d + 4) u
    rw [hdiv']
    simp only [pairEval_add, eisensteinPairEval_mul hw, pairEval_uniformizerPow hw]
    let t (i : EisensteinModNine) :=
      eisensteinPairEval w (eisensteinReduceTwentySeven (eisensteinCoordCube (eisensteinLiftNine i)))
    have hdiff (i : EisensteinModNine) : π ^ (d + 4) ∣ t i - (rep i) ^ 3 := by
      apply (pow_dvd_pow π (by omega : d + 4 ≤ 6)).trans
      have h' := pairEval_dvd_reduce w (eisensteinCoordCube (eisensteinLiftNine i))
      rw [pairEval_cube hw] at h'
      simpa only [t, rep, hπ₆, neg_dvd] using h'
    let A := eisensteinPairEval w a
    let B := eisensteinPairEval w b
    let C := π ^ d * eisensteinPairEval w c
    change (π ^ (d + 4) ∣ A * t p + B * t q + C) ↔
      π ^ (d + 4) ∣ A * (rep p) ^ 3 + B * (rep q) ^ 3 + C
    have hsub : π ^ (d + 4) ∣
        (A * t p + B * t q + C) - (A * (rep p) ^ 3 + B * (rep q) ^ 3 + C) := by
      convert dvd_add (dvd_mul_of_dvd_right (hdiff p) A)
        (dvd_mul_of_dvd_right (hdiff q) B) using 1
      ring
    constructor
    · intro hh
      have h := dvd_sub hh hsub
      rw [sub_sub_cancel] at h
      exact h
    · intro hh
      have h := dvd_add hsub hh
      rw [sub_add_cancel] at h
      exact h
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hpq⟩
    exact ⟨p, q, (hdiv p q).mp hpq⟩
  · rintro ⟨p, q, hpq⟩
    exact ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, (hdiv p q).mpr hpq⟩

set_option maxHeartbeats 1500000 in
/-- The two-coordinate search gives the same Boolean answer as the
certified search over all three residue coordinates. -/
theorem lambdaCubicSolubleFast_eq {ω : K} (hω : IsPrimitiveRoot ω 3) (r s : Fin 3)
    (b c : ℤ × ℤ) (hb : divideLambda b = none) (hc : divideLambda c = none) :
    lambdaCubicSolubleFast r s b c = lambdaCubicSoluble r s b c := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let C := v.adicCompletion K
  let f := algebraMap (𝓞 K) R
  let w := f hω.toInteger
  let π := 1 - w
  let B := π ^ r.val * eisensteinPairEval w b
  let D := π ^ s.val * eisensteinPairEval w c
  have hw := eisensteinCompletionRoot_relation hω
  have hB : eisensteinPairEval w (eisensteinCoordMul (eisensteinUniformizerPow r.val) b) = B := by
    dsimp only [B, π]
    rw [eisensteinPairEval_mul hw, pairEval_uniformizerPow hw]
  have hD : eisensteinPairEval w (eisensteinCoordMul (eisensteinUniformizerPow s.val) c) = D := by
    dsimp only [D, π]
    rw [eisensteinPairEval_mul hw, pairEval_uniformizerPow hw]
  have h1 : divideLambda (1, 0) = none := by decide
  have hOne : eisensteinPairEval w (1, 0) = 1 := by simp [eisensteinPairEval]
  have hx := fastChart_correct hω (eisensteinCoordMul (eisensteinUniformizerPow r.val) b)
    (eisensteinCoordMul (eisensteinUniformizerPow s.val) c) (1, 0) 0 (by decide) h1
  have hy := fastChart_correct hω (1, 0)
    (eisensteinCoordMul (eisensteinUniformizerPow s.val) c) b r.val r.isLt hb
  have hz := fastChart_correct hω (1, 0)
    (eisensteinCoordMul (eisensteinUniformizerPow r.val) b) c s.val s.isLt hc
  have hfrac := primitive_cubic_iff_fraction_field (K := C) (1 : R) B D
  have hf : lambdaCubicSoluble r s b c = true ↔
      ∃ x y z : R, (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧
        x ^ 3 + B * y ^ 3 + D * z ^ 3 = 0 := by
    have E (p : ℤ × ℤ) :
        eisensteinPairEval w p = f ((p.1 : 𝓞 K) + p.2 * hω.toInteger) :=
      pairEval_completion hω p
    have h := lambdaCubicSoluble_correct hω r s b c hb hc
    dsimp only at h
    refine h.trans ?_
    simpa only [B, D, w, π, f, map_mul, map_pow, map_one, one_mul, E b, E c]
      using hfrac.symm
  dsimp only at hx hy hz
  apply Bool.eq_iff_iff.mpr
  rw [hf, lambdaCubicSolubleFast, Bool.or_eq_true, Bool.or_eq_true, hx, hy, hz]
  let E := eisensteinPairEval w
  let b' := eisensteinCoordMul (eisensteinUniformizerPow r.val) b
  let c' := eisensteinCoordMul (eisensteinUniformizerPow s.val) c
  change ((∃ x y z : R, IsUnit z ∧
      E b' * x ^ 3 + E c' * y ^ 3 + π ^ 0 * E (1, 0) * z ^ 3 = 0) ∨
      (∃ x y z : R, IsUnit z ∧ E (1, 0) * x ^ 3 + E c' * y ^ 3 + B * z ^ 3 = 0) ∨
      (∃ x y z : R, IsUnit z ∧ E (1, 0) * x ^ 3 + E b' * y ^ 3 + D * z ^ 3 = 0)) ↔ _
  have hB' : E b' = B := hB
  have hD' : E c' = D := hD
  have hOne' : E (1, 0) = 1 := hOne
  simp only [hB', hD', hOne', pow_zero, one_mul]
  constructor
  · rintro (⟨y, z, x, hunit, heq⟩ | ⟨x, z, y, hunit, heq⟩ | ⟨x, y, z, hunit, heq⟩)
    · exact ⟨x, y, z, Or.inl hunit, by simpa only [add_comm, add_left_comm, add_assoc] using heq⟩
    · exact ⟨x, y, z, Or.inr (Or.inl hunit), by
        simpa only [add_comm, add_left_comm, add_assoc] using heq⟩
    · exact ⟨x, y, z, Or.inr (Or.inr hunit), heq⟩
  · rintro ⟨x, y, z, hx | hy | hz, heq⟩
    · exact Or.inl ⟨y, z, x, hx, by simpa only [add_comm, add_left_comm, add_assoc] using heq⟩
    · exact Or.inr (Or.inl ⟨x, z, y, hy, by
        simpa only [add_comm, add_left_comm, add_assoc] using heq⟩)
    · exact Or.inr (Or.inr ⟨x, y, z, hz, heq⟩)

theorem lambdaClassCubicSolubleFast_eq {ω : K} (hω : IsPrimitiveRoot ω 3)
    (m b : LambdaClass) :
    lambdaClassCubicSolubleFast m b = lambdaClassCubicSoluble m b :=
  lambdaCubicSolubleFast_eq hω b.1 (lambdaClassSub m b).1 _ _
    (lambdaUnitRep_divideLambda b.2) (lambdaUnitRep_divideLambda (lambdaClassSub m b).2)

end Completion

end OEIS.A060748

#print axioms OEIS.A060748.lambdaCubicSolubleFast_eq
#print axioms OEIS.A060748.lambdaClassCubicSolubleFast_eq
