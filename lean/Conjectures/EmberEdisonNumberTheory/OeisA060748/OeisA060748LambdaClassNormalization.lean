import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaClassDecision
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748CompletionHenselian
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748UnitClassLifting

/-! Normalizing integral coefficients and deciding their cubics in the completion. -/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem eisenstein_pair_isUnit_iff_divideLambda_eq_none {ω : K}
    (hω : IsPrimitiveRoot ω 3) (p : ℤ × ℤ) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    IsUnit (eisensteinPairEval w p) ↔ divideLambda p = none := by
  simpa only [eisensteinPairEval, map_add, map_mul, map_intCast] using
    eisenstein_completion_isUnit_iff_divideLambda_eq_none hω p

theorem eisenstein_completion_uniformizer_ne_zero {ω : K} (hω : IsPrimitiveRoot ω 3) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    1 - algebraMap (𝓞 K) R hω.toInteger ≠ 0 := by
  let R := (eisensteinPrime hω).adicCompletionIntegers K
  let f := algebraMap (𝓞 K) R
  change 1 - f hω.toInteger ≠ 0
  rw [← f.map_one, ← f.map_sub, ← map_zero f]
  exact (FaithfulSMul.algebraMap_injective (𝓞 K) R).ne
    (by rw [← neg_sub, neg_ne_zero]; exact hω.zeta_sub_one_prime'.ne_zero)

/-- A unit with a given finite class is the corresponding representative
times a cube in the completed valuation ring. -/
theorem lambdaUnitClassOf_correct {ω : K} (hω : IsPrimitiveRoot ω 3) (p : ℤ × ℤ)
    (hp : divideLambda p = none) {d : LambdaUnitClass}
    (hd : lambdaUnitClassOf (eisensteinReduceNine p) = some d) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    ∃ u : R, eisensteinPairEval w p =
      eisensteinPairEval w (eisensteinLiftNine (lambdaUnitRep d)) * u ^ 3 := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let w := algebraMap (𝓞 K) R hω.toInteger
  let _ : HenselianLocalRing R := adicCompletionIntegers_henselianLocalRing (K := K) v
  have hs := lambdaUnitClassOf_spec (eisensteinReduceNine p)
  rw [(eisensteinUnitNine_reduce_iff p).mpr hp] at hs
  obtain ⟨e, he, hs⟩ := hs
  have hed : e = d := Option.some.inj (he.symm.trans hd)
  subst e
  apply eisenstein_unit_mul_cube_of_signed_mod_nine (w := w)
    (eisensteinCompletionRoot_relation hω)
    (eisensteinCompletionRoot_sub_one_mem_maximalIdeal hω)
    ((eisenstein_pair_isUnit_iff_divideLambda_eq_none hω p).mpr hp)
    ((eisenstein_pair_isUnit_iff_divideLambda_eq_none hω _).mpr (lambdaUnitRep_divideLambda d))
  change Ideal.Quotient.mk (eisensteinNineIdeal R) (eisensteinPairEval w p) =
      eisensteinEvalNine w (lambdaUnitRep d) ∨
    Ideal.Quotient.mk (eisensteinNineIdeal R) (eisensteinPairEval w p) =
      -eisensteinEvalNine w (lambdaUnitRep d)
  rw [← eisensteinEvalNine_reduce]
  rcases hs with hs | hs
  · exact Or.inl (congrArg (eisensteinEvalNine w) hs)
  · exact Or.inr ((congrArg (eisensteinEvalNine w) hs).trans (eisensteinEvalNine_neg w _))

/-- Each nonzero integral Eisenstein coordinate is its class representative
times a nonzero cube in the completion. -/
theorem lambdaClassOf_correct {ω : K} (hω : IsPrimitiveRoot ω 3) (p : ℤ × ℤ)
    (hp : p ≠ (0, 0)) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    ∃ d : LambdaClass, lambdaClassOf p = some d ∧
      ∃ u : R, u ≠ 0 ∧ eisensteinPairEval w p = lambdaClassRepEval w d * u ^ 3 := by
  let R := (eisensteinPrime hω).adicCompletionIntegers K
  let f := algebraMap (𝓞 K) R
  let w := f hω.toInteger
  obtain ⟨e, q, hf, hq, he⟩ := factorLambda_spec hω p hp
  have hs := lambdaUnitClassOf_spec (eisensteinReduceNine q)
  rw [(eisensteinUnitNine_reduce_iff q).mpr hq] at hs
  obtain ⟨d, hd, _⟩ := hs
  let r := Fin.ofNat 3 e
  have hclass : lambdaClassOf p = some (r, d) := by simp [lambdaClassOf, hf, hd, r]
  have heval : eisensteinPairEval w p = (1 - w) ^ e * eisensteinPairEval w q := by
    simpa only [eisensteinPairEval, map_add, map_intCast, map_mul, map_pow, map_sub, map_one]
      using congrArg f he
  obtain ⟨t, ht⟩ := lambdaUnitClassOf_correct hω q hq hd
  have htnz : t ≠ 0 := by
    intro hz
    have hqu := (eisenstein_pair_isUnit_iff_divideLambda_eq_none hω q).mpr hq
    apply hqu.ne_zero
    rw [ht, hz, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero]
  have hpow : (1 - w) ^ e = (1 - w) ^ r.val * ((1 - w) ^ (e / 3)) ^ 3 := by
    calc
      (1 - w) ^ e = (1 - w) ^ (r.val + (e / 3) * 3) := by
        congr 1
        change e = e % 3 + (e / 3) * 3
        omega
      _ = _ := by rw [pow_add, pow_mul]
  refine ⟨(r, d), hclass, (1 - w) ^ (e / 3) * t,
    mul_ne_zero (pow_ne_zero _ (eisenstein_completion_uniformizer_ne_zero hω)) htnz, ?_⟩
  change eisensteinPairEval w p =
    lambdaClassRepEval w (r, d) * ((1 - w) ^ (e / 3) * t) ^ 3
  rw [heval, ht, hpow, lambdaClassRepEval]
  simp only [eisensteinPairEval]
  ring

/-- The representatives for `e` and `d - e` multiply to the representative
for `d` times a nonzero cube. -/
theorem lambdaClassRepEval_mul_sub {ω : K} (hω : IsPrimitiveRoot ω 3) (d e : LambdaClass) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    ∃ u : R, u ≠ 0 ∧
      lambdaClassRepEval w e * lambdaClassRepEval w (lambdaClassSub d e) =
        lambdaClassRepEval w d * u ^ 3 := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let w := algebraMap (𝓞 K) R hω.toInteger
  let _ : HenselianLocalRing R := adicCompletionIntegers_henselianLocalRing (K := K) v
  let g := lambdaClassSub d e
  let b (c : LambdaClass) := eisensteinPairEval w (eisensteinLiftNine (lambdaUnitRep c.2))
  have hb (c : LambdaClass) : IsUnit (b c) :=
    (eisenstein_pair_isUnit_iff_divideLambda_eq_none hω _).mpr (lambdaUnitRep_divideLambda c.2)
  have hw := eisensteinCompletionRoot_relation hω
  have hq : Ideal.Quotient.mk (eisensteinNineIdeal R) (b e * b g) =
        Ideal.Quotient.mk (eisensteinNineIdeal R) (b d) ∨
      Ideal.Quotient.mk (eisensteinNineIdeal R) (b e * b g) =
        -Ideal.Quotient.mk (eisensteinNineIdeal R) (b d) := by
    rw [map_mul]
    change (eisensteinEvalNine w (lambdaUnitRep e.2) * eisensteinEvalNine w (lambdaUnitRep g.2) =
        eisensteinEvalNine w (lambdaUnitRep d.2)) ∨
      (eisensteinEvalNine w (lambdaUnitRep e.2) * eisensteinEvalNine w (lambdaUnitRep g.2) =
        -eisensteinEvalNine w (lambdaUnitRep d.2))
    rw [← eisensteinEvalNine_mul hw]
    rcases lambdaUnitRep_sub d.2 e.2 with h | h
    · exact Or.inl (congrArg (eisensteinEvalNine w) h)
    · exact Or.inr ((congrArg (eisensteinEvalNine w) h).trans (eisensteinEvalNine_neg w _))
  obtain ⟨t, ht⟩ := eisenstein_unit_mul_cube_of_signed_mod_nine hw
    (eisensteinCompletionRoot_sub_one_mem_maximalIdeal hω) ((hb e).mul (hb g)) (hb d) hq
  have htnz : t ≠ 0 := by
    intro hz
    apply ((hb e).mul (hb g)).ne_zero
    rw [ht, hz, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero]
  have hfin : e.1 + g.1 = d.1 := by
    change e.1 + (d.1 - e.1) = d.1
    rw [add_comm, sub_add_cancel]
  let n := e.1.val + g.1.val
  have hmod : n % 3 = d.1.val := congrArg Fin.val hfin
  have hpow : (1 - w) ^ n = (1 - w) ^ d.1.val * ((1 - w) ^ (n / 3)) ^ 3 := by
    calc
      (1 - w) ^ n = (1 - w) ^ (d.1.val + (n / 3) * 3) := by
        congr 1
        omega
      _ = _ := by rw [pow_add, pow_mul]
  refine ⟨(1 - w) ^ (n / 3) * t,
    mul_ne_zero (pow_ne_zero _ (eisenstein_completion_uniformizer_ne_zero hω)) htnz, ?_⟩
  change lambdaClassRepEval w e * lambdaClassRepEval w g =
    lambdaClassRepEval w d * ((1 - w) ^ (n / 3) * t) ^ 3
  calc
    _ = (1 - w) ^ n * (b e * b g) := by
      simp only [n, pow_add, lambdaClassRepEval, b, eisensteinPairEval]
      ring
    _ = _ := by
      rw [hpow, ht]
      simp only [lambdaClassRepEval, b, eisensteinPairEval]
      ring


/-- For nonzero integral coefficients, the finite class decision tests the
cubic with coefficients `1`, `b`, and `m / b` in the completion. -/
theorem lambdaClassCubicSoluble_integral_correct {ω : K} (hω : IsPrimitiveRoot ω 3)
    (m b : ℤ × ℤ) (hm : m ≠ (0, 0)) (hb : b ≠ (0, 0)) :
    let v := eisensteinPrime hω
    let R := v.adicCompletionIntegers K
    let C := v.adicCompletion K
    let w := algebraMap (𝓞 K) R hω.toInteger
    let f := algebraMap R C
    ∃ d e : LambdaClass, lambdaClassOf m = some d ∧ lambdaClassOf b = some e ∧
      (lambdaClassCubicSoluble d e = true ↔
        lambdaCubicHasPoint (f (eisensteinPairEval w b))
          (f (eisensteinPairEval w m) / f (eisensteinPairEval w b))) := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let C := v.adicCompletion K
  let w := algebraMap (𝓞 K) R hω.toInteger
  let f := algebraMap R C
  have hf := FaithfulSMul.algebraMap_injective R C
  obtain ⟨d, hd, um, hum, hme⟩ := lambdaClassOf_correct hω m hm
  obtain ⟨e, he, ub, hub, hbe⟩ := lambdaClassOf_correct hω b hb
  obtain ⟨s, hs, hprod⟩ := lambdaClassRepEval_mul_sub hω d e
  let a := f (lambdaClassRepEval w e)
  let c := f (lambdaClassRepEval w (lambdaClassSub d e))
  let M := f (lambdaClassRepEval w d)
  let u := f um
  let t := f ub
  let z := f s
  have hu₀ : u ≠ 0 := by simpa only [map_zero, u] using hf.ne hum
  have ht₀ : t ≠ 0 := by simpa only [map_zero, t] using hf.ne hub
  have hz₀ : z ≠ 0 := by simpa only [map_zero, z] using hf.ne hs
  have ha₀ : a ≠ 0 := by
    change f (lambdaClassRepEval w e) ≠ 0
    rw [← f.map_zero]
    apply hf.ne
    change (1 - w) ^ e.1.val *
      eisensteinPairEval w (eisensteinLiftNine (lambdaUnitRep e.2)) ≠ 0
    refine mul_ne_zero (pow_ne_zero _ (eisenstein_completion_uniformizer_ne_zero hω)) ?_
    exact ((eisenstein_pair_isUnit_iff_divideLambda_eq_none hω _).mpr
      (lambdaUnitRep_divideLambda e.2)).ne_zero
  have hm' : f (eisensteinPairEval w m) = M * u ^ 3 := by
    simpa only [M, u, map_mul, map_pow] using congrArg f hme
  have hb' : f (eisensteinPairEval w b) = a * t ^ 3 := by
    simpa only [a, t, map_mul, map_pow] using congrArg f hbe
  have hp' : a * c = M * z ^ 3 := by
    simpa only [a, c, M, z, map_mul, map_pow] using congrArg f hprod
  have hratio : f (eisensteinPairEval w m) / f (eisensteinPairEval w b) =
      c * (u / (z * t)) ^ 3 := by
    rw [hm', hb']
    apply (div_eq_iff (mul_ne_zero ha₀ (pow_ne_zero _ ht₀))).mpr
    apply (mul_right_cancel₀ (pow_ne_zero _ hz₀))
    have hcancel : (u / (z * t)) ^ 3 * (z * t) ^ 3 = u ^ 3 := by
      rw [← mul_pow, div_mul_cancel₀ _ (mul_ne_zero hz₀ ht₀)]
    calc
      (M * u ^ 3) * z ^ 3 = (M * z ^ 3) * u ^ 3 := by ring
      _ = (a * c) * u ^ 3 := by rw [hp']
      _ = (c * (u / (z * t)) ^ 3 * (a * t ^ 3)) * z ^ 3 := by
        rw [← hcancel, mul_pow]
        ring
  refine ⟨d, e, hd, he, (lambdaClassCubicSoluble_correct hω d e).trans ?_⟩
  rw [hratio, hb']
  exact (lambdaCubicHasPoint_cube_rescale a c t (u / (z * t))
    ht₀ (div_ne_zero hu₀ (mul_ne_zero hz₀ ht₀))).symm

end OEIS.A060748

#print axioms OEIS.A060748.lambdaUnitClassOf_correct
#print axioms OEIS.A060748.lambdaClassOf_correct
#print axioms OEIS.A060748.lambdaClassRepEval_mul_sub
#print axioms OEIS.A060748.lambdaClassCubicSoluble_integral_correct
