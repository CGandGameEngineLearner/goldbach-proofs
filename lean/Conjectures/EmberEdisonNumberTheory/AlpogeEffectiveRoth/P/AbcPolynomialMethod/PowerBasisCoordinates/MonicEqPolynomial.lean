import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ProdEqNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.DimBound

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

open NumberField

private theorem discrBound (F : Type) [Field F] [NumberField F] :
    (1 : ℝ) ≤ |(discr F : ℝ)| := by
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ Arithmetic.modularFormCard.logDiscr F := by
  unfold Arithmetic.modularFormCard.logDiscr
  linarith [Real.log_nonneg (discrBound F)]

private theorem logBound_466 (d : ℕ) {A h : ℝ} (hA : 1 ≤ A)
    (hh : h ≤ Real.sqrt A * 2 ^ d + 2) : Real.log (max 1 h) ≤ 2 * (d + 1) * (1 + Real.log A) := by
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hNNRealEqBy : Real.sqrt A ≤ A := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hmax : max 1 h ≤ 2 ^ d * 4 * A := max_le (by nlinarith) (by nlinarith)
  have differentiableOnEqExp := Real.log_le_log (by positivity) hmax
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
    Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at differentiableOnEqExp
  have hl2Impl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  push_cast at differentiableOnEqExp
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

private theorem arithmeticLeLog (d : ℕ) {c : ℤ} {H X : ℝ} (hH : 1 ≤ H)
    (hc : |(c : ℝ)| ≤ H ^ d * 2 ^ d) (hX : Real.log H ≤ 2 * (d + 1) * X) (hX1 : 1 ≤ X) :
    Arithmetic.intLogHeight c ≤ explicitBounds_13 d * X := by
  have hmax : max 1 |(c : ℝ)| ≤ (2 * H) ^ d :=
    max_le (one_le_pow₀ (by linarith)) (by rwa [mul_pow, mul_comm])
  have differentiableOnEqExp := Real.log_le_log (by positivity) hmax
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at differentiableOnEqExp
  have hl2Impl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold Arithmetic.intLogHeight explicitBounds_13
  push_cast
  calc Real.log (max 1 |(c : ℝ)|) ≤ d * (X + 2 * (d + 1) * X) := differentiableOnEqExp.trans (by gcongr; linarith)
    _ = d * (2 * d + 3) * X := by ring
    _ ≤ 16 * (d + 1) ^ 3 * X := mul_le_mul_of_nonneg_right
      (by nlinarith [pow_nonneg hd 3, sq_nonneg (d : ℝ)]) (by linarith)

theorem finrankEqSum (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ θ : 𝓞 F, (minpoly ℚ (θ : F)).natDegree = d ∧
      Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * Arithmetic.modularFormCard.logDiscr F := by
  obtain ⟨θ, hgen, hθ⟩ := NormEmbeddingLeHousePowerBasisTheory.intermediateFieldEqHouse F
  refine ⟨θ, hd ▸ (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 hgen, ?_⟩
  rw [hd] at hθ
  exact logBound_466 d (discrBound F) hθ

theorem monicEqPolynomial_2 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (hd : Module.finrank ℚ F = d) (hdegImpl : (minpoly ℚ (θ : F)).natDegree = d)
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * Arithmetic.modularFormCard.logDiscr F) :
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree = d ∧ Polynomial.aeval θ f = 0 ∧
      LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) ∧
      ∀ i, Arithmetic.intLogHeight (f.coeff i) ≤ explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F := by
  have hint : IsIntegral ℤ (θ : F) := RingOfIntegers.isIntegral_coe θ
  have hmapImpl : minpoly ℚ (θ : F) = (minpoly ℤ (θ : F)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hMinpolyIdentity_11 : (minpoly ℤ θ).natDegree = d := by
    rw [← hdegImpl, hmapImpl, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      RingOfIntegers.minpoly_coe]
  have hli : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)) := by
    have h := linearIndependent_pow (K := ℚ) (θ : F)
    rw [hdegImpl] at h
    refine LinearIndependent.of_comp (algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap ?_
    convert (LinearIndependent.iff_fractionRing ℤ ℚ).2 h using 1
    ext a
    simp
  refine ⟨minpoly ℤ θ, minpoly.monic (RingOfIntegers.isIntegral θ), hMinpolyIdentity_11, minpoly.aeval ℤ θ,
    hli, fun i => ?_⟩
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := (θ : F))
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [hmapImpl, Polynomial.coeff_map, hd, RingOfIntegers.minpoly_coe, max_comm] at hc
  refine arithmeticLeLog d (le_max_left _ _) ?_ hθ (oneBound_5 F)
  have hc' : |((minpoly ℤ θ).coeff i : ℝ)| ≤ max 1 (house (θ : F)) ^ d * d.choose (d / 2) := by
    simpa [Int.norm_eq_abs, house] using hc
  refine hc'.trans ?_
  gcongr
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory
