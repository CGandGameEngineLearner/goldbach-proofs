import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ProdEqNorm

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

open NumberField

private theorem detLeCard_18 {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (Fintype.card n : ℝ) ^ Fintype.card n * c ^ Fintype.card n := by
  have h := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) hc
  simp only [NormedField.toAbsoluteValue_apply, nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hc0 _))
  exact_mod_cast Nat.factorial_le_pow _

theorem arithmeticLeLog_2 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (hd : Module.finrank ℚ F = d) (hmonImpl : f.Monic)
    (hdegImpl : f.natDegree = d) (oneLeExpExp : Polynomial.aeval θ f = 0)
    (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * Arithmetic.modularFormCard.logDiscr F) (hΔ : Δ ≠ 0)
    (hArithmeticLeAdd : Arithmetic.intLogHeight Δ ≤ 4 * (d + 1) ^ 3 * Arithmetic.modularFormCard.logDiscr F) (x : 𝓞 F) (v : Fin d → ℤ)
    (hvImpl : (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ)) (a : Fin d) :
    Arithmetic.intLogHeight (v a) ≤ Real.log (max 1 (house (x : F))) + explicitBounds_13 d *
        Arithmetic.modularFormCard.logDiscr F := by
  set H : ℝ := max 1 (house (θ : F))
  set X : ℝ := max 1 (house (x : F))
  set C : ℝ := max 1 |(Δ : ℝ)|
  have hH : 1 ≤ H := le_max_left _ _
  have hX : 1 ≤ X := le_max_left _ _
  have hC : 1 ≤ C := le_max_left _ _
  have hQ : LinearIndependent ℚ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) := by
    refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 ?_
    convert hind.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective (𝓞 F) F)) using 1
    ext j
    simp
  have : Nonempty (Fin d) := ⟨a⟩
  let b : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank hQ
    (by rw [Fintype.card_fin, hd])
  let e : Fin d ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, hd, Fintype.card_fin])
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => e i ((θ : F) ^ (j : ℕ))
  have hb : ⇑b = fun j : Fin d => (θ : F) ^ (j : ℕ) :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  have flipCondition_12 : Algebra.embeddingsMatrixReindex ℚ ℂ b e = M.transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, M, hb]
  rw [flipCondition_12, Matrix.det_transpose] at hdisc
  have hint : IsIntegral ℤ (Algebra.discr ℚ b) := Algebra.discr_isIntegral ℚ fun j => by
    rw [hb]
    exact (RingOfIntegers.isIntegral_coe θ).pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ b (by rw [← hn]; simp)
  have hdetImpl : 1 ≤ ‖M.det‖ := by
    have h2 : ‖M.det‖ ^ 2 = |(n : ℝ)| := by
      rw [← norm_pow, ← hdisc, ← hn]
      simp
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0Impl
    nlinarith [norm_nonneg M.det]
  have hAevalIdentity_6 : M.mulVec (fun j => (v j : ℂ)) = fun i => (Δ : ℂ) * e i (x : F) := by
    funext i
    have h := congrArg (fun y : 𝓞 F => e i (algebraMap (𝓞 F) F y)) hvImpl
    simp only [map_mul, map_intCast, map_sum, zsmul_eq_mul, map_pow] at h
    change (Δ : ℂ) * e i (algebraMap (𝓞 F) F x) = _ at h
    simp [Matrix.mulVec, dotProduct, M, h, mul_comm]
  have hca : M.det * (v a : ℂ) = ∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F)) := by
    have h := congrFun (congrArg M.adjugate.mulVec hAevalIdentity_6) a
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    simpa [Matrix.mulVec, dotProduct] using h
  have hNormLeX : ∀ i j, ‖M i j‖ ≤ H ^ d := fun i j => by
    simp only [M, Matrix.of_apply, map_pow, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_embedding_le_house _ _).trans
      (le_max_right _ _)) _).trans (pow_le_pow_right₀ hH j.isLt.le)
  have hadj : ∀ i, ‖M.adjugate a i‖ ≤ (d : ℝ) ^ d * (H ^ d) ^ d := fun i => by
    rw [Matrix.adjugate_apply]
    simpa using detLeCard_18 (M.updateRow i (Pi.single a 1))
      (pow_nonneg (zero_le_one.trans hH) d) fun k l => by
      rcases eq_or_ne k i with rfl | hk
      · rw [Matrix.updateRow_self]
        exact (by by_cases hl : l = a <;> simp [hl] : ‖(Pi.single a 1 : Fin d → ℂ) l‖ ≤ 1).trans
          (one_le_pow₀ hH)
      · rw [Matrix.updateRow_ne hk]
        exact hNormLeX k l
  have hrhs : ∀ i, ‖(Δ : ℂ) * e i (x : F)‖ ≤ C * X := fun i => by
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (le_max_right _ _) ((norm_embedding_le_house _ _).trans (le_max_right _ _))
      (norm_nonneg _) (by positivity)
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast a.pos
  have hbound : max 1 |(v a : ℝ)| ≤ d * ((d : ℝ) ^ d * (H ^ d) ^ d) * (C * X) := by
    refine max_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1Impl
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1Impl) (one_le_pow₀ (one_le_pow₀ hH))))
      (one_le_mul_of_one_le_of_one_le hC hX)) ?_
    calc |(v a : ℝ)| ≤ ‖M.det‖ * |(v a : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hdetImpl
      _ = ‖∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖ := by
        rw [← hca, norm_mul, Complex.norm_intCast]
      _ ≤ ∑ _i : Fin d, (d : ℝ) ^ d * (H ^ d) ^ d * (C * X) :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul (hadj i) (hrhs i) (norm_nonneg _) (by positivity)
      _ = d * ((d : ℝ) ^ d * (H ^ d) ^ d) * (C * X) := by simp [mul_assoc]
  have hL : 1 ≤ Arithmetic.modularFormCard.logDiscr F := by
    have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    simp only [Arithmetic.modularFormCard.logDiscr]
    linarith [Real.log_nonneg h]
  have hd0Impl : (0 : ℝ) < d := by linarith
  have hP : 0 < (d : ℝ) ^ d * (H ^ d) ^ d := by
    have : 0 < H := by linarith
    positivity
  have differentiableOnEqExp : Real.log (d * ((d : ℝ) ^ d * (H ^ d) ^ d) * (C * X)) =
      Real.log d + (d * Real.log d + d * (d * Real.log H)) + (Real.log C + Real.log X) := by
    rw [Real.log_mul (by positivity) (by nlinarith), Real.log_mul hd0Impl.ne' hP.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by linarith) (by linarith),
      Real.log_pow, Real.log_pow, Real.log_pow]
  have hLogEqLogNatCastNonneg := (Real.log_le_log (by positivity) hbound).trans_eq differentiableOnEqExp
  have hLogEqBy : Real.log d ≤ d := (Real.log_le_sub_one_of_pos hd0Impl).trans (by linarith)
  have t1 : (d : ℝ) * Real.log d ≤ d * d := mul_le_mul_of_nonneg_left hLogEqBy hd0Impl.le
  have t2 : (d : ℝ) * (d * Real.log H) ≤ d * (d * (2 * (d + 1) * Arithmetic.modularFormCard.logDiscr F)) := by gcongr
  have hLogIdentity_185 : Real.log C ≤ 4 * (d + 1) ^ 3 * Arithmetic.modularFormCard.logDiscr F := hArithmeticLeAdd
  change Real.log (max 1 |(v a : ℝ)|) ≤ _
  simp only [explicitBounds_13]
  push_cast
  nlinarith [mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3) (sub_nonneg.2 hL),
    mul_nonneg (mul_nonneg hd0Impl.le hd0Impl.le) (sub_nonneg.2 hL)]

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory
