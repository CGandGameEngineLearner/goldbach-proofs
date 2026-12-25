import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

section

namespace ExplicitBounds

open NumberField

theorem AbcStatementImpl.RelativeInequalityAt.mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcStatement.RelativeInequalityAt d ε A) :
    AbcStatement.RelativeInequalityAt d ε' A := by
  intro F _ _ hF x h0 h1
  have := mul_le_mul_of_nonneg_right hε (Arithmetic.abcStatementNonneg x)
  linarith [h F hF x h0 h1]

theorem powLeArithmetic {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ Arithmetic.modularFormCard.powEqMul d r s l m κ ∧ 50 * d ≤ Arithmetic.modularFormCard.powEqMul d r s l m κ ∧
      ∀ j < d + 1, Arithmetic.modularFormCard.germFilter d s l m κ j ≤ Arithmetic.modularFormCard.powEqMul d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1) + Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) := by
    unfold Arithmetic.modularFormCard.submoduleInProof_26; positivity
  have h2 : 100 * d * r ^ 4 ≤ Arithmetic.modularFormCard.powEqMul d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1) + Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) ≤
      Arithmetic.modularFormCard.powEqMul d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj.le))

theorem rangeLeArithmetic {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    7 * d * ∑ i ∈ Finset.range j, Arithmetic.modularFormCard.subgroupEquiv d κ (i + 1) ≤ Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1 + 1) = 8 * d * Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1) := by
      unfold Arithmetic.modularFormCard.subgroupEquiv; ring
    have := Nat.le_mul_of_pos_left (Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem arithmeticBound_17 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) :
    Arithmetic.modularFormCard.subgroupEquiv d κ i ≤ Arithmetic.modularFormCard.subgroupEquiv d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem addLeArithmetic {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    8 * d * (κ + 1) ≤ Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1) := by
  simpa [Arithmetic.modularFormCard.subgroupEquiv] using arithmeticBound_17 hd κ (show 1 ≤ j + 1 by omega)

theorem arithmeticNonneg_4 (x : ℤ) : 0 ≤ Arithmetic.intLogHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem arithmeticNonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ Arithmetic.modularFormCard.varLocalHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem oneLeArithmetic (F : Type) [Field F] [NumberField F] :
    1 ≤ Arithmetic.modularFormCard.logDiscr F := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg this
  unfold Arithmetic.modularFormCard.logDiscr
  linarith

theorem arithmeticBound_4 (x y : ℤ) : Arithmetic.intLogHeight (x * y) ≤ Arithmetic.intLogHeight x + Arithmetic.intLogHeight y := by
  unfold Arithmetic.intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem normHouse {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← Algebra.coe_norm_int x]
    simp
  rw [h, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ,
    ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem arithmeticLeFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    Arithmetic.intLogHeight (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * Arithmetic.modularFormCard.varLocalHeight x := by
  unfold Arithmetic.intLogHeight Arithmetic.modularFormCard.varLocalHeight
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
    (max_le (one_le_pow₀ (le_max_left _ _)) ((normHouse x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem arithmeticBound_9 {F : Type} [Field F] [NumberField F] {c : ℤ} (hc : |c| ≤ 3) :
    Arithmetic.modularFormCard.varLocalHeight (c : 𝓞 F) ≤ 2 := by
  have h1 : house ((c : 𝓞 F) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : canonicalEmbedding F ((c : 𝓞 F) : F) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house ((c : 𝓞 F) : F)) by positivity)
  have h3 : max 1 (house ((c : 𝓞 F) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold Arithmetic.modularFormCard.varLocalHeight
  linarith

end ExplicitBounds
