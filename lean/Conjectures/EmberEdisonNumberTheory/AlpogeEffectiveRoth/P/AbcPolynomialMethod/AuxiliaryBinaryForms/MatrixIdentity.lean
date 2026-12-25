import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.SumEqProd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.FilteredWittVectors.AddGeMul

open scoped ENNReal
open Finset

namespace Arithmetic.ChartVanishingPolynomial

theorem subEqENNReal {r : ℝ≥0∞} (hr : r < 1) :
    (1 - r)⁻¹ = ENNReal.ofReal (1 - r.toReal)⁻¹ := by
  simpa using WittVectorDegrees.MatrixMvPolynomialMatrixZeroLocus.powEqENNReal_2 hr one_pos

theorem eNNRealEqMul {r : ℝ≥0∞} (hr : r < 1) :
    ENNReal.ofReal (r.toReal / (1 - r.toReal)) = r * (1 - r)⁻¹ := by
  rw [subEqENNReal hr, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_lt hr)]

theorem sumEqMul_9 {r : ℝ≥0∞} (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * r ^ k = r * (1 - r)⁻¹ * (1 - r)⁻¹ := by
  have hrtImpl : r ≠ ⊤ := ne_top_of_lt hr
  have h0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h1 : r.toReal < 1 := WittVectorDegrees.MatrixMvPolynomialMatrixZeroLocus.toRealLtOne hr
  have hn : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hs : Summable (fun k : ℕ => (k : ℝ) * r.toReal ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have htermImpl : ∀ k : ℕ, (k : ℝ≥0∞) * r ^ k = ENNReal.ofReal ((k : ℝ) * r.toReal ^ k) := by
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
      ENNReal.ofReal_toReal hrtImpl]
  simp_rw [htermImpl]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_coe_mul_geometric_of_norm_lt_one hn, subEqENNReal hr,
    ← ENNReal.ofReal_toReal hrtImpl, ENNReal.toReal_ofReal h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

theorem prodIdentity_94 {n : ℕ} (r : Fin n → ℝ≥0∞) (hr : ∀ v, r v < 1) (j : Fin n) :
    ∑' a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v = r j * (1 - r j)⁻¹ * ∏ v, (1 - r v)⁻¹ := by
  have h : ∀ a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v =
      ∏ v, (if v = j then (a v : ℝ≥0∞) else 1) * r v ^ a v := by
    intro a
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  simp_rw [h]
  rw [prodEqSum_8 n (fun v k => (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k)]
  have h2 : ∀ v, ∑' k : ℕ, (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k =
      (if v = j then r j * (1 - r j)⁻¹ else 1) * (1 - r v)⁻¹ := by
    intro v
    by_cases hvImpl : v = j
    · subst hvImpl
      simp [sumEqMul_9 (hr v)]
    · simp [hvImpl, ENNReal.tsum_geometric]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp

theorem subLeExp_2 {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := Real.add_one_le_exp (-x)
  rw [div_sub_one hx.ne', div_le_div_iff₀ hx (by linarith)]
  linarith

theorem rangeLePow_7 {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range m, p ^ (j + 1) ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ p ^ m)]

private noncomputable def modularFormDiscriminant_8 (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ≥0∞ :=
  matrixIdentity_3 p m T ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1))

private noncomputable def toRealInProof (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ :=
  (p : ℝ) ^ ((j : ℕ) + 1) * ((modularFormDiscriminant_8 p m T j).toReal / (1 - (modularFormDiscriminant_8 p m T j).toReal))

private theorem oneStrictBound_89 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    modularFormDiscriminant_8 p m T j < 1 :=
  pow_lt_one₀ zero_le (matrixIdentityLtOne hp hT)
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)).ne'

private theorem disjointUnionEqProd (p m : ℕ) (T : ℝ) :
    disjointUnionImpl p m T = ∏ j, (1 - modularFormDiscriminant_8 p m T j)⁻¹ :=
  sumEqProd_5 _ fun j => ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)

private theorem matrixIdentityEqSum {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    ∑' α : Fin m → ℕ, (logHeightLeFinrank_3 p α : ℝ≥0∞) * matrixIdentity_3 p m T ^ valuationIdentity_5 p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) *
        (modularFormDiscriminant_8 p m T j * (1 - modularFormDiscriminant_8 p m T j)⁻¹) *
        ∏ v, (1 - modularFormDiscriminant_8 p m T v)⁻¹ := by
  have finrankInProof_23 : ∀ α : Fin m → ℕ, matrixIdentity_3 p m T ^ valuationIdentity_5 p α = ∏ j, modularFormDiscriminant_8 p m T j ^ α j := by
    intro α
    simp only [valuationIdentity_5, modularFormDiscriminant_8, ← pow_mul, prod_pow_eq_pow_sum]
  have hLogBound_50 : ∀ α : Fin m → ℕ, (logHeightLeFinrank_3 p α : ℝ≥0∞) * matrixIdentity_3 p m T ^ valuationIdentity_5 p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) * ((α j : ℝ≥0∞) * ∏ v, modularFormDiscriminant_8 p m T v ^ α v) := by
    intro α
    rw [finrankInProof_23, logHeightLeFinrank_3, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [hLogBound_50]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_mul_left, prodIdentity_94 _ (oneStrictBound_89 hp hT) j]
  ring

private theorem toRealNonneg {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    0 ≤ toRealInProof p m T j :=
  mul_nonneg (by positivity) (div_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.2 (WittVectorDegrees.MatrixMvPolynomialMatrixZeroLocus.toRealLtOne (oneStrictBound_89 hp hT j)).le))

private theorem toRealEqExp (p m : ℕ) (T : ℝ) (j : Fin m) :
    (modularFormDiscriminant_8 p m T j).toReal =
      Real.exp (-((((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m))) := by
  simp only [modularFormDiscriminant_8, matrixIdentity_3, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem powLeToReal {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1) ≤ toRealInProof p m T j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hx0 : 0 < (((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m) := by positivity
  have h := mul_le_mul_of_nonneg_left (subLeExp_2 hx0)
    (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ ((j : ℕ) + 1))
  rw [toRealInProof, toRealEqExp]
  refine le_of_eq_of_le ?_ h
  field_simp

private theorem harmonicLeToReal {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    p ^ m * (T * (harmonic m : ℝ) - 2) ≤ ∑ j, toRealInProof p m T j := by
  have hRangeEqBy_2 := sum_le_sum fun (j : Fin m) (_ : j ∈ univ) => powLeToReal hp hT j
  have hrange : ∑ j : Fin m, (T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1)) =
      ∑ i ∈ range m, (T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i => T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) m
  have hRangeEqHarmonic : ∑ i ∈ range m, T * (p : ℝ) ^ m / ((i : ℝ) + 1) = T * p ^ m * harmonic m := by
    simp [harmonic, mul_sum, div_eq_mul_inv]
  have hgeom := rangeLePow_7 (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
  rw [hrange, sum_sub_distrib, hRangeEqHarmonic] at hRangeEqBy_2
  linarith

theorem matrixIdentity_385 : DisjointUnionHarmonicCondition := by
  intro p m T hp hT
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨?_, ?_, ∑ j, toRealInProof p m T j, sum_nonneg fun j _ => toRealNonneg hp hT j,
    harmonicLeToReal hp hT, ?_⟩
  · rw [disjointUnionEqProd]
    exact prod_ne_zero_iff.2 fun j _ => by simp
  · rw [disjointUnionEqProd]
    exact ENNReal.prod_ne_top fun j _ =>
      ENNReal.inv_ne_top.2 (tsub_pos_of_lt (oneStrictBound_89 hp hT j)).ne'
  · rw [matrixIdentityEqSum hp hT, disjointUnionEqProd,
      ENNReal.ofReal_sum_of_nonneg fun j _ => toRealNonneg hp hT j, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [toRealInProof, ENNReal.ofReal_mul (by positivity),
      eNNRealEqMul (oneStrictBound_89 hp hT j), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]

end Arithmetic.ChartVanishingPolynomial
