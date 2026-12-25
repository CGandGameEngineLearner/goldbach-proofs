import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.AbcStatementBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.AbcStatementBound2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open NumberField Module

section Complex

private theorem normIdentity_82 (z : ℂ) : ‖explicitBounds_57 z‖ = 4 * ‖z‖ / ‖1 + z‖ ^ 2 := by
  simp [explicitBounds_57]

private theorem normBoundInProof_128 {z : ℂ} (hz : 2 ≤ ‖z‖) : ‖explicitBounds_57 z‖ * ‖z‖ ≤ 16 := by
  have h : ‖z‖ ≤ ‖1 + z‖ + 1 := by simpa using norm_sub_le (1 + z) 1
  rw [normIdentity_82, div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem normBoundInProof_153 {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖explicitBounds_57 z‖ ≤ 16 * ‖z‖ := by
  have h : 1 ≤ ‖1 + z‖ + ‖z‖ := by simpa using norm_sub_le (1 + z) z
  rw [normIdentity_82, div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (norm_nonneg z) (mul_nonneg (by linarith : 0 ≤ 2 * ‖1 + z‖ - 1)
    (by linarith : 0 ≤ 2 * ‖1 + z‖ + 1))]

private theorem normLePow_60 {d : ℕ} {z : ℂ} (hz : 2 * 16 ^ d < ‖z‖) :
    ∀ m < d, ‖explicitBounds_57^[m + 1] z‖ * ‖z‖ ≤ 16 ^ (m + 1) := by
  have expInProof_148 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero => intro _; simpa using normBoundInProof_128 (by linarith)
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hpowImpl : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hm
    have finsuppSingle_53 : ‖explicitBounds_57^[m + 1] z‖ ≤ 1 / 2 := by
      by_contra! hc
      nlinarith
    rw [Function.iterate_succ_apply']
    calc ‖explicitBounds_57 (explicitBounds_57^[m + 1] z)‖ * ‖z‖ ≤ 16 * ‖explicitBounds_57^[m + 1] z‖ * ‖z‖ := by
          gcongr; exact normBoundInProof_153 finsuppSingle_53
      _ ≤ 16 * 16 ^ (m + 1) := by rw [mul_assoc]; gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

private theorem normLePow_33 {d i j : ℕ} {z : ℂ} (hij : i < j) (hjd : j ≤ i + d)
    (hi : 2 * 16 ^ d < ‖explicitBounds_57^[i] z‖) : ‖explicitBounds_57^[j] z‖ ≤ 2 * 16 ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
  rw [Function.iterate_add_apply]
  have hb := normLePow_60 hi m (by omega)
  have hpowImpl : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have expInProof_148 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  by_contra! hc
  nlinarith

end Complex

private theorem powLeExp_48 (d : ℕ) :
    (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (16 : ℝ) ≤ Real.exp 1 ^ 3 :=
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  calc (2 : ℝ) * 16 ^ d ≤ Real.exp 1 * (Real.exp 1 ^ 3) ^ d := by
        gcongr; linarith
    _ = Real.exp (3 * d + 1) := by
        rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf

private theorem semiconjInProof {K L : Type} [Field K] [Field L] (φ : K →+* L) :
    Function.Semiconj φ explicitBounds_57 explicitBounds_57 := fun X => by
  simp [explicitBounds_57, map_ofNat]

section Field

variable {F : Type} [Field F]

private theorem powEqEmbedding (w : InfinitePlace F) (k : ℕ) (x : F) :
    w (explicitBounds_57^[k] x) = ‖explicitBounds_57^[k] (w.embedding x)‖ := by
  rw [← InfinitePlace.norm_embedding_eq, (semiconjInProof w.embedding).iterate_right k x]

variable [NumberField F]

private theorem xDistinct_10 {X : F} (h : 5 ≤ AbcStatement.ht X) :
    X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> unfold AbcStatement.ht at h <;>
    norm_num [Height.logHeight₁_neg] at h

private theorem cardLeFinrank_20 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem infinitePlaceLeFinrank_10 (x : F) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    w (explicitBounds_57^[k] x) ≤ 2 * 16 ^ finrank ℚ F := by
  by_contra! h
  choose g hg using fun k : Fin (finrank ℚ F + 1) => h k (Nat.lt_succ_iff.mp k.isLt)
  obtain ⟨i, j, hNeInProof, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa using Nat.lt_succ_of_le (cardLeFinrank_20 (F := F)))
  wlog hij : i < j generalizing i j
  · exact this j i hNeInProof.symm heq.symm (lt_of_le_of_ne (not_lt.mp hij) hNeInProof.symm)
  have hi := hg i
  have hj := hg j
  rw [powEqEmbedding] at hi hj
  rw [← heq] at hj
  exact (normLePow_33 (Fin.lt_def.mp hij) (by omega) hi).not_gt hj

private theorem abcStatementBound_19 (x : F) (hx : 5 ≤ AbcStatement.ht x) (k : ℕ) :
    AbcStatement.ht x ≤ AbcStatement.ht (explicitBounds_57^[k] x) ∧
      AbcStatement.ht (explicitBounds_57^[k] x) + 5 ≤ 2 ^ k * (AbcStatement.ht x + 5) ∧
      AbcStatement.ht x - AbcStatement.logarithmicRadical x - 7 * k ≤
        AbcStatement.ht (explicitBounds_57^[k] x) - AbcStatement.logarithmicRadical (explicitBounds_57^[k] x) := by
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id]
    rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hle, hupImpl, hMatrixBound⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := xDistinct_10 (hx.trans hle)
    have hH := abcStatementBound_9 _ hm1
    have hN := abcStatementBound_12 _ h0 h1 hm1
    rw [Function.iterate_succ_apply', pow_succ, Nat.cast_succ]
    refine ⟨by linarith [hH.1], by linarith [hH.2], by linarith [hH.1]⟩

end Field

private theorem powLeSub_4 {d k : ℕ} (hk : k ≤ d) {δ h n H N : ℝ} (hValueNonneg : 0 ≤ δ)
    (hh : 5 ≤ h) (hn : n ≤ (1 - δ) * h) (hH : H + 5 ≤ 2 ^ k * (h + 5))
    (hMatrixBound : h - n - 7 * k ≤ H - N) : δ / 2 ^ (d + 2) * H - (7 * d + 5) ≤ H - N := by
  have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
  have hAddLePmin : (2 : ℝ) ^ k ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hk
  have differentiableOnBall_4 : H ≤ 2 ^ d * (h + 5) := by
    nlinarith [mul_le_mul_of_nonneg_right hAddLePmin (by linarith : (0 : ℝ) ≤ h + 5)]
  have hc : δ / 2 ^ (d + 2) * H ≤ δ * (h + 5) / 4 :=
    calc _ ≤ δ / 2 ^ (d + 2) * (2 ^ d * (h + 5)) := by gcongr
      _ = δ * (h + 5) / 4 := by rw [pow_add]; field_simp; ring
  nlinarith [mul_nonneg hValueNonneg (by linarith : 0 ≤ h)]

theorem xNeInfinitePlace_2 {F : Type} [Field F] [NumberField F] (x : F) (δ : ℝ)
    (hValueNonneg : 0 ≤ δ) (hOneBound_73 : δ ≤ 1) (hradImpl : AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x)
    (hx : 5 ≤ AbcStatement.ht x) :
    ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
      AbcStatement.ht x ≤ AbcStatement.ht X ∧
      δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤
        AbcStatement.ht X - AbcStatement.logarithmicRadical X := by
  obtain ⟨k, hk, hw⟩ := infinitePlaceLeFinrank_10 x
  obtain ⟨hle, hupImpl, hMatrixBound⟩ := abcStatementBound_19 x hx k
  obtain ⟨h0, h1, -⟩ := xDistinct_10 (hx.trans hle)
  exact ⟨explicitBounds_57^[k] x, h0, h1, fun w => (hw w).trans (powLeExp_48 _), hle,
    powLeSub_4 hk hValueNonneg hx hradImpl hupImpl hMatrixBound⟩

end ExplicitBounds.AbsNormFinrankPosTheory
