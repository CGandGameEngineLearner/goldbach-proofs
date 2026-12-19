import GbActualLargeGramDetector

namespace GoldbachFarPoissonScale

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.ConcretePrimeRowBridge (rowNormDisk mem_rowNormDisk)
open GoldbachSexticDirectDetector GoldbachActualLargeGramDetector
open scoped Classical BigOperators

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => (Ideal.span ({z} : Set O))

/-- On one sixth-power frequency fiber, the direct detector sees the
multiplicative shift t of the residual frequency c. The sixth power u⁶
is a column mask of norm at most one. -/
theorem shifted_coprime_dual_rows_direct_of_detector {ε C : ℝ} (hC : 0 ≤ C)
    (hOp : HasDetectorLatticeBound (directDetectorEnvelope ε) C)
    (t u : O) (ht : t ≠ 0) (R L : ℝ) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (rows : Finset O) (hr : ∀ z ∈ rows, z ≠ 0 ∧ N[J[z]] ≤ R)
    (cols : Finset Id) (hcols : ∀ I ∈ cols, Supported I ∧ Squarefree I)
    (hcap : ∀ I ∈ cols, N[I] ≤ L) (a : Id → ℂ) :
    (∑ z ∈ rows, ‖∑ I ∈ cols, a I * star (idealRowHom ((t * z) * u ^ 6) I)‖ ^ 2) ≤
      C * directDetectorEnvelope ε (N[J[t]] * R) L * ∑ I ∈ cols, ‖a I‖ ^ 2 := by
  let R' := N[J[t]] * R
  let emb : O ↪ O := ⟨fun z => t * z, mul_right_injective₀ ht⟩
  let a' (I : Id) := idealRowHom (u ^ 6) I * star (a I)
  have ht0 : J[t] ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr ht
  have htN : 1 ≤ N[J[t]] := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => ht0 (Ideal.absNorm_eq_zero_iff.mp hz))
  have hR' : 1 ≤ R' := one_le_mul_of_one_le_of_one_le htN hR
  have hSub : rows.map emb ⊆ rowNormDisk ⌊R'⌋₊ := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hc0,hcN⟩ := hr c hc
    change t * c ∈ rowNormDisk ⌊R'⌋₊
    apply mem_rowNormDisk.mpr
    refine ⟨Nat.pos_of_ne_zero (fun hz => (mul_ne_zero ht hc0)
      (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hz))), ?_⟩
    apply (Nat.le_floor_iff (zero_le_one.trans hR')).mpr
    rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hcN (zero_le_one.trans htN)
  have hRow (z : O) : ‖∑ I ∈ cols, a I * star (idealRowHom ((t * z) * u ^ 6) I)‖ =
      ‖∑ I ∈ cols, idealRowHom (t * z) I * a' I‖ := by
    rw [← norm_star (∑ I ∈ cols, a I * star (idealRowHom ((t * z) * u ^ 6) I)), star_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    simp only [a', star_mul, star_star, idealRowHom_argument_mul (t*z) (u^6)]
    ring
  have hCoeff : (∑ I ∈ cols, ‖a' I‖ ^ 2) ≤ ∑ I ∈ cols, ‖a I‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro I _
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    dsimp only [a']
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (idealRowHom_norm _ _)
  have hEnv := directDetectorEnvelope_nonneg (ε := ε) (zero_le_one.trans hR') (zero_le_one.trans hL)
  calc
    _ = ∑ z ∈ rows.map emb, ‖∑ I ∈ cols, idealRowHom z I * a' I‖ ^ 2 := by
      rw [Finset.sum_map]
      simp_rw [hRow]
      rfl
    _ ≤ ∑ z ∈ rowNormDisk ⌊R'⌋₊, ‖∑ I ∈ cols, idealRowHom z I * a' I‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
    _ ≤ C * directDetectorEnvelope ε R' L * ∑ I ∈ cols, ‖a' I‖ ^ 2 :=
      hOp R' L hR' hL cols hcols hcap a'
    _ ≤ _ := mul_le_mul_of_nonneg_left hCoeff (mul_nonneg hC hEnv)

/-- Sum the direct detector over all the sixth-part fibers. The columns,
coefficients and residual rows may depend on u. -/
theorem shifted_dual_fibers_direct_of_detector {ε C : ℝ} (hC : 0 ≤ C)
    (hOp : HasDetectorLatticeBound (directDetectorEnvelope ε) C)
    (t : O) (ht : t ≠ 0) (R L U M : ℝ)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hU : 1 ≤ U) (hM : 0 ≤ M)
    (us : Finset O) (hu : ∀ u ∈ us, N[J[u]] ≤ U)
    (rows : O → Finset O) (hr : ∀ u ∈ us, ∀ z ∈ rows u, z ≠ 0 ∧ N[J[z]] ≤ R)
    (cols : O → Finset Id)
    (hcols : ∀ u ∈ us, ∀ I ∈ cols u, Supported I ∧ Squarefree I ∧ N[I] ≤ L)
    (a : O → Id → ℂ) (ha : ∀ u ∈ us, ∀ I ∈ cols u, ‖a u I‖ ≤ M) :
    (∑ u ∈ us, ∑ z ∈ rows u, ‖∑ I ∈ cols u, a u I * star (idealRowHom ((t * z) * u ^ 6) I)‖ ^ 2) ≤
      16384 * C * U * directDetectorEnvelope ε (N[J[t]] * R) L * L * M ^ 2 := by
  let E := directDetectorEnvelope ε (N[J[t]] * R) L
  have hE : 0 ≤ E := directDetectorEnvelope_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hR))
    (zero_le_one.trans hL)
  have hCountU := OAI.DescentFiberCost.finite_element_count_real us U hU (fun u hu' => by
    rw [eisEmbedding_norm_sq_eq_absNorm_span]
    exact hu u hu')
  have hMass (u : O) (hu' : u ∈ us) :
      (∑ I ∈ cols u, ‖a u I‖ ^ 2) ≤ 128 * L * M ^ 2 := by
    have hCount := OAI.DescentFiberCost.finite_ideal_count_real (cols u) L hL
      (fun I hI => (hcols u hu' I hI).1.1) (fun I hI => (hcols u hu' I hI).2.2)
    calc
      _ ≤ ∑ _I ∈ cols u, M ^ 2 := Finset.sum_le_sum
        (fun I hI => pow_le_pow_left₀ (norm_nonneg _) (ha u hu' I hI) 2)
      _ = ((cols u).card : ℝ) * M ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCount (sq_nonneg _)
  calc
    _ ≤ ∑ u ∈ us, C * E * (128 * L * M ^ 2) := by
      apply Finset.sum_le_sum
      intro u hu'
      exact (shifted_coprime_dual_rows_direct_of_detector hC hOp t u ht R L hR hL (rows u) (hr u hu')
        (cols u) (fun I hI => ⟨(hcols u hu' I hI).1, (hcols u hu' I hI).2.1⟩)
        (fun I hI => (hcols u hu' I hI).2.2) (a u)).trans
        (mul_le_mul_of_nonneg_left (hMass u hu') (mul_nonneg hC hE))
    _ = (us.card : ℝ) * (C * E * (128 * L * M ^ 2)) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (128 * U) * (C * E * (128 * L * M ^ 2)) := mul_le_mul_of_nonneg_right hCountU (by positivity)
    _ = _ := by ring

end

end GoldbachFarPoissonScale

#print axioms GoldbachFarPoissonScale.shifted_coprime_dual_rows_direct_of_detector
#print axioms GoldbachFarPoissonScale.shifted_dual_fibers_direct_of_detector
