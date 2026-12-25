module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.ValueEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.MvPolynomialPolynomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.LinearOrderKeyCondition

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset

variable {k : ℕ}
lemma supportIdentity (x y : zMod k) : ∑ t, matrixInProof_191 ℝ k x t * matrixInProof_191 ℝ k y t = adjoinEqTop (x = y) * 2 ^ k := by
  rw [← matrixIdentity_383 two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [matrixIdentity_158 t]; field_simp
lemma matrixEqOne_29 (x : zMod k) : matrixInProof_191 ℝ k 0 x = 1 := by simp [matrixInProof_191]
lemma castAddEqV (f : zMod k → ℝ) : ∃ c : zMod k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * matrixInProof_191 ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v / 2 ^ k * matrixInProof_191 ℝ k ξ v, by simp [matrixEqOne_29, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, matrixIdentity_158 _ u]
  rw [← sumIdentity_4 u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [matrixIdentity_158 _ v, supportIdentity]; field_simp
lemma conv (c : zMod k → ℝ) (g : zMod k) :
    ∑ u, (∑ ξ, c ξ * matrixInProof_191 ℝ k ξ u) * (∑ ξ, c ξ * matrixInProof_191 ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * matrixInProof_191 ℝ k ξ g := by
  simp only [sum_mul_sum, matrixIdentity_206]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => adjoinEqTop (ξ = η) * (2 ^ k * (c ξ * c η * matrixInProof_191 ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← supportIdentity, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    sumEqCountP, sq]

lemma rangeEqTop (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → zMod k, ∀ ξ ≠ 0,
    2 * ∑ p, matrixInProof_191 ℝ k ξ (g p) ≤ 4 ^ a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q : Fin (4 ^ a) ≃ zMod a × zMod a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1 * (q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w : zMod a → zMod a := fun u j => ∑ s, if (e s).2 = j then ξ s * u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => matrixInProof_191 ℝ k ξ fun s => p.1 (e s).1 * p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => adjoinEqTop (w u = 0) * 2 ^ a) fun u _ => by
      rw [← supportIdentity]
      refine sum_congr rfl fun v _ => ?_
      simp only [matrixEqOne_29, mul_one]
      simp only [matrixInProof_191, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2 * 2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0 : w u = 0
  · rw [valueEqZero_9 (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have : w (u + Pi.single (e s).1 1) (e s).2 = w u (e s).2 + ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u + Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [valueEqZero_9 h0, indepInProof_5]; split_ifs <;> simp

end MulUnusedSectionVarsTheory
