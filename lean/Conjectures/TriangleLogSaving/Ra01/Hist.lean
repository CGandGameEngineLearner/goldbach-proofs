import Conjectures.TriangleLogSaving.Ra01.Decode
import Conjectures.TriangleLogSaving.Ra01.Sweep

namespace RAOne.Table
open Finset Ra05Graph Ra05Data
variable {n k m : ℕ}

lemma eligible_card (z : Fin n) (k : ℕ) :
    (eligible z k).card = (n-1).choose k := by
  rw [eligible, card_powersetCard, pool, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin, card_singleton]

abbrev SetFn (n : ℕ) := Finset (Fin n) → Fin n → Fin n → ℕ

lemma decode_all (z : Fin n) (R : Finset (Fin n) → Finset (Fin n))
    (x y c d : SetFn n) (m : ℕ)
    (hb : (n-1).choose k * (n*n) * (1+k+k^2) < base)
    (hh : ∀ C : Finset (Fin n), C.card = k → ∀ i j,
      x C i j ≤ m ∧ y C i j ≤ k ∧ c C i j ≤ k ∧ d C i j ≤ k^2)
    {N : ℕ} (he : N = ∑ C ∈ eligible z k, ∑ i ∈ R C, ∑ j ∈ univ \ C,
      (1+base*c C i j+base^2*d C i j) * word ((k+1)*x C i j + y C i j))
    (f : ℕ → ℕ → Coefs ℝ) :
    decode k m N f = ∑ C ∈ eligible z k, ∑ i ∈ R C, ∑ j ∈ univ \ C,
      (f (x C i j) (y C i j)).eval (c C i j) (d C i j) := by
  let s := (eligible z k).sigma (fun C => (R C) ×ˢ (univ \ C))
  let a := fun (F : SetFn n) (t : Σ _ : Finset (Fin n), Fin n × Fin n) => F t.1 t.2.1 t.2.2
  have h (t) (ht : t ∈ s) := hh t.1 (mem_eligible.mp (mem_sigma.mp ht).1).2 t.2.1 t.2.2
  have hc : (∑ t ∈ s, (1+a c t+a d t)) < base := by
    have hs : s.card ≤ (n-1).choose k * (n*n) := by
      rw [show s = _ from rfl, card_sigma, ← eligible_card z, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun C _ => ?_
      rw [card_product]
      exact Nat.mul_le_mul (by simpa using card_le_univ (R C)) (by simpa using card_le_univ (univ \ C))
    refine lt_of_le_of_lt (le_trans ?_ (Nat.mul_le_mul_right (1+k+k^2) hs)) hb
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun t ht => add_le_add (Nat.add_le_add_left (h t ht).2.2.1 1) (h t ht).2.2.2
  refine (decode_eq s (a x) (a y) (a c) (a d) k m
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2.1) hc ?_ f).trans ?_
  · simpa only [s, sum_sigma, sum_product, a] using he
  · simp only [s, sum_sigma, sum_product, a]

lemma hit_le (G : Fin n → Fin n → Bool) (C : Finset (Fin n)) (i : Fin n) :
    dW G C i ≤ C.card := card_filter_le _ _

theorem decode_outer (M : List ℕ) (z : Fin n) (k : ℕ)
    (hb : (n-1).choose k * (n*n) * (1+k+k^2) < base)
    {N : ℕ} (he : sweep M n k z.val true n = N) (f : ℕ → ℕ → Coefs ℝ) :
    decode k k N f = ∑ C ∈ eligible z k, ∑ i ∈ univ \ C, ∑ j ∈ univ \ C,
      (f (dW (gFn M n) C i) (dW (gFn M n) C j)).eval (common (gFn M n) C i j)
        ((common (gFn M n) C i j)^2) := by
  let G := gFn M n
  refine decode_all z (fun C => univ \ C) (fun C i _ => dW G C i) (fun C _ j => dW G C j)
    (common G) (fun C i j => (common G C i j)^2) k hb ?_ ?_ f
  · intro C hC i j
    have hu : common G C i j ≤ k := by
      rw [common, ← hC]
      exact card_le_card (inter_subset_left.trans inter_subset_left)
    exact ⟨(hit_le G C i).trans_eq hC,(hit_le G C j).trans_eq hC,hu,Nat.pow_le_pow_left hu _⟩
  · exact he.symm.trans (outer_eq M k z)

theorem decode_inner (M : List ℕ) (z : Fin n) (hk : 1 ≤ k) (hm : n-k = m)
    (hb : (n-1).choose k * (n*n) * (1+k+k^2) < base)
    (irr : ∀ i, gFn M n i i = false)
    (sym : ∀ i j, gFn M n i j = gFn M n j i)
    {N : ℕ} (he : sweep M n k z.val false n = N) (f : ℕ → ℕ → Coefs ℝ) :
    decode k m N f = ∑ C ∈ eligible z k, ∑ i ∈ C, ∑ j ∈ univ \ C,
      (f (dW (gFn M n) (univ \ C) i) (dW (gFn M n) C j)).eval (bit (gFn M n i j)) 0 := by
  let G := gFn M n
  refine decode_all z id (fun C i _ => dW G (univ \ C) i) (fun C _ j => dW G C j)
    (fun _ i j => bit (G i j)) (fun _ _ _ => 0) m hb ?_ ?_ f
  · intro C hC i j
    refine ⟨(hit_le G (univ \ C) i).trans_eq ?_,(hit_le G C j).trans_eq hC,?_,Nat.zero_le _⟩
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hC, hm]
    · unfold bit; split <;> omega
  · rw [← he, inner_eq M z hk irr sym]
    simp only [mixedWord,mul_zero,add_zero,id,G]

end RAOne.Table
