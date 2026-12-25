import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

private lemma two_pow_six_mul_mod9 (K : ℕ) : 2 ^ (6 * K) % 9 = 1 := by
  induction K with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

private lemma pow_mod9_shift (K r z : ℕ) :
    2 ^ (6 * K + r) * z % 9 = 2 ^ r * (z % 9) % 9 := by
  rw [pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ (6 * K)), two_pow_six_mul_mod9, one_mul,
    Nat.mod_mod, Nat.mul_mod (2 ^ r), Nat.mod_mod]

private lemma pow_mod3_shift (K r z : ℕ) :
    2 ^ (6 * K + r) * z % 3 = 2 ^ r * (z % 9) % 3 := by
  have h : 2 ^ (6 * K + r) * z % 9 = 2 ^ r * (z % 9) % 9 := pow_mod9_shift K r z
  omega

private lemma block_sum_bound (z K : ℕ) (hz : z % 3 ≠ 0) (f : ℕ → ℕ)
    (hanti : Antitone f) (hconv : ∀ i : ℕ, 2 * f (i + 1) ≤ f i + f (i + 2)) :
    let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)
    3 * (((Finset.Icc (6 * K + 1) (6 * K + 6)).filter (A 1 z)).sum (fun b => f (b + 1))) ≤
      f (6 * K) + f (6 * K + 1) + f (6 * K + 2) + f (6 * K + 3) + f (6 * K + 4) + f (6 * K + 5) := by
  classical
  dsimp only
  set m : ℕ := 6 * K
  have hIcc : Finset.Icc (m + 1) (m + 6) = {m + 1, m + 2, m + 3, m + 4, m + 5, m + 6} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIcc]
  have hm01 : f (m + 1) ≤ f m := hanti (by omega)
  have hm12 : f (m + 2) ≤ f (m + 1) := hanti (by omega)
  have hm23 : f (m + 3) ≤ f (m + 2) := hanti (by omega)
  have hm34 : f (m + 4) ≤ f (m + 3) := hanti (by omega)
  have hm45 : f (m + 5) ≤ f (m + 4) := hanti (by omega)
  have hm56 : f (m + 6) ≤ f (m + 5) := hanti (by omega)
  have hm67 : f (m + 7) ≤ f (m + 6) := hanti (by omega)
  have hc3 : 2 * f (m + 4) ≤ f (m + 3) + f (m + 5) := by
    have := hconv (m + 3)
    simpa [Nat.add_assoc] using this
  have hA : ∀ r : ℕ, (0 < m + r ∧ 2 ^ (m + r) * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ (m + r) * z % 9 ≠ 1)) ↔
      (0 < m + r ∧ 2 ^ r * (z % 9) % 3 = 1 ∧ 2 ^ r * (z % 9) % 9 ≠ 1) := by
    intro r
    rw [pow_mod3_shift K r z, pow_mod9_shift K r z]
    simp
  have hlt : z % 9 < 9 := Nat.mod_lt z (by decide)
  interval_cases hzr : z % 9
  · exfalso; omega
  · have hf : ({m + 1, m + 2, m + 3, m + 4, m + 5, m + 6} : Finset ℕ).filter
        (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {m + 2, m + 4} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
          (rw [hA] at hx; simp at hx; try simp)
      · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA]; simp)
    rw [hf, Finset.sum_pair (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · have hf : ({m + 1, m + 2, m + 3, m + 4, m + 5, m + 6} : Finset ℕ).filter
        (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {m + 1, m + 3} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
          (rw [hA] at hx; simp at hx; try simp)
      · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA]; simp)
    rw [hf, Finset.sum_pair (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · exfalso; omega
  · have hf : ({m + 1, m + 2, m + 3, m + 4, m + 5, m + 6} : Finset ℕ).filter
        (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {m + 2, m + 6} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
          (rw [hA] at hx; simp at hx; try simp)
      · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA]; simp)
    rw [hf, Finset.sum_pair (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · have hf : ({m + 1, m + 2, m + 3, m + 4, m + 5, m + 6} : Finset ℕ).filter
        (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {m + 3, m + 5} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
          (rw [hA] at hx; simp at hx; try simp)
      · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA]; simp)
    rw [hf, Finset.sum_pair (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · exfalso; omega
  · have hf : ({m + 1, m + 2, m + 3, m + 4, m + 5, m + 6} : Finset ℕ).filter
        (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {m + 4, m + 6} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
          (rw [hA] at hx; simp at hx; try simp)
      · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA]; simp)
    rw [hf, Finset.sum_pair (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega
  · have hf : ({m + 1, m + 2, m + 3, m + 4, m + 5, m + 6} : Finset ℕ).filter
        (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {m + 1, m + 5} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;>
          (rw [hA] at hx; simp at hx; try simp)
      · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA]; simp)
    rw [hf, Finset.sum_pair (by omega)]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega

private lemma blocks_sum_bound (z K : ℕ) (hz : z % 3 ≠ 0) (f : ℕ → ℕ)
    (hanti : Antitone f) (hconv : ∀ i : ℕ, 2 * f (i + 1) ≤ f i + f (i + 2)) :
    let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)
    3 * (((Finset.Icc 1 (6 * K)).filter (A 1 z)).sum (fun b => f (b + 1))) ≤
      (Finset.range (6 * K)).sum f := by
  classical
  dsimp only
  induction K with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (6 * (k + 1)) =
        Finset.Icc 1 (6 * k) ∪ Finset.Icc (6 * k + 1) (6 * k + 6) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
        ((Finset.Icc (6 * k + 1) (6 * k + 6)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
      omega
    have hlhs : ((Finset.Icc 1 (6 * (k + 1))).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1))).sum (fun b => f (b + 1)) =
        ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1))).sum (fun b => f (b + 1)) +
        ((Finset.Icc (6 * k + 1) (6 * k + 6)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1))).sum (fun b => f (b + 1)) := by
      rw [hsplit, Finset.filter_union, Finset.sum_union hdisj]
    have hrhs : (Finset.range (6 * (k + 1))).sum f =
        (Finset.range (6 * k)).sum f +
        (f (6 * k) + f (6 * k + 1) + f (6 * k + 2) + f (6 * k + 3) + f (6 * k + 4) + f (6 * k + 5)) := by
      have h6 : 6 * (k + 1) = (((((6 * k + 1) + 1) + 1) + 1) + 1) + 1 := by omega
      rw [h6]
      simp only [Finset.sum_range_succ, Nat.add_assoc, Nat.reduceAdd]
    have hblk := block_sum_bound z k hz f hanti hconv
    dsimp only at hblk
    rw [hlhs, hrhs]
    omega

theorem Conjectures.Collatz.GapConvex : (by
  classical
  exact (let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1); ∀ n z : ℕ, z % 3 ≠ 0 → ∀ f : ℕ → ℕ, Antitone f → (∀ i : ℕ, 2 * f (i + 1) ≤ f i + f (i + 2)) → (∀ i : ℕ, n + 1 < i → f i = 0) → 3 * (((Finset.Icc 1 n).filter (A 1 z)).sum (fun b => f (b + 1))) ≤ (Finset.range (n + 2)).sum f)) := by
  classical
  dsimp only
  intro n z hz f hanti hconv hzero
  set K : ℕ := (n + 1) / 6 + 1
  have hle1 : n ≤ 6 * K := by omega
  have hle2 : n + 2 ≤ 6 * K := by omega
  have hsub : ((Finset.Icc 1 n).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1))) ⊆
      ((Finset.Icc 1 (6 * K)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    exact ⟨⟨hb.1.1, le_trans hb.1.2 hle1⟩, hb.2⟩
  have hsum_le : ((Finset.Icc 1 n).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1))).sum (fun b => f (b + 1)) ≤
      ((Finset.Icc 1 (6 * K)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (1 = 0 ∨ 2 ^ b * z % 9 ≠ 1))).sum (fun b => f (b + 1)) :=
    Finset.sum_le_sum_of_subset hsub
  have hsum_eq : (Finset.range (6 * K)).sum f = (Finset.range (n + 2)).sum f := by
    symm
    apply Finset.sum_subset (Finset.range_mono hle2)
    intro i _ hi
    rw [Finset.mem_range] at hi
    exact hzero i (by omega)
  have hblk := blocks_sum_bound z K hz f hanti hconv
  dsimp only at hblk
  rw [hsum_eq] at hblk
  omega
