import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BoostCapGapConvex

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

lemma gap_convex_thm : (by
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
end BoostCapGapConvex

namespace BoostCapGapRank

private lemma two_pow_two_mul_mod3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

private lemma pow_mod3_shift2 (k r z : ℕ) :
    2 ^ (2 * k + r) * z % 3 = 2 ^ r * (z % 3) % 3 := by
  rw [pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ (2 * k)), two_pow_two_mul_mod3, one_mul,
    Nat.mod_mod, Nat.mul_mod (2 ^ r), Nat.mod_mod]

private lemma two_pow_six_mul_mod9 (k : ℕ) : 2 ^ (6 * k) % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

private lemma pow_mod9_shift6 (k r z : ℕ) :
    2 ^ (6 * k + r) * z % 9 = 2 ^ r * (z % 9) % 9 := by
  rw [pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ (6 * k)), two_pow_six_mul_mod9, one_mul,
    Nat.mod_mod, Nat.mul_mod (2 ^ r), Nat.mod_mod]

private lemma pow_mod3_shift6 (k r z : ℕ) :
    2 ^ (6 * k + r) * z % 3 = 2 ^ r * (z % 9) % 3 := by
  have h := pow_mod9_shift6 k r z
  omega

private lemma rank_strict_mono (P : ℕ → Prop) [DecidablePred P] {b1 b2 : ℕ}
    (hlt : b1 < b2) (hb2 : P b2) :
    ((Finset.Icc 1 b1).filter P).card < ((Finset.Icc 1 b2).filter P).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  · intro heq
    have hmem : b2 ∈ (Finset.Icc 1 b2).filter P := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, le_refl _⟩, hb2⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
    omega

private lemma rank_unique (P : ℕ → Prop) [DecidablePred P] {b1 b2 : ℕ}
    (hb1 : P b1) (hb2 : P b2)
    (heq : ((Finset.Icc 1 b1).filter P).card = ((Finset.Icc 1 b2).filter P).card) :
    b1 = b2 := by
  rcases lt_trichotomy b1 b2 with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (rank_strict_mono P hlt hb2))
  · rfl
  · exact absurd heq.symm (ne_of_lt (rank_strict_mono P hgt hb1))

private lemma card_blocks_mod3 (z k : ℕ) (hz : z % 3 ≠ 0) :
    ((Finset.Icc 1 (2 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1))).card = k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (2 * (k + 1)) =
        Finset.Icc 1 (2 * k) ∪ {2 * k + 1, 2 * k + 2} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (2 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
        (({2 * k + 1, 2 * k + 2} : Finset ℕ).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih]
    have hlt : z % 3 < 3 := Nat.mod_lt z (by decide)
    interval_cases hzr : z % 3
    · exfalso; omega
    · have hf : ({2 * k + 1, 2 * k + 2} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {2 * k + 2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rw [pow_mod3_shift2 k 1 z, hzr] at hx; simp at hx
          · rfl
        · rintro rfl; refine ⟨Or.inr rfl, by omega, ?_, Or.inl trivial⟩; rw [pow_mod3_shift2 k 2 z, hzr]; decide
      rw [hf, Finset.card_singleton]
    · have hf : ({2 * k + 1, 2 * k + 2} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {2 * k + 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · rw [pow_mod3_shift2 k 2 z, hzr] at hx; simp at hx
        · rintro rfl; refine ⟨Or.inl rfl, by omega, ?_, Or.inl trivial⟩; rw [pow_mod3_shift2 k 1 z, hzr]; decide
      rw [hf, Finset.card_singleton]

private lemma pair_offsets_mod9 (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ r1 r2 : ℕ, 1 ≤ r1 ∧ r1 < r2 ∧ r1 ≤ 4 ∧ 3 ≤ r2 ∧ r2 ≤ 6 ∧
      ∀ k h : ℕ, 0 < h →
        ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) =
        {6 * k + r1, 6 * k + r2} := by
  classical
  have hlt : z % 9 < 9 := Nat.mod_lt z (by decide)
  have hA : ∀ k h r : ℕ, 0 < h →
      ((0 < 6 * k + r ∧ 2 ^ (6 * k + r) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r) * z % 9 ≠ 1)) ↔
       (0 < 6 * k + r ∧ 2 ^ r * (z % 9) % 3 = 1 ∧ 2 ^ r * (z % 9) % 9 ≠ 1)) := by
    intro k h r hh
    rw [pow_mod3_shift6 k r z, pow_mod9_shift6 k r z]
    have hne : h ≠ 0 := by omega
    simp [hne]
  interval_cases hzr : z % 9
  · exfalso; omega
  · refine ⟨2, 4, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · refine ⟨1, 3, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · exfalso; omega
  · refine ⟨2, 6, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · refine ⟨3, 5, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · exfalso; omega
  · refine ⟨4, 6, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · refine ⟨1, 5, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)

private lemma card_blocks_mod9 (z h k : ℕ) (hz : z % 3 ≠ 0) (hh : 0 < h) :
    ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))).card = 2 * k := by
  classical
  obtain ⟨r1, r2, hr1, hr12, _, _, _, hblk⟩ := pair_offsets_mod9 z hz
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (6 * (k + 1)) =
        Finset.Icc 1 (6 * k) ∪ {6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
        (({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hblk k h hh,
      Finset.card_pair (by omega)]
    omega

lemma gap_rank_thm : (by
  classical
  exact (let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1); let R : ℕ → ℕ → ℕ → ℕ := fun h z b => ((Finset.Icc 1 b).filter (A h z)).card; ∀ h z j : ℕ, z % 3 ≠ 0 → 0 < j → (∃! b : ℕ, A h z b ∧ R h z b = j) ∧ (∀ b : ℕ, A h z b → R h z b = j → ((h = 0 → 2 * j ≤ b + 1 ∧ b ≤ 2 * j) ∧ (0 < h → 3 * j ≤ b + 3 ∧ b ≤ 3 * j + 1))))) := by
  classical
  dsimp only
  intro h z j hz hj
  suffices hex : ∃ b0 : ℕ,
      (0 < b0 ∧ 2 ^ b0 * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b0 * z % 9 ≠ 1)) ∧
      ((Finset.Icc 1 b0).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))).card = j ∧
      (h = 0 → 2 * j ≤ b0 + 1 ∧ b0 ≤ 2 * j) ∧
      (0 < h → 3 * j ≤ b0 + 3 ∧ b0 ≤ 3 * j + 1) by
    obtain ⟨b0, hA0, hR0, hbd0, hbd1⟩ := hex
    refine ⟨⟨b0, ⟨hA0, hR0⟩, fun b ⟨hAb, hRb⟩ => rank_unique _ hAb hA0 (hRb.trans hR0.symm)⟩, ?_⟩
    intro b hAb hRb
    have hb : b = b0 := rank_unique _ hAb hA0 (hRb.trans hR0.symm)
    subst hb
    exact ⟨hbd0, hbd1⟩
  by_cases hh0 : h = 0
  · subst hh0
    have hlt : z % 3 < 3 := Nat.mod_lt z (by decide)
    interval_cases hzr : z % 3
    · exfalso; omega
    · refine ⟨2 * j, ?_, card_blocks_mod3 z j (by omega), fun _ => by omega, fun h0 => by omega⟩
      refine ⟨by omega, ?_, Or.inl rfl⟩
      have := pow_mod3_shift2 j 0 z
      simpa [hzr] using this
    · set k : ℕ := j - 1
      have hj_eq : j = k + 1 := by omega
      refine ⟨2 * k + 1, ?_, ?_, fun _ => by omega, fun h0 => by omega⟩
      · refine ⟨by omega, ?_, Or.inl rfl⟩
        have := pow_mod3_shift2 k 1 z
        simpa [hzr] using this
      · have hsplit : Finset.Icc 1 (2 * k + 1) = Finset.Icc 1 (2 * k) ∪ {2 * k + 1} := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
          omega
        have hdisj : Disjoint ((Finset.Icc 1 (2 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
            (({2 * k + 1} : Finset ℕ).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hx1 hx2
          omega
        have hsing : ({2 * k + 1} : Finset ℕ).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {2 * k + 1} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · exact fun hx => hx.1
          · rintro rfl
            refine ⟨rfl, by omega, ?_, Or.inl trivial⟩
            have := pow_mod3_shift2 k 1 z
            simpa [hzr] using this
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
          card_blocks_mod3 z k (by omega), hsing, Finset.card_singleton, hj_eq]
  · have hh : 0 < h := by omega
    obtain ⟨r1, r2, hr1, hr12, hr1_le, hr2_ge, hr2_le, hblk⟩ := pair_offsets_mod9 z hz
    by_cases hodd : j % 2 = 1
    · set k : ℕ := (j - 1) / 2
      have hj_eq : j = 2 * k + 1 := by omega
      have hmem1 : 6 * k + r1 ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
        rw [hblk k h hh]; simp
      have hA1 : 0 < 6 * k + r1 ∧ 2 ^ (6 * k + r1) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r1) * z % 9 ≠ 1) :=
        (Finset.mem_filter.mp hmem1).2
      refine ⟨6 * k + r1, hA1, ?_, fun h0 => by omega, fun _ => by omega⟩
      have hsplit : Finset.Icc 1 (6 * k + r1) = Finset.Icc 1 (6 * k) ∪ Finset.Icc (6 * k + 1) (6 * k + r1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
          ((Finset.Icc (6 * k + 1) (6 * k + r1)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
        omega
      have htail : (Finset.Icc (6 * k + 1) (6 * k + r1)).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {6 * k + r1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hAx⟩
          have hx6 : x ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
              (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
            rw [Finset.mem_filter]
            refine ⟨?_, hAx⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hblk k h hh] at hx6
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx6
          omega
        · rintro rfl
          exact ⟨⟨by omega, le_refl _⟩, hA1⟩
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
        card_blocks_mod9 z h k hz hh, htail, Finset.card_singleton, hj_eq]
    · set k : ℕ := (j - 2) / 2
      have hj_eq : j = 2 * k + 2 := by omega
      have hmem1 : 6 * k + r1 ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
        rw [hblk k h hh]; simp
      have hmem2 : 6 * k + r2 ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
        rw [hblk k h hh]; simp
      have hA1 : 0 < 6 * k + r1 ∧ 2 ^ (6 * k + r1) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r1) * z % 9 ≠ 1) :=
        (Finset.mem_filter.mp hmem1).2
      have hA2 : 0 < 6 * k + r2 ∧ 2 ^ (6 * k + r2) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r2) * z % 9 ≠ 1) :=
        (Finset.mem_filter.mp hmem2).2
      refine ⟨6 * k + r2, hA2, ?_, fun h0 => by omega, fun _ => by omega⟩
      have hsplit : Finset.Icc 1 (6 * k + r2) = Finset.Icc 1 (6 * k) ∪ Finset.Icc (6 * k + 1) (6 * k + r2) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
          ((Finset.Icc (6 * k + 1) (6 * k + r2)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
        omega
      have htail : (Finset.Icc (6 * k + 1) (6 * k + r2)).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {6 * k + r1, 6 * k + r2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hAx⟩
          have hx6 : x ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
              (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
            rw [Finset.mem_filter]
            refine ⟨?_, hAx⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hblk k h hh] at hx6
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx6
          exact hx6
        · rintro (rfl | rfl)
          · exact ⟨⟨by omega, by omega⟩, hA1⟩
          · exact ⟨⟨by omega, le_refl _⟩, hA2⟩
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
        card_blocks_mod9 z h k hz hh, htail, Finset.card_pair (by omega), hj_eq]
end BoostCapGapRank

private def T_c (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def Tn_c (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T_c y) k

private def K_c (n x : ℕ) : ℕ := ((Finset.range n).filter (fun i => Tn_c i x % 2 = 1)).card

private lemma Tn_c_add (a b x : ℕ) : Tn_c (a + b) x = Tn_c b (Tn_c a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change T_c (Tn_c (a + b) x) = T_c (Tn_c b (Tn_c a x))
    rw [ih]

private lemma K_c_succ (n x : ℕ) :
    K_c (n + 1) x = K_c n x + if Tn_c n x % 2 = 1 then 1 else 0 := by
  dsimp only [K_c]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma Tn_c_pow2_mul (d z : ℕ) : Tn_c d (2 ^ d * z) = z := by
  induction d generalizing z with
  | zero => simp [Tn_c]
  | succ d ih =>
    have h1 : Tn_c (d + 1) (2 ^ (d + 1) * z) = Tn_c d (T_c (2 ^ (d + 1) * z)) := by
      rw [show d + 1 = 1 + d by omega, Tn_c_add]; rfl
    rw [h1]
    have hT : T_c (2 ^ (d + 1) * z) = 2 ^ d * z := by
      have h2 : 2 ^ (d + 1) * z = 2 * (2 ^ d * z) := by rw [pow_succ]; ring
      rw [h2]
      simp only [T_c, Nat.mul_mod_right, ↓reduceIte]
      omega
    rw [hT]
    exact ih z

private lemma Tn_c_even_of_lt (d z : ℕ) (i : ℕ) (hi : i < d) : Tn_c i (2 ^ d * z) % 2 = 0 := by
  have hd : d = i + (d - i) := by omega
  have hpow : 2 ^ d * z = 2 ^ i * (2 ^ (d - i) * z) := by
    rw [← Nat.mul_assoc, ← pow_add, ← hd]
  rw [hpow, Tn_c_pow2_mul]
  have hpos : 1 ≤ d - i := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d - i ≠ 0)
  have h2 : 2 ^ (d - i) * z = 2 * (2 ^ m * z) := by rw [hm, pow_succ]; ring
  rw [h2]; omega

private lemma Tn_c_of_all_even (n x : ℕ) (h0 : K_c n x = 0) : x = 2 ^ n * Tn_c n x := by
  induction n with
  | zero => simp [Tn_c]
  | succ n ih =>
    have hcs := K_c_succ n x
    rw [h0] at hcs
    have hprev : K_c n x = 0 := by omega
    have hev : Tn_c n x % 2 = 0 := by
      by_contra hne
      have : Tn_c n x % 2 = 1 := by omega
      rw [if_pos this] at hcs; omega
    have hT : 2 * Tn_c (n + 1) x = Tn_c n x := by
      change 2 * T_c (Tn_c n x) = Tn_c n x
      simp only [T_c, hev, ↓reduceIte]; omega
    calc x = 2 ^ n * Tn_c n x := ih hprev
      _ = 2 ^ n * (2 * Tn_c (n + 1) x) := by rw [hT]
      _ = 2 ^ (n + 1) * Tn_c (n + 1) x := by rw [pow_succ]; ring

private lemma band_bounds (S B x : ℕ) (hlo : 2 ^ (S + B) ≤ x) (hhi : x < 2 ^ (S + B + 1)) :
    2 ^ S * 3 ^ (K_c B x) ≤ Tn_c B x ∧ Tn_c B x < 2 * 2 ^ S * 3 ^ (K_c B x) := by
  suffices h : ∀ r ≤ B,
      2 ^ (S + (B - r)) * 3 ^ (K_c r x) ≤ Tn_c r x ∧
      Tn_c r x < 2 * 2 ^ (S + (B - r)) * 3 ^ (K_c r x) by
    simpa using h B le_rfl
  intro r hr
  induction r with
  | zero =>
    have hK0 : K_c 0 x = 0 := by simp [K_c]
    have hT0 : Tn_c 0 x = x := rfl
    rw [hK0, hT0, Nat.sub_zero, pow_zero, mul_one, mul_one]
    exact ⟨hlo, by rw [pow_succ] at hhi; linarith only [hhi]⟩
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hsub : S + (B - r) = (S + (B - (r + 1))) + 1 := by omega
    have hpow2 : 2 ^ (S + (B - r)) = 2 * 2 ^ (S + (B - (r + 1))) := by
      rw [hsub, pow_succ]; ring
    rw [K_c_succ]
    change _ ≤ T_c (Tn_c r x) ∧ T_c (Tn_c r x) < _
    by_cases hev : Tn_c r x % 2 = 0
    · rw [if_neg (by omega), add_zero]
      have hT : 2 * T_c (Tn_c r x) = Tn_c r x := by simp only [T_c, hev, ↓reduceIte]; omega
      rw [hpow2] at h1 h2
      constructor <;> linarith only [h1, h2, hT]
    · have ho : Tn_c r x % 2 = 1 := by omega
      rw [if_pos ho]
      have hT : 2 * T_c (Tn_c r x) = 3 * Tn_c r x + 1 := by simp only [T_c, hev, ↓reduceIte]; omega
      rw [hpow2] at h1 h2
      have h3 : 3 ^ (K_c r x + 1) = 3 * 3 ^ (K_c r x) := by rw [pow_succ]; ring
      rw [h3]
      constructor
      · have hm : 3 * (2 * 2 ^ (S + (B - (r + 1))) * 3 ^ K_c r x) ≤ 3 * Tn_c r x := Nat.mul_le_mul_left 3 h1
        linarith only [hm, hT]
      · have hle : Tn_c r x + 1 ≤ 2 * (2 * 2 ^ (S + (B - (r + 1)))) * 3 ^ K_c r x := by omega
        have hm := Nat.mul_le_mul_left 3 hle
        linarith only [hm, hT]

private def A_leg (h z b : ℕ) : Prop :=
  0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)

private instance (h z b : ℕ) : Decidable (A_leg h z b) := by
  unfold A_leg; infer_instance

private def Ctree : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | h + 1, B, z =>
    ∑ g ∈ (Finset.Icc 1 B).filter (fun b => A_leg h z b),
      Ctree h (B - g) ((2 ^ g * z - 1) / 3)

private lemma Ctree_zero_of_lt : ∀ h B z : ℕ, B < h → Ctree h B z = 0 := by
  intro h
  induction h with
  | zero => intro B z hlt; omega
  | succ h ih =>
    intro B z hlt
    simp only [Ctree]
    apply Finset.sum_eq_zero
    intro g hg
    have hgI := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
    exact ih (B - g) _ (by omega)

private lemma N_scaled_eq_Ctree :
    ∀ k S B z : ℕ, (k = 0 ∨ z % 3 ≠ 0) → 2 ^ S * 3 ^ k < z → z < 2 * 2 ^ S * 3 ^ k →
      ((Finset.Ico (2 ^ (S + B)) (2 ^ (S + B + 1))).filter (fun x => Tn_c B x = z)).card = Ctree k B z := by
  intro k
  induction k with
  | zero =>
    intro S B z _ hlo hhi
    simp only [pow_zero, mul_one, Ctree] at hlo hhi ⊢
    have huniq : (Finset.Ico (2 ^ (S + B)) (2 ^ (S + B + 1))).filter (fun x => Tn_c B x = z) = {2 ^ B * z} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hTn⟩
        have hbd := band_bounds S B x hx1 hx2
        rw [hTn] at hbd
        have hK0 : K_c B x = 0 := by
          by_contra hne
          have h1 : 1 ≤ K_c B x := by omega
          have h3 : 3 ≤ 3 ^ K_c B x := by
            calc 3 = 3 ^ 1 := by simp
              _ ≤ 3 ^ K_c B x := Nat.pow_le_pow_right (by decide) h1
          have hmul : 2 ^ S * 3 ≤ 2 ^ S * 3 ^ K_c B x := Nat.mul_le_mul_left _ h3
          omega
        have hx := Tn_c_of_all_even B x hK0
        rw [hTn] at hx
        exact hx
      · rintro rfl
        refine ⟨⟨?_, ?_⟩, Tn_c_pow2_mul B z⟩
        · have h1 : 2 ^ B * 2 ^ S ≤ 2 ^ B * z := Nat.mul_le_mul_left _ (le_of_lt hlo)
          rw [← pow_add, Nat.add_comm] at h1; exact h1
        · have h2 : 2 ^ B * z < 2 ^ B * (2 * 2 ^ S) := Nat.mul_lt_mul_of_pos_left hhi (Nat.two_pow_pos B)
          have heq : 2 ^ B * (2 * 2 ^ S) = 2 ^ (S + B + 1) := by
            rw [pow_succ, pow_add]; ring
          omega
    rw [huniq, Finset.card_singleton]
  | succ k ih =>
    intro S B z hz3 hlo hhi
    have hz3' : z % 3 ≠ 0 := by rcases hz3 with h | h; omega; exact h
    set X := (Finset.Ico (2 ^ (S + B)) (2 ^ (S + B + 1))).filter (fun x => Tn_c B x = z)
    -- Every x in X has K_c B x = k + 1 ≥ 1
    have hK_eq : ∀ x ∈ X, K_c B x = k + 1 := by
      intro x hx
      have hxI := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
      have hTn := (Finset.mem_filter.mp hx).2
      have hbd := band_bounds S B x hxI.1 hxI.2
      rw [hTn] at hbd
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : K_c B x ≤ k := by omega
        have h3 : 3 ^ K_c B x ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hle
        have hm1 : 2 * 2 ^ S * 3 ^ K_c B x ≤ 2 * 2 ^ S * 3 ^ k := Nat.mul_le_mul_left _ h3
        have h3s : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
        rw [h3s] at hlo
        have : 2 * 2 ^ S * 3 ^ k ≤ 2 ^ S * (3 * 3 ^ k) := by nlinarith
        omega
      · have hge : k + 2 ≤ K_c B x := by omega
        have h3 : 3 ^ (k + 2) ≤ 3 ^ K_c B x := Nat.pow_le_pow_right (by decide) hge
        have hm1 : 2 ^ S * 3 ^ (k + 2) ≤ 2 ^ S * 3 ^ K_c B x := Nat.mul_le_mul_left _ h3
        have h3s : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
        rw [h3s] at hm1
        have : 2 * 2 ^ S * 3 ^ (k + 1) ≤ 2 ^ S * (3 * 3 ^ (k + 1)) := by nlinarith
        omega
    -- Last odd index for x in X
    let oddSetX : ℕ → Finset ℕ := fun x => (Finset.range B).filter (fun i => Tn_c i x % 2 = 1)
    let gap : ℕ → ℕ := fun x =>
      if h : (oddSetX x).Nonempty then B - (oddSetX x).max' h else 0
    have hgap_spec : ∀ x ∈ X,
        let g := gap x
        g ∈ (Finset.Icc 1 B).filter (fun b => A_leg k z b) ∧
        Tn_c (B - g) x = (2 ^ g * z - 1) / 3 := by
      intro x hx
      have hK := hK_eq x hx
      have hne : (oddSetX x).Nonempty := Finset.card_pos.mp (by change 0 < K_c B x; omega)
      set t := (oddSetX x).max' hne
      have ht_mem : t ∈ oddSetX x := Finset.max'_mem _ hne
      have ht_lt : t < B := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
      have ht_odd : Tn_c t x % 2 = 1 := (Finset.mem_filter.mp ht_mem).2
      have hgap_eq : gap x = B - t := dif_pos hne
      set g := B - t
      have hg_pos : 1 ≤ g := by omega
      have hg_le : g ≤ B := by omega
      have hBg : B - g = t := by omega
      -- After t + 1, all steps up to B are even
      have hafter_even : K_c (g - 1) (Tn_c (t + 1) x) = 0 := by
        rw [K_c, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j hj
        have hj_lt : j < g - 1 := Finset.mem_range.mp hj
        rw [← Tn_c_add]
        intro ho
        have hmem : t + 1 + j ∈ oddSetX x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ho⟩
        have hle := Finset.le_max' (oddSetX x) (t + 1 + j) hmem
        omega
      have hTn_after : Tn_c (t + 1) x = 2 ^ (g - 1) * z := by
        have h1 := Tn_c_of_all_even (g - 1) (Tn_c (t + 1) x) hafter_even
        rw [← Tn_c_add, show t + 1 + (g - 1) = B by omega, (Finset.mem_filter.mp hx).2] at h1
        exact h1
      have h2g : 2 ^ g * z = 3 * Tn_c t x + 1 := by
        have hT : 2 * Tn_c (t + 1) x = 3 * Tn_c t x + 1 := by
          change 2 * T_c (Tn_c t x) = 3 * Tn_c t x + 1
          simp only [T_c, show Tn_c t x % 2 ≠ 0 by omega, ↓reduceIte]; omega
        have hpow : 2 ^ g = 2 * 2 ^ (g - 1) := by
          have : g = (g - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [hpow, Nat.mul_assoc, ← hTn_after, hT]
      have hz'_eq : Tn_c t x = (2 ^ g * z - 1) / 3 := by omega
      have hmod3 : 2 ^ g * z % 3 = 1 := by omega
      have hmod9 : k = 0 ∨ 2 ^ g * z % 9 ≠ 1 := by
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · right
          -- Since K_c B x = k + 1 ≥ 2, there is an odd step < t
          have hKt : K_c t x = k := by
            have hK_split : K_c B x = K_c t x + 1 := by
              have hsub : oddSetX x = ((Finset.range t).filter (fun i => Tn_c i x % 2 = 1)) ∪ {t} := by
                ext i
                simp only [oddSetX, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
                constructor
                · rintro ⟨hiB, hio⟩
                  have hle := Finset.le_max' (oddSetX x) i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiB, hio⟩)
                  by_cases hit : i = t
                  · right; exact hit
                  · left; exact ⟨by omega, hio⟩
                · rintro (⟨hit, hio⟩ | rfl)
                  · exact ⟨by omega, hio⟩
                  · exact ⟨ht_lt, ht_odd⟩
              have hnot : t ∉ (Finset.range t).filter (fun i => Tn_c i x % 2 = 1) := by simp
              have hc : (oddSetX x).card = ((Finset.range t).filter (fun i => Tn_c i x % 2 = 1)).card + 1 := by
                rw [hsub, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot), Finset.card_singleton]
              exact hc
            omega
          have hne_t : ((Finset.range t).filter (fun i => Tn_c i x % 2 = 1)).Nonempty :=
            Finset.card_pos.mp (by change 0 < K_c t x; omega)
          set t2 := ((Finset.range t).filter (fun i => Tn_c i x % 2 = 1)).max' hne_t
          have ht2_mem := Finset.max'_mem _ hne_t
          have ht2_lt : t2 < t := Finset.mem_range.mp (Finset.mem_filter.mp ht2_mem).1
          have ht2_odd : Tn_c t2 x % 2 = 1 := (Finset.mem_filter.mp ht2_mem).2
          have hev2 : K_c (t - (t2 + 1)) (Tn_c (t2 + 1) x) = 0 := by
            rw [K_c, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j hj
            have hj_lt : j < t - (t2 + 1) := Finset.mem_range.mp hj
            rw [← Tn_c_add]
            intro ho
            have hle := Finset.le_max' ((Finset.range t).filter (fun i => Tn_c i x % 2 = 1)) (t2 + 1 + j)
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ho⟩)
            omega
          have hTn2 := Tn_c_of_all_even (t - (t2 + 1)) (Tn_c (t2 + 1) x) hev2
          rw [← Tn_c_add, show t2 + 1 + (t - (t2 + 1)) = t by omega] at hTn2
          have hT2 : 2 * Tn_c (t2 + 1) x = 3 * Tn_c t2 x + 1 := by
            change 2 * T_c (Tn_c t2 x) = 3 * Tn_c t2 x + 1
            simp only [T_c, show Tn_c t2 x % 2 ≠ 0 by omega, ↓reduceIte]; omega
          have hmul3 : 2 * 2 ^ (t - (t2 + 1)) * Tn_c t x = 3 * Tn_c t2 x + 1 := by
            rw [Nat.mul_assoc, ← hTn2, hT2]
          have hnt3 : Tn_c t x % 3 ≠ 0 := by
            intro h0
            have : (2 * 2 ^ (t - (t2 + 1)) * Tn_c t x) % 3 = 0 := by
              rw [Nat.mul_mod, h0]; simp
            omega
          omega
      dsimp only
      rw [hgap_eq]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩, ⟨by omega, hmod3, hmod9⟩⟩, ?_⟩
      rwa [hBg]
    -- Partition X by gap x
    have hpart : X.card = ∑ g ∈ (Finset.Icc 1 B).filter (fun b => A_leg k z b), (X.filter (fun x => gap x = g)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => (hgap_spec x hx).1)
    rw [hpart, Ctree]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    have hg_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
    have hg_A : A_leg k z g := (Finset.mem_filter.mp hg).2
    set z' : ℕ := (2 ^ g * z - 1) / 3
    have h2gz : 2 ^ g * z = 3 * z' + 1 := by
      have hpos : 1 ≤ 2 ^ g * z := by
        have h1 : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by decide)
        have h2 : 1 ≤ z := by omega
        exact Nat.mul_le_mul h1 h2
      have := hg_A.2.1
      omega
    have hz'_odd : z' % 2 = 1 := by
      have hev : 2 ^ g * z % 2 = 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
        have h2 : 2 ^ g * z = 2 * (2 ^ m * z) := by rw [hm, pow_succ]; ring
        rw [h2]; omega
      omega
    have hz'_mod3 : k = 0 ∨ z' % 3 ≠ 0 := by
      rcases hg_A.2.2 with hk0 | h9
      · exact Or.inl hk0
      · right; omega
    have hz'_lo : 2 ^ (S + g) * 3 ^ k < z' := by
      have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
      have hpow : 2 ^ (S + g) = 2 ^ g * 2 ^ S := by rw [pow_add]; ring
      have h1 : 2 ^ g * (2 ^ S * 3 ^ (k + 1) + 1) ≤ 2 ^ g * z := Nat.mul_le_mul_left _ (by omega)
      have h2g_ge2 : 2 ≤ 2 ^ g := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg_Icc.1
      rw [h3] at h1
      rw [hpow]
      nlinarith only [h1, h2gz, h2g_ge2]
    have hz'_hi : z' < 2 * 2 ^ (S + g) * 3 ^ k := by
      have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
      have hpow : 2 ^ (S + g) = 2 ^ g * 2 ^ S := by rw [pow_add]; ring
      have h1 : 2 ^ g * z < 2 ^ g * (2 * 2 ^ S * 3 ^ (k + 1)) :=
        Nat.mul_lt_mul_of_pos_left hhi (Nat.two_pow_pos g)
      rw [h3] at h1
      rw [hpow]
      nlinarith only [h1, h2gz]
    have hset_eq : X.filter (fun x => gap x = g) =
        (Finset.Ico (2 ^ ((S + g) + (B - g))) (2 ^ ((S + g) + (B - g) + 1))).filter (fun x => Tn_c (B - g) x = z') := by
      have hSB : (S + g) + (B - g) = S + B := by omega
      rw [hSB]
      ext x
      simp only [X, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hxI, hTn⟩, hgap⟩
        have hs := hgap_spec x (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hxI, hTn⟩)
        dsimp only at hs
        rw [hgap] at hs
        exact ⟨hxI, hs.2⟩
      · rintro ⟨hxI, hTn'⟩
        have hTng : Tn_c g z' = z := by
          have hg_sp : g = 1 + (g - 1) := by omega
          conv_lhs => rw [hg_sp, Tn_c_add]
          have hT1 : Tn_c 1 z' = 2 ^ (g - 1) * z := by
            change T_c z' = 2 ^ (g - 1) * z
            have hpow : 2 ^ g = 2 * 2 ^ (g - 1) := by
              have : g = (g - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ]
              ring
            simp only [T_c, show z' % 2 ≠ 0 by omega, ↓reduceIte]
            rw [← h2gz, hpow, Nat.mul_assoc]; omega
          rw [hT1, Tn_c_pow2_mul]
        have hTnB : Tn_c B x = z := by
          rw [show B = (B - g) + g by omega, Tn_c_add, hTn', hTng]
        refine ⟨⟨hxI, hTnB⟩, ?_⟩
        -- Show gap x = g, i.e., max of oddSetX x is B - g
        have hmem_Bg : B - g ∈ oddSetX x := by
          simp only [oddSetX, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [hTn']; exact hz'_odd⟩
        have hne_x : (oddSetX x).Nonempty := ⟨B - g, hmem_Bg⟩
        have hmax : (oddSetX x).max' hne_x = B - g := by
          apply le_antisymm
          · apply Finset.max'_le
            intro i hi
            have hiB : i < B := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            have hio : Tn_c i x % 2 = 1 := (Finset.mem_filter.mp hi).2
            by_contra hgt
            have hi_gt : B - g < i := by omega
            have hj : i = (B - g) + 1 + (i - (B - g + 1)) := by omega
            have hTni : Tn_c i x = Tn_c (i - (B - g + 1)) (2 ^ (g - 1) * z) := by
              conv_lhs => rw [hj, Tn_c_add, Tn_c_add, hTn']
              have hT1 : Tn_c 1 z' = 2 ^ (g - 1) * z := by
                change T_c z' = 2 ^ (g - 1) * z
                have hpow : 2 ^ g = 2 * 2 ^ (g - 1) := by
                  have : g = (g - 1) + 1 := by omega
                  conv_lhs => rw [this, pow_succ]
                  ring
                simp only [T_c, show z' % 2 ≠ 0 by omega, ↓reduceIte]
                rw [← h2gz, hpow, Nat.mul_assoc]; omega
              rw [hT1]
            have hev := Tn_c_even_of_lt (g - 1) z (i - (B - g + 1)) (by omega)
            rw [← hTni] at hev
            omega
          · exact Finset.le_max' (oddSetX x) (B - g) hmem_Bg
        dsimp only [gap]
        rw [dif_pos hne_x, hmax]
        omega
    rw [hset_eq]
    exact ih (S + g) (B - g) z' hz'_mod3 hz'_lo hz'_hi

-- Hockey-stick sum of choose
private lemma sum_range_choose_le (n D : ℕ) :
    ∑ j ∈ Finset.range (n + 1), j.choose D = (n + 1).choose (D + 1) := by
  induction n with
  | zero =>
    cases D with
    | zero => simp
    | succ d => simp [Nat.choose_eq_zero_of_lt (show 1 < d + 2 by omega)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n + 1) D, Nat.add_comm]

-- Upper bound: 2 * 3^(D - 1) * Ctree D s z ≤ (s + 2 * D - 1).choose D for D ≥ 1, z % 3 ≠ 0
private lemma Ctree_upper :
    ∀ D : ℕ, 1 ≤ D → ∀ s z : ℕ, z % 3 ≠ 0 →
      2 * 3 ^ (D - 1) * Ctree D s z ≤ (s + 2 * D - 1).choose D := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base =>
    intro s z hz
    simp only [Nat.sub_self, pow_zero, mul_one, Ctree, Nat.choose_one_right]
    rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
    set cnt := ((Finset.Icc 1 s).filter (fun b => A_leg 0 z b)).card
    by_cases h0 : cnt = 0
    · rw [h0]; omega
    · have hpos : 0 < cnt := by omega
      have hrank := BoostCapGapRank.gap_rank_thm 0 z cnt hz hpos
      dsimp only at hrank
      obtain ⟨b0, ⟨hAb0, hRb0⟩, _⟩ := hrank.1
      have hbd := (hrank.2 b0 hAb0 hRb0).1 rfl
      have hb0_le : b0 ≤ s := by
        by_contra hgt
        have hlt : s < b0 := by omega
        have hsub : (Finset.Icc 1 s).filter (fun b => A_leg 0 z b) ⊂
            (Finset.Icc 1 b0).filter (fun b => A_leg 0 z b) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hAb0.1, le_rfl⟩, hAb0⟩,
              fun hm => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2; omega⟩
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
            exact ⟨⟨hb.1.1, by omega⟩, hb.2⟩
        have hlt_c := Finset.card_lt_card hsub
        change cnt < _ at hlt_c
        change ((Finset.Icc 1 b0).filter (fun b => A_leg 0 z b)).card = cnt at hRb0
        rw [hRb0] at hlt_c
        omega
      omega
  | succ D hD ih =>
    intro s z hz
    have hD_pos : 0 < D := by omega
    have hCtree : Ctree (D + 1) s z =
        ∑ g ∈ (Finset.Icc 1 s).filter (fun b => A_leg D z b), Ctree D (s - g) ((2 ^ g * z - 1) / 3) := rfl
    rw [hCtree]
    have hA_eq : (Finset.Icc 1 s).filter (fun b => A_leg D z b) =
        (Finset.Icc 1 s).filter (fun b => A_leg 1 z b) := by
      ext b; simp [A_leg, show D ≠ 0 by omega]
    rw [hA_eq]
    let f : ℕ → ℕ := fun i => if i ≤ s + 1 then (s + 2 * D - i).choose D else 0
    have hstep_le : 2 * 3 ^ (D - 1) *
        ∑ g ∈ (Finset.Icc 1 s).filter (fun b => A_leg 1 z b), Ctree D (s - g) ((2 ^ g * z - 1) / 3) ≤
        ∑ g ∈ (Finset.Icc 1 s).filter (fun b => A_leg 1 z b), f (g + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun g hg => ?_)
      have hg_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
      have hg_A := (Finset.mem_filter.mp hg).2
      have hz'_mod3 : ((2 ^ g * z - 1) / 3) % 3 ≠ 0 := by
        have h9 : 2 ^ g * z % 9 ≠ 1 := by rcases hg_A.2.2 with h | h; omega; exact h
        have h3 := hg_A.2.1
        omega
      have hih := ih (s - g) ((2 ^ g * z - 1) / 3) hz'_mod3
      have hfeq : f (g + 1) = (s - g + 2 * D - 1).choose D := by
        dsimp only [f]
        rw [if_pos (by omega)]
        congr 1; omega
      rw [hfeq]
      exact hih
    have hf_anti : Antitone f := by
      intro i j hij
      dsimp only [f]
      by_cases hj : j ≤ s + 1 <;> by_cases hi : i ≤ s + 1
      · rw [if_pos hj, if_pos hi]; exact Nat.choose_le_choose D (by omega)
      · omega
      · rw [if_neg hj, if_pos hi]; exact Nat.zero_le _
      · rw [if_neg hj, if_neg hi]
    have hf_conv : ∀ i : ℕ, 2 * f (i + 1) ≤ f i + f (i + 2) := by
      intro i
      dsimp only [f]
      by_cases hi : i + 1 ≤ s
      · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        set a := s + 2 * D - (i + 2)
        have h1 : s + 2 * D - (i + 1) = a + 1 := by omega
        have h2 : s + 2 * D - i = a + 2 := by omega
        rw [h1, h2]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
        rw [Nat.choose_succ_succ (a + 1) d, Nat.choose_succ_succ a d]
        have hm : a.choose d ≤ (a + 1).choose d := Nat.choose_le_choose d (Nat.le_succ a)
        omega
      · by_cases hi2 : i = s
        · rw [hi2, if_pos (by omega), if_pos (by omega), if_neg (by omega)]
          have h1 : s + 2 * D - (s + 1) = 2 * D - 1 := by omega
          have h2 : s + 2 * D - s = 2 * D := by omega
          rw [h1, h2, add_zero]
          have h2D : 2 * D = (2 * D - 1) + 1 := by omega
          conv_rhs => rw [h2D]
          obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
          rw [Nat.choose_succ_succ]
          have hsym : (2 * (d + 1) - 1).choose d = (2 * (d + 1) - 1).choose (d + 1) := by
            have h := Nat.choose_symm (show d + 1 ≤ 2 * (d + 1) - 1 by omega)
            rw [show 2 * (d + 1) - 1 - (d + 1) = d by omega] at h
            exact h
          rw [hsym]; linarith
        · rw [if_neg (by omega)]
          omega
    have hf_zero : ∀ i : ℕ, s + 1 < i → f i = 0 := fun i hi => by dsimp only [f]; rw [if_neg (by omega)]
    have hgc := BoostCapGapConvex.gap_convex_thm s z hz f hf_anti hf_conv hf_zero
    dsimp only at hgc
    have hsum_f : (Finset.range (s + 2)).sum f ≤ (s + 2 * (D + 1) - 1).choose (D + 1) := by
      have hrew : (Finset.range (s + 2)).sum f = ∑ i ∈ Finset.range (s + 2), (s + 2 * D - i).choose D :=
        Finset.sum_congr rfl (fun i hi => by dsimp only [f]; rw [if_pos (by have := Finset.mem_range.mp hi; omega)])
      rw [hrew]
      have hinj : Set.InjOn (fun i : ℕ => s + 2 * D - i) (Finset.range (s + 2)) := by
        intro a ha b hb hab
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        dsimp only at hab; omega
      have himg : ∑ i ∈ Finset.range (s + 2), (s + 2 * D - i).choose D =
          ∑ j ∈ (Finset.range (s + 2)).image (fun i => s + 2 * D - i), j.choose D :=
        (Finset.sum_image (f := fun j => j.choose D) (g := fun i => s + 2 * D - i) (fun x hx y hy h => hinj hx hy h)).symm
      rw [himg]
      have hsub : (Finset.range (s + 2)).image (fun i => s + 2 * D - i) ⊆ Finset.range (s + 2 * D + 1) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (by omega)
      calc ∑ j ∈ (Finset.range (s + 2)).image (fun i => s + 2 * D - i), j.choose D
          ≤ ∑ j ∈ Finset.range (s + 2 * D + 1), j.choose D := Finset.sum_le_sum_of_subset hsub
        _ = (s + 2 * D + 1).choose (D + 1) := sum_range_choose_le (s + 2 * D) D
        _ = (s + 2 * (D + 1) - 1).choose (D + 1) := by
            have heq : s + 2 * D + 1 = s + 2 * (D + 1) - 1 := by omega
            rw [heq]
    have hpow3 : 2 * 3 ^ (D + 1 - 1) = 3 * (2 * 3 ^ (D - 1)) := by
      have : D + 1 - 1 = (D - 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow3, Nat.mul_assoc]
    have h3s := Nat.mul_le_mul_left 3 hstep_le
    exact le_trans h3s (le_trans hgc hsum_f)

-- Lower bound: (s + 2 - 3 * D).choose D ≤ 2 * 3^(D - 1) * Ctree D s z for D ≥ 1, z % 3 ≠ 0
private lemma Ctree_lower :
    ∀ D : ℕ, 1 ≤ D → ∀ s z : ℕ, z % 3 ≠ 0 →
      (s + 2 - 3 * D).choose D ≤ 2 * 3 ^ (D - 1) * Ctree D s z := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base =>
    intro s z hz
    simp only [Nat.sub_self, pow_zero, mul_one, Ctree, Nat.choose_one_right]
    rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
    by_cases hs : s < 2
    · omega
    · set j : ℕ := s / 2
      have hj : 0 < j := by omega
      have hrank := BoostCapGapRank.gap_rank_thm 0 z j hz hj
      dsimp only at hrank
      obtain ⟨b0, ⟨hAb0, hRb0⟩, _⟩ := hrank.1
      have hb0_le : b0 ≤ 2 * j := ((hrank.2 b0 hAb0 hRb0).1 rfl).2
      have hsub : (Finset.Icc 1 b0).filter (fun b => A_leg 0 z b) ⊆
          (Finset.Icc 1 s).filter (fun b => A_leg 0 z b) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
        exact ⟨⟨hb.1.1, by omega⟩, hb.2⟩
      have hcard := Finset.card_le_card hsub
      change ((Finset.Icc 1 b0).filter (fun b => A_leg 0 z b)).card = j at hRb0
      rw [hRb0] at hcard
      omega
  | succ D hD ih =>
    intro s z hz
    by_cases hs : s + 2 < 3 * (D + 1) + (D + 1)
    · have h0 : (s + 2 - 3 * (D + 1)).choose (D + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0]; exact Nat.zero_le _
    · have hCtree : Ctree (D + 1) s z =
          ∑ g ∈ (Finset.Icc 1 s).filter (fun b => A_leg 1 z b), Ctree D (s - g) ((2 ^ g * z - 1) / 3) := by
        change ∑ g ∈ (Finset.Icc 1 s).filter (fun b => A_leg D z b), _ = _
        congr 1; ext b; simp [A_leg, show D ≠ 0 by omega]
      rw [hCtree]
      -- Let J be the largest j ≥ 1 with 3 * j + 1 ≤ s
      set J : ℕ := (s - 1) / 3
      have hJ_pos : 1 ≤ J := by omega
      -- For each j ∈ Icc 1 J, get the unique b_j of rank j for A_leg 1 z
      have hex_b : ∀ j ∈ Finset.Icc 1 J, ∃ b : ℕ, A_leg 1 z b ∧
          ((Finset.Icc 1 b).filter (fun g => A_leg 1 z g)).card = j ∧ b ≤ 3 * j + 1 := by
        intro j hj
        have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
        have hrank := BoostCapGapRank.gap_rank_thm 1 z j hz hj_pos
        dsimp only at hrank
        obtain ⟨b, ⟨hAb, hRb⟩, _⟩ := hrank.1
        exact ⟨b, hAb, hRb, ((hrank.2 b hAb hRb).2 (by decide)).2⟩
      choose bfn hbfn using hex_b
      have hbfn_mem : ∀ j (hj : j ∈ Finset.Icc 1 J),
          bfn j hj ∈ (Finset.Icc 1 s).filter (fun g => A_leg 1 z g) := by
        intro j hj
        have hspec := hbfn j hj
        have hj_le : j ≤ J := (Finset.mem_Icc.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hspec.1.1, by omega⟩, hspec.1⟩
      -- Map j ∈ Icc 1 J injectively into (Icc 1 s).filter (A_leg 1 z)
      let S_img : Finset ℕ := (Finset.Icc 1 J).attach.image (fun j => bfn j.1 j.2)
      have hS_sub : S_img ⊆ (Finset.Icc 1 s).filter (fun g => A_leg 1 z g) := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨j, _, rfl⟩
        exact hbfn_mem j.1 j.2
      have hinj : Function.Injective (fun j : {j // j ∈ Finset.Icc 1 J} => bfn j.1 j.2) := by
        intro j₁ j₂ heq
        have h1 := (hbfn j₁.1 j₁.2).2.1
        have h2 := (hbfn j₂.1 j₂.2).2.1
        dsimp only at heq
        rw [heq] at h1
        exact Subtype.ext (h1.symm.trans h2)
      have hpow3 : 2 * 3 ^ (D + 1 - 1) = 3 * (2 * 3 ^ (D - 1)) := by
        have : D + 1 - 1 = (D - 1) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hpow3, Nat.mul_assoc]
      have hsum_ge : ∑ j ∈ Finset.Icc 1 J, 3 * (s + 1 - 3 * D - 3 * j).choose D ≤
          3 * (2 * 3 ^ (D - 1) * ∑ g ∈ (Finset.Icc 1 s).filter (fun g => A_leg 1 z g),
            Ctree D (s - g) ((2 ^ g * z - 1) / 3)) := by
        have h1 : ∑ g ∈ S_img, Ctree D (s - g) ((2 ^ g * z - 1) / 3) ≤
            ∑ g ∈ (Finset.Icc 1 s).filter (fun g => A_leg 1 z g), Ctree D (s - g) ((2 ^ g * z - 1) / 3) :=
          Finset.sum_le_sum_of_subset hS_sub
        have h2 : ∑ g ∈ S_img, Ctree D (s - g) ((2 ^ g * z - 1) / 3) =
            ∑ j ∈ (Finset.Icc 1 J).attach, Ctree D (s - bfn j.1 j.2) ((2 ^ (bfn j.1 j.2) * z - 1) / 3) :=
          Finset.sum_image (fun x _ y _ h => hinj h)
        have h3 : ∑ j ∈ Finset.Icc 1 J, 3 * (s + 1 - 3 * D - 3 * j).choose D =
            ∑ j ∈ (Finset.Icc 1 J).attach, 3 * (s + 1 - 3 * D - 3 * j.1).choose D := by
          rw [← Finset.sum_attach (s := Finset.Icc 1 J)]
        rw [h3]
        calc ∑ j ∈ (Finset.Icc 1 J).attach, 3 * (s + 1 - 3 * D - 3 * j.1).choose D
            ≤ ∑ j ∈ (Finset.Icc 1 J).attach,
                3 * (2 * 3 ^ (D - 1) * Ctree D (s - bfn j.1 j.2) ((2 ^ (bfn j.1 j.2) * z - 1) / 3)) := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              have hspec := hbfn j.1 j.2
              have hz'_mod3 : ((2 ^ (bfn j.1 j.2) * z - 1) / 3) % 3 ≠ 0 := by
                have h9 : 2 ^ (bfn j.1 j.2) * z % 9 ≠ 1 := by rcases hspec.1.2.2 with h | h; omega; exact h
                have h3' := hspec.1.2.1
                omega
              have hih := ih (s - bfn j.1 j.2) ((2 ^ (bfn j.1 j.2) * z - 1) / 3) hz'_mod3
              have hch : (s + 1 - 3 * D - 3 * j.1).choose D ≤ (s - bfn j.1 j.2 + 2 - 3 * D).choose D :=
                Nat.choose_le_choose D (by have := hspec.2.2; omega)
              exact Nat.mul_le_mul_left 3 (le_trans hch hih)
          _ = 3 * (2 * 3 ^ (D - 1) * ∑ j ∈ (Finset.Icc 1 J).attach,
                Ctree D (s - bfn j.1 j.2) ((2 ^ (bfn j.1 j.2) * z - 1) / 3)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
          _ = 3 * (2 * 3 ^ (D - 1) * ∑ g ∈ S_img, Ctree D (s - g) ((2 ^ g * z - 1) / 3)) := by rw [h2]
          _ ≤ 3 * (2 * 3 ^ (D - 1) * ∑ g ∈ (Finset.Icc 1 s).filter (fun g => A_leg 1 z g),
                Ctree D (s - g) ((2 ^ g * z - 1) / 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      -- Now show (s + 2 - 3 * (D + 1)).choose (D + 1) ≤ ∑ j ∈ Icc 1 J, 3 * (s + 1 - 3 * D - 3 * j).choose D
      set N_top : ℕ := s + 2 - 3 * (D + 1)
      have hN_ge : 1 ≤ N_top := by omega
      have hhs : N_top.choose (D + 1) = ∑ t ∈ Finset.range N_top, t.choose D := by
        have := sum_range_choose_le (N_top - 1) D
        rw [Nat.sub_add_cancel hN_ge] at this
        exact this.symm
      have hcomb_ge : ∑ t ∈ Finset.range N_top, t.choose D ≤
          ∑ j ∈ Finset.Icc 1 J, 3 * (s + 1 - 3 * D - 3 * j).choose D := by
        -- Group t ∈ range N_top into triples by q = (N_top - 1 - t) / 3, so j = q + 1 ∈ Icc 1 J
        have hstep3 : ∀ j ∈ Finset.Icc 1 J,
            (Finset.filter (fun t => (N_top - 1 - t) / 3 + 1 = j) (Finset.range N_top)).sum (fun t => t.choose D) ≤
              3 * (s + 1 - 3 * D - 3 * j).choose D := by
          intro j hj
          set Sj := (Finset.range N_top).filter (fun t => (N_top - 1 - t) / 3 + 1 = j)
          have hcard3 : Sj.card ≤ 3 := by
            have hsub : Sj ⊆ Finset.Icc (N_top - 3 * j) (N_top - 3 * j + 2) := by
              intro t ht
              have htN : t < N_top := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
              have hq : (N_top - 1 - t) / 3 + 1 = j := (Finset.mem_filter.mp ht).2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            calc Sj.card ≤ (Finset.Icc (N_top - 3 * j) (N_top - 3 * j + 2)).card := Finset.card_le_card hsub
              _ = 3 := by rw [Nat.card_Icc]; omega
          have hpt : ∀ t ∈ Sj, t.choose D ≤ (s + 1 - 3 * D - 3 * j).choose D := by
            intro t ht
            have htN : t < N_top := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
            have hq : (N_top - 1 - t) / 3 + 1 = j := (Finset.mem_filter.mp ht).2
            exact Nat.choose_le_choose D (by omega)
          calc ∑ t ∈ Sj, t.choose D
              ≤ ∑ _t ∈ Sj, (s + 1 - 3 * D - 3 * j).choose D := Finset.sum_le_sum hpt
            _ = Sj.card * (s + 1 - 3 * D - 3 * j).choose D := by simp
            _ ≤ 3 * (s + 1 - 3 * D - 3 * j).choose D := Nat.mul_le_mul_right _ hcard3
        have hmaps : ∀ t ∈ Finset.range N_top, (N_top - 1 - t) / 3 + 1 ∈ Finset.Icc 1 J := by
          intro t ht
          have htN : t < N_top := Finset.mem_range.mp ht
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        exact Finset.sum_le_sum hstep3
      exact le_trans (by rw [hhs]; exact hcomb_ge) hsum_ge

-- Elementary binomial monotonicity: for u ≤ v, choose (v + d) D * choose u D ≤ choose (u + d) D * choose v D
private lemma choose_ratio_mono (D u v d : ℕ) (huv : u ≤ v) :
    (v + d).choose D * u.choose D ≤ (u + d).choose D * v.choose D := by
  have hstep1 : ∀ a b : ℕ, a ≤ b → (b + 1).choose D * a.choose D ≤ (a + 1).choose D * b.choose D := by
    intro a b hab
    by_cases haD : a < D
    · rw [Nat.choose_eq_zero_of_lt haD, Nat.mul_zero]; exact Nat.zero_le _
    · have hDa : D ≤ a := by omega
      have hDb : D ≤ b := by omega
      have hrec_all : ∀ n k : ℕ, (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
        intro n
        induction n with
        | zero =>
          intro k
          cases k with
          | zero => simp
          | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]
        | succ n ih =>
          intro k
          cases k with
          | zero => simp
          | succ k =>
            rw [Nat.choose_succ_succ n k, Nat.choose_succ_succ (n + 1) (k + 1)]
            have h1 := ih k
            have h2 := ih (k + 1)
            have h3 : (n + 1 + 1) * (n.choose k + n.choose (k + 1)) =
                (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n.choose k + n.choose (k + 1)) := by ring
            have h4 : n.choose k + n.choose (k + 1) = (n + 1).choose (k + 1) := (Nat.choose_succ_succ n k).symm
            linarith only [h1, h2, h3, h4]
      have hrec : ∀ x : ℕ, D ≤ x → (x + 1 - D) * (x + 1).choose D = (x + 1) * x.choose D := by
        intro x hx
        have h3 := Nat.choose_succ_right_eq (x + 1) D
        have h4 := hrec_all x D
        linarith only [h3, h4]
      have ha1 := hrec a hDa
      have hb1 := hrec b hDb
      have hpos : 0 < (b + 1 - D) * (a + 1 - D) := Nat.mul_pos (by omega) (by omega)
      have hcmp : (b + 1) * (a + 1 - D) ≤ (a + 1) * (b + 1 - D) := by
        have h1 : (b + 1) * (a + 1 - D) + (b + 1) * D = (b + 1) * (a + 1) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h2 : (a + 1) * (b + 1 - D) + (a + 1) * D = (a + 1) * (b + 1) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h3 : (a + 1) * D ≤ (b + 1) * D := Nat.mul_le_mul_right D (by omega)
        nlinarith only [h1, h2, h3]
      have hmul : ((b + 1 - D) * (a + 1 - D)) * ((b + 1).choose D * a.choose D) ≤
          ((b + 1 - D) * (a + 1 - D)) * ((a + 1).choose D * b.choose D) := by
        calc ((b + 1 - D) * (a + 1 - D)) * ((b + 1).choose D * a.choose D)
            = ((b + 1 - D) * (b + 1).choose D) * ((a + 1 - D) * a.choose D) := by ring
          _ = ((b + 1) * b.choose D) * ((a + 1 - D) * a.choose D) := by rw [hb1]
          _ = ((b + 1) * (a + 1 - D)) * (a.choose D * b.choose D) := by ring
          _ ≤ ((a + 1) * (b + 1 - D)) * (a.choose D * b.choose D) := Nat.mul_le_mul_right _ hcmp
          _ = ((a + 1) * a.choose D) * ((b + 1 - D) * b.choose D) := by ring
          _ = ((a + 1 - D) * (a + 1).choose D) * ((b + 1 - D) * b.choose D) := by rw [← ha1]
          _ = ((b + 1 - D) * (a + 1 - D)) * ((a + 1).choose D * b.choose D) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos
  induction d with
  | zero => simp only [Nat.add_zero]; exact le_of_eq (Nat.mul_comm _ _)
  | succ d ih =>
    by_cases h0 : (v + d).choose D = 0
    · have : u + d ≤ v + d := by omega
      have hu0 : u.choose D = 0 := by
        have hlt : v + d < D := by
          by_contra hge
          have := Nat.choose_pos (show D ≤ v + d by omega)
          omega
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hu0, Nat.mul_zero]; exact Nat.zero_le _
    · have hpos : 0 < (v + d).choose D := by omega
      have hs := hstep1 (u + d) (v + d) (by omega)
      have hmul : (v + d).choose D * ((v + (d + 1)).choose D * u.choose D) ≤
          (v + d).choose D * ((u + (d + 1)).choose D * v.choose D) := by
        calc (v + d).choose D * ((v + (d + 1)).choose D * u.choose D)
            = (v + d + 1).choose D * ((v + d).choose D * u.choose D) := by ring
          _ ≤ (v + d + 1).choose D * ((u + d).choose D * v.choose D) := Nat.mul_le_mul_left _ ih
          _ = ((v + d + 1).choose D * (u + d).choose D) * v.choose D := by ring
          _ ≤ ((u + d + 1).choose D * (v + d).choose D) * v.choose D := Nat.mul_le_mul_right _ hs
          _ = (v + d).choose D * ((u + (d + 1)).choose D * v.choose D) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos

-- Main Ctree capacity theorem by induction on r = k - D
private lemma Ctree_capacity :
    ∀ r D n m z : ℕ, 0 < D → r + D ≤ n → n + 5 * D ≤ m + 3 → z % 3 ≠ 0 →
      (m + 2 - (r + 3 * D)).choose D * Ctree (r + D) n z ≤
        (n + 2 * D - (r + 1)).choose D * Ctree (r + D) m z := by
  intro r
  induction r with
  | zero =>
    intro D n m z hD _ hnm hz
    simp only [Nat.zero_add]
    have hup := Ctree_upper D hD n z hz
    have hlo := Ctree_lower D hD m z hz
    have hpos : 0 < 2 * 3 ^ (D - 1) := by positivity
    have hmul : (2 * 3 ^ (D - 1)) * ((m + 2 - 3 * D).choose D * Ctree D n z) ≤
        (2 * 3 ^ (D - 1)) * ((n + 2 * D - 1).choose D * Ctree D m z) := by
      calc (2 * 3 ^ (D - 1)) * ((m + 2 - 3 * D).choose D * Ctree D n z)
          = (m + 2 - 3 * D).choose D * (2 * 3 ^ (D - 1) * Ctree D n z) := by ring
        _ ≤ (2 * 3 ^ (D - 1) * Ctree D m z) * (n + 2 * D - 1).choose D := Nat.mul_le_mul hlo hup
        _ = (2 * 3 ^ (D - 1)) * ((n + 2 * D - 1).choose D * Ctree D m z) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos
  | succ r ih =>
    intro D n m z hD hrn hnm hz
    have hnm_le : n ≤ m := by omega
    have hC_eq : ∀ B : ℕ, Ctree (r + 1 + D) B z =
        ∑ g ∈ (Finset.Icc 1 B).filter (fun b => A_leg 1 z b), Ctree (r + D) (B - g) ((2 ^ g * z - 1) / 3) := by
      intro B
      have hrew : r + 1 + D = (r + D) + 1 := by omega
      rw [hrew, Ctree]
      have hAeq : ∀ b, A_leg (r + D) z b ↔ A_leg 1 z b := by
        intro b; unfold A_leg
        exact ⟨fun h => ⟨h.1, h.2.1, by rcases h.2.2 with h0 | h9; omega; exact Or.inr h9⟩,
               fun h => ⟨h.1, h.2.1, by rcases h.2.2 with h0 | h9; omega; exact Or.inr h9⟩⟩
      exact Finset.sum_congr (by ext b; simp only [Finset.mem_filter, hAeq]) (fun _ _ => rfl)
    rw [hC_eq n, hC_eq m, Finset.mul_sum, Finset.mul_sum]
    have hsub : (Finset.Icc 1 n).filter (fun b => A_leg 1 z b) ⊆
        (Finset.Icc 1 m).filter (fun b => A_leg 1 z b) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      exact ⟨⟨hb.1.1, by omega⟩, hb.2⟩
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset hsub)
    intro g hg
    have hg_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
    have hg_A := (Finset.mem_filter.mp hg).2
    by_cases hng : n - g < r + D
    · rw [Ctree_zero_of_lt (r + D) (n - g) _ hng, Nat.mul_zero]
      exact Nat.zero_le _
    · have hz'_mod3 : ((2 ^ g * z - 1) / 3) % 3 ≠ 0 := by
        have h9 : 2 ^ g * z % 9 ≠ 1 := by rcases hg_A.2.2 with h | h; omega; exact h
        have h3 := hg_A.2.1
        omega
      have hih := ih D (n - g) (m - g) ((2 ^ g * z - 1) / 3) hD (by omega) (by omega) hz'_mod3
      set u : ℕ := (n - g) + 2 * D - (r + 1)
      set v : ℕ := (m - g) + 2 - (r + 3 * D)
      have huv : u ≤ v := by omega
      have hV_eq : m + 2 - (r + 1 + 3 * D) = v + (g - 1) := by omega
      have hU_eq : n + 2 * D - (r + 1 + 1) = u + (g - 1) := by omega
      have hmon := choose_ratio_mono D u v (g - 1) huv
      have hv_pos : 0 < v.choose D := Nat.choose_pos (by omega)
      have hmul : v.choose D * ((m + 2 - (r + 1 + 3 * D)).choose D * Ctree (r + D) (n - g) ((2 ^ g * z - 1) / 3)) ≤
          v.choose D * ((n + 2 * D - (r + 1 + 1)).choose D * Ctree (r + D) (m - g) ((2 ^ g * z - 1) / 3)) := by
        rw [hV_eq, hU_eq]
        calc v.choose D * ((v + (g - 1)).choose D * Ctree (r + D) (n - g) ((2 ^ g * z - 1) / 3))
            = (v + (g - 1)).choose D * (v.choose D * Ctree (r + D) (n - g) ((2 ^ g * z - 1) / 3)) := by ring
          _ ≤ (v + (g - 1)).choose D * (u.choose D * Ctree (r + D) (m - g) ((2 ^ g * z - 1) / 3)) :=
              Nat.mul_le_mul_left _ hih
          _ = ((v + (g - 1)).choose D * u.choose D) * Ctree (r + D) (m - g) ((2 ^ g * z - 1) / 3) := by ring
          _ ≤ ((u + (g - 1)).choose D * v.choose D) * Ctree (r + D) (m - g) ((2 ^ g * z - 1) / 3) :=
              Nat.mul_le_mul_right _ hmon
          _ = v.choose D * ((u + (g - 1)).choose D * Ctree (r + D) (m - g) ((2 ^ g * z - 1) / 3)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hv_pos

private lemma boost_capacity : (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y => ((I n).filter (fun x => Tn n x = y)).card; ∀ n m k D y : ℕ, 0 < D → D ≤ k → k ≤ n → n + 5 * D ≤ m + 3 → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → Nat.choose (m + 2 - (k + 2 * D)) D * N n y ≤ Nat.choose (n + 3 * D - (k + 1)) D * N m y) := by
  classical
  dsimp only
  intro n m k D y hD hDk hkn hnm hy_lo hy_hi hy3
  have hNn : ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x => Tn_c n x = y)).card = Ctree k n y := by
    have h := N_scaled_eq_Ctree k 0 n y (Or.inr hy3) (by simpa using hy_lo) (by simpa using hy_hi)
    simpa using h
  have hNm : ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => Tn_c m x = y)).card = Ctree k m y := by
    have h := N_scaled_eq_Ctree k 0 m y (Or.inr hy3) (by simpa using hy_lo) (by simpa using hy_hi)
    simpa using h
  change Nat.choose (m + 2 - (k + 2 * D)) D *
      ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x => Tn_c n x = y)).card ≤
    Nat.choose (n + 3 * D - (k + 1)) D *
      ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (fun x => Tn_c m x = y)).card
  rw [hNn, hNm]
  set r : ℕ := k - D
  have hkr : k = r + D := by omega
  have hcap := Ctree_capacity r D n m y hD (by omega) hnm hy3
  rw [show r + D = k by omega] at hcap
  rw [show r + 3 * D = k + 2 * D by omega] at hcap
  rw [show n + 2 * D - (r + 1) = n + 3 * D - (k + 1) by omega] at hcap
  exact hcap


private lemma desc_choose_pow_le (a b U V D : ℕ) (hba : b ≤ a) (hDU : D ≤ U) (hUV : U ≤ V)
    (hprod : a * U ≤ b * V) :
    a ^ D * U.choose D ≤ b ^ D * V.choose D := by
  have hfac : ∀ X : ℕ, D.factorial * X.choose D = ∏ i ∈ Finset.range D, (X - i) := by
    intro X
    have h1 : X.descFactorial D = D.factorial * X.choose D := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
    rw [← h1]
    clear h1 hba hDU hUV hprod
    induction D with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, ← ih, Nat.descFactorial_succ, Nat.mul_comm]
  have hpos : 0 < D.factorial := Nat.factorial_pos D
  have hmul : D.factorial * (a ^ D * U.choose D) ≤ D.factorial * (b ^ D * V.choose D) := by
    calc D.factorial * (a ^ D * U.choose D)
        = a ^ D * (D.factorial * U.choose D) := by ring
      _ = (∏ _i ∈ Finset.range D, a) * (∏ i ∈ Finset.range D, (U - i)) := by rw [hfac U, Finset.prod_const, Finset.card_range]
      _ = ∏ i ∈ Finset.range D, (a * (U - i)) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ i ∈ Finset.range D, (b * (V - i)) := by
            refine Finset.prod_le_prod' (fun i hi => ?_)
            have hiD : i < D := Finset.mem_range.mp hi
            have h1 : a * (U - i) + a * i = a * U := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            have h2 : b * (V - i) + b * i = b * V := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            have h3 : b * i ≤ a * i := Nat.mul_le_mul_right i hba
            omega
      _ = (∏ _i ∈ Finset.range D, b) * (∏ i ∈ Finset.range D, (V - i)) := Finset.prod_mul_distrib
      _ = b ^ D * (D.factorial * V.choose D) := by rw [hfac V, Finset.prod_const, Finset.card_range]
      _ = D.factorial * (b ^ D * V.choose D) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

private lemma K_eq_of_Tn_eq (n x₁ x₂ : ℕ)
    (h1 : x₁ ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)))
    (h2 : x₂ ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)))
    (heq : Tn_c n x₁ = Tn_c n x₂) : K_c n x₁ = K_c n x₂ := by
  have hb1 := band_bounds 0 n x₁ (by simpa using (Finset.mem_Ico.mp h1).1) (by simpa using (Finset.mem_Ico.mp h1).2)
  have hb2 := band_bounds 0 n x₂ (by simpa using (Finset.mem_Ico.mp h2).1) (by simpa using (Finset.mem_Ico.mp h2).2)
  simp only [pow_zero, one_mul, mul_one] at hb1 hb2
  rw [heq] at hb1
  have hcontra : ∀ u v : ℕ, K_c n u < K_c n v → Tn_c n x₂ < 2 * 3 ^ K_c n u → 3 ^ K_c n v ≤ Tn_c n x₂ → False := by
    intro u v hlt hhi hlo
    have hpow : 3 * 3 ^ K_c n u ≤ 3 ^ K_c n v := by
      have : 3 ^ (K_c n u + 1) ≤ 3 ^ K_c n v := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hlt)
      rw [pow_succ] at this; linarith
    omega
  rcases lt_trichotomy (K_c n x₁) (K_c n x₂) with hlt | h | hgt
  · exact absurd (hcontra x₁ x₂ hlt hb1.2 hb2.1) id
  · exact h
  · exact absurd (hcontra x₂ x₁ hgt hb2.2 hb1.1) id

private lemma Tn_mod3_ne_zero_of_K_pos (n x : ℕ) (hK : 0 < K_c n x) : Tn_c n x % 3 ≠ 0 := by
  let S := (Finset.range n).filter (fun i => Tn_c i x % 2 = 1)
  have hne : S.Nonempty := Finset.card_pos.mp hK
  set t := S.max' hne
  have ht_mem : t ∈ S := Finset.max'_mem S hne
  have ht_lt : t < n := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
  have ht_odd : Tn_c t x % 2 = 1 := (Finset.mem_filter.mp ht_mem).2
  have hafter : K_c (n - (t + 1)) (Tn_c (t + 1) x) = 0 := by
    rw [K_c, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    have hj_lt : j < n - (t + 1) := Finset.mem_range.mp hj
    rw [← Tn_c_add]
    intro ho
    have hle := Finset.le_max' S (t + 1 + j) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ho⟩)
    omega
  have hTn_after := Tn_c_of_all_even (n - (t + 1)) (Tn_c (t + 1) x) hafter
  rw [← Tn_c_add, show t + 1 + (n - (t + 1)) = n by omega] at hTn_after
  have hT : 2 * Tn_c (t + 1) x = 3 * Tn_c t x + 1 := by
    change 2 * T_c (Tn_c t x) = 3 * Tn_c t x + 1
    simp only [T_c, show Tn_c t x % 2 ≠ 0 by omega, ↓reduceIte]; omega
  have hmul : 2 * 2 ^ (n - (t + 1)) * Tn_c n x = 3 * Tn_c t x + 1 := by
    rw [Nat.mul_assoc, ← hTn_after, hT]
  intro h0
  have : (2 * 2 ^ (n - (t + 1)) * Tn_c n x) % 3 = 0 := by
    rw [Nat.mul_mod, h0]; simp
  omega

private lemma K_c_add (a b x : ℕ) : K_c (a + b) x = K_c a x + K_c b (Tn_c a x) := by
  induction b with
  | zero => simp [K_c]
  | succ b ih =>
    rw [← Nat.add_assoc, K_c_succ (a + b) x, K_c_succ b (Tn_c a x), ih, Tn_c_add]
    omega

private lemma K_c_mono (x : ℕ) : Monotone (fun t => K_c t x) := by
  intro a b hab
  dsimp only
  have : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  rw [this, K_c_add]
  omega

private lemma exists_unique_odd_at_count (n x D : ℕ) (hD : D < K_c n x) :
    ∃! t : ℕ, t < n ∧ Tn_c t x % 2 = 1 ∧ K_c t x = D := by
  have hex : ∃ t : ℕ, t < n ∧ Tn_c t x % 2 = 1 ∧ K_c t x = D := by
    induction n with
    | zero => simp [K_c] at hD
    | succ n ih =>
      rw [K_c_succ] at hD
      by_cases hlt : D < K_c n x
      · obtain ⟨t, ht1, ht2, ht3⟩ := ih hlt
        exact ⟨t, by omega, ht2, ht3⟩
      · split_ifs at hD with ho
        · exact ⟨n, by omega, ho, by omega⟩
        · omega
  obtain ⟨t0, ht0_lt, ht0_odd, ht0_K⟩ := hex
  refine ⟨t0, ⟨ht0_lt, ht0_odd, ht0_K⟩, ?_⟩
  intro t ⟨_, ht_odd, ht_K⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : K_c (t + 1) x = D + 1 := by rw [K_c_succ, if_pos ht_odd, ht_K]
    have h2 : K_c (t + 1) x ≤ K_c t0 x := K_c_mono x (Nat.succ_le_of_lt hlt)
    omega
  · have h1 : K_c (t0 + 1) x = D + 1 := by rw [K_c_succ, if_pos ht0_odd, ht0_K]
    have h2 : K_c (t0 + 1) x ≤ K_c t x := K_c_mono x (Nat.succ_le_of_lt hgt)
    omega

private lemma exists_finset_inj_nat {α : Type*} [DecidableEq α]
    (s : Finset α) (t : Finset ℕ) (hcard : s.card ≤ t.card) :
    ∃ f : α → ℕ, Set.InjOn f (↑s : Set α) ∧ ∀ x ∈ s, f x ∈ t := by
  classical
  have hfc : Fintype.card {x // x ∈ s} ≤ Fintype.card {y // y ∈ t} := by
    simpa [Fintype.card_coe] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hfc
  let f : α → ℕ := fun x => if hx : x ∈ s then (e ⟨x, hx⟩).1 else 0
  refine ⟨f, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ ∈ s := Finset.mem_coe.mp hx₁
    have h2 : x₂ ∈ s := Finset.mem_coe.mp hx₂
    dsimp only [f] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    have hsub : (⟨x₁, h1⟩ : {x // x ∈ s}) = ⟨x₂, h2⟩ := e.injective (Subtype.ext heq)
    exact congr_arg Subtype.val hsub
  · intro x hx
    dsimp only [f]
    rw [dif_pos hx]
    exact (e ⟨x, hx⟩).2

theorem Conjectures.Collatz.BoostPacket : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun i => Tn i x % 2 = 1)).card; let d : ℕ → ℕ := fun k => (k + 4) / 8; ∀ n : ℕ, ∃ F : ℕ × ℕ → ℕ, let U : Set (ℕ × ℕ) := {p | p.1 ∈ I n ∧ p.2 < 2 ^ (d (K n p.1))}; Set.InjOn F U ∧ ∀ p ∈ U, F p ∈ I (2 * n) ∧ Tn (2 * n) (F p) = Tn n p.1 ∧ ∀ t : ℕ, t < n → Tn t p.1 % 2 = 1 → d (K n p.1) ≤ K t p.1 → Tn (n + t) (F p) = Tn t p.1)) := by
  classical
  dsimp only
  intro n
  let I : ℕ → Finset ℕ := fun m => Finset.Ico (2 ^ m) (2 ^ (m + 1))
  let d : ℕ → ℕ := fun k => (k + 4) / 8
  -- Helper: unique pivot time t_piv x when d (K_c n x) > 0
  have hD_lt_K : ∀ k : ℕ, 0 < d k → d k < k := by
    intro k hd; dsimp only [d] at hd ⊢; omega
  let Gn : ℕ → ℕ → Finset ℕ := fun t z => (I n).filter (fun x => Tn_c t x = z)
  let G2n : ℕ → ℕ → Finset ℕ := fun t z => (I (2 * n)).filter (fun x => Tn_c (n + t) x = z)
  -- Key cardinality inequality for every valid pivot (t, z, D)
  have hgroup_card : ∀ t z D : ℕ,
      (∃ x0 ∈ I n, 0 < D ∧ D = d (K_c n x0) ∧ t < n ∧ Tn_c t x0 = z ∧ Tn_c t x0 % 2 = 1 ∧ K_c t x0 = D) →
      (Gn t z ×ˢ Finset.range (2 ^ D)).card ≤ (G2n t z).card := by
    rintro t z D ⟨x0, hx0, hD_pos, hD_eq, ht_lt, hTx0, _, hKtx0⟩
    set k : ℕ := K_c n x0
    have hk_le_n : k ≤ n := le_trans (Finset.card_filter_le _ _) (by simp)
    have hDk : D < k := by rw [hD_eq]; exact hD_lt_K k (by omega)
    -- t ≤ n - k + D because K_c (n - t) z = k - D ≤ n - t
    have hKrem : K_c (n - t) z = k - D := by
      have hadd := K_c_add t (n - t) x0
      rw [Nat.add_sub_of_le (le_of_lt ht_lt), hTx0, hKtx0] at hadd
      omega
    have hrem_le : k - D ≤ n - t := by
      rw [← hKrem]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    have ht_ub : t ≤ n - k + D := by omega
    have hD_le_t : D ≤ t := by
      rw [← hKtx0]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    have h8D : 8 * D ≤ k + 4 := by rw [hD_eq]; dsimp only [d]; omega
    -- Check z % 3 ≠ 0 and band bounds for z at scale S = n - t
    have hz3 : z % 3 ≠ 0 := by rw [← hTx0]; exact Tn_mod3_ne_zero_of_K_pos t x0 (by omega)
    set S : ℕ := n - t
    have hSt : S + t = n := Nat.sub_add_cancel (le_of_lt ht_lt)
    have hSnt : S + (n + t) = 2 * n := by omega
    have hx0I := Finset.mem_Ico.mp hx0
    have hband := band_bounds S t x0 (by rw [hSt]; exact hx0I.1) (by rw [hSt]; exact hx0I.2)
    rw [hTx0, hKtx0] at hband
    have hz_lo : 2 ^ S * 3 ^ D < z := by
      have hne : z ≠ 2 ^ S * 3 ^ D := by
        intro heq
        have hd3 : 3 ∣ 3 ^ D := dvd_pow_self 3 (by omega)
        have : z % 3 = 0 := by rw [heq]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd3 _)
        omega
      omega
    have hGn_eq : (Gn t z).card = Ctree D t z := by
      have h := N_scaled_eq_Ctree D S t z (Or.inr hz3) hz_lo hband.2
      rwa [hSt] at h
    have hG2n_eq : (G2n t z).card = Ctree D (n + t) z := by
      have h := N_scaled_eq_Ctree D S (n + t) z (Or.inr hz3) hz_lo hband.2
      rwa [hSnt] at h
    rw [Finset.card_product, Finset.card_range, Nat.mul_comm, hGn_eq, hG2n_eq]
    have hup := Ctree_upper D hD_pos t z hz3
    have hlo := Ctree_lower D hD_pos (n + t) z hz3
    have h2U_le_V : 2 * (t + 2 * D - 1) ≤ 1 * (n + t + 2 - 3 * D) := by omega
    have hdesc := desc_choose_pow_le 2 1 (t + 2 * D - 1) (n + t + 2 - 3 * D) D
      (by decide) (by omega) (by omega) h2U_le_V
    rw [one_pow, one_mul] at hdesc
    have hpos : 0 < 2 * 3 ^ (D - 1) := by positivity
    have hmul : (2 * 3 ^ (D - 1)) * (2 ^ D * Ctree D t z) ≤ (2 * 3 ^ (D - 1)) * Ctree D (n + t) z := by
      calc (2 * 3 ^ (D - 1)) * (2 ^ D * Ctree D t z)
          = 2 ^ D * (2 * 3 ^ (D - 1) * Ctree D t z) := by ring
        _ ≤ 2 ^ D * (t + 2 * D - 1).choose D := Nat.mul_le_mul_left _ hup
        _ ≤ (n + t + 2 - 3 * D).choose D := hdesc
        _ ≤ 2 * 3 ^ (D - 1) * Ctree D (n + t) z := hlo
    exact Nat.le_of_mul_le_mul_left hmul hpos
  -- Choose a per-group injection φ (t, z, D) : ℕ × ℕ → ℕ for every valid triple
  have hgroup_inj : ∀ t z D : ℕ,
      ∃ φ : ℕ × ℕ → ℕ,
        (∃ x0 ∈ I n, 0 < D ∧ D = d (K_c n x0) ∧ t < n ∧ Tn_c t x0 = z ∧ Tn_c t x0 % 2 = 1 ∧ K_c t x0 = D) →
        Set.InjOn φ (↑(Gn t z ×ˢ Finset.range (2 ^ D)) : Set (ℕ × ℕ)) ∧
        ∀ p ∈ Gn t z ×ˢ Finset.range (2 ^ D), φ p ∈ G2n t z := by
    intro t z D
    by_cases hv : ∃ x0 ∈ I n, 0 < D ∧ D = d (K_c n x0) ∧ t < n ∧ Tn_c t x0 = z ∧ Tn_c t x0 % 2 = 1 ∧ K_c t x0 = D
    · obtain ⟨φ, hinj, hmem⟩ := exists_finset_inj_nat (Gn t z ×ˢ Finset.range (2 ^ D)) (G2n t z) (hgroup_card t z D hv)
      exact ⟨φ, fun _ => ⟨hinj, hmem⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hv⟩
  choose φ hφ using hgroup_inj
  -- Define pivot time piv x for x with 0 < d (K_c n x)
  let piv : ℕ → ℕ := fun x =>
    if h : ∃ t : ℕ, t < n ∧ Tn_c t x % 2 = 1 ∧ K_c t x = d (K_c n x) then Classical.choose h else 0
  have hpiv_spec : ∀ x : ℕ, 0 < d (K_c n x) →
      piv x < n ∧ Tn_c (piv x) x % 2 = 1 ∧ K_c (piv x) x = d (K_c n x) := by
    intro x hD
    have hlt : d (K_c n x) < K_c n x := hD_lt_K (K_c n x) hD
    obtain ⟨t, ht, _⟩ := exists_unique_odd_at_count n x (d (K_c n x)) hlt
    have hex : ∃ t : ℕ, t < n ∧ Tn_c t x % 2 = 1 ∧ K_c t x = d (K_c n x) := ⟨t, ht⟩
    dsimp only [piv]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  -- Define global F : ℕ × ℕ → ℕ
  let F : ℕ × ℕ → ℕ := fun p =>
    if d (K_c n p.1) = 0 then 2 ^ n * p.1
    else φ (piv p.1) (Tn_c (piv p.1) p.1) (d (K_c n p.1)) p
  -- Helper: properties of F p for p ∈ U
  have hF_prop : ∀ p : ℕ × ℕ, p.1 ∈ I n → p.2 < 2 ^ (d (K_c n p.1)) →
      F p ∈ I (2 * n) ∧
      Tn_c (2 * n) (F p) = Tn_c n p.1 ∧
      K_c (2 * n) (F p) = K_c n p.1 ∧
      (∀ t : ℕ, t < n → Tn_c t p.1 % 2 = 1 → d (K_c n p.1) ≤ K_c t p.1 → Tn_c (n + t) (F p) = Tn_c t p.1) ∧
      (0 < d (K_c n p.1) → Tn_c (n + piv p.1) (F p) = Tn_c (piv p.1) p.1 ∧ K_c (n + piv p.1) (F p) = d (K_c n p.1)) := by
    intro p hxI hh
    by_cases hD0 : d (K_c n p.1) = 0
    · have hFeq : F p = 2 ^ n * p.1 := by dsimp only [F]; rw [if_pos hD0]
      rw [hFeq]
      have hxI' := Finset.mem_Ico.mp hxI
      have hmem2 : 2 ^ n * p.1 ∈ I (2 * n) := by
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · have h1 : 2 ^ n * 2 ^ n ≤ 2 ^ n * p.1 := Nat.mul_le_mul_left _ hxI'.1
          rw [← pow_add, show n + n = 2 * n by omega] at h1; exact h1
        · have h2 : 2 ^ n * p.1 < 2 ^ n * 2 ^ (n + 1) := Nat.mul_lt_mul_of_pos_left hxI'.2 (Nat.two_pow_pos n)
          rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega] at h2; exact h2
      have hTn2 : Tn_c (2 * n) (2 ^ n * p.1) = Tn_c n p.1 := by
        rw [show 2 * n = n + n by omega, Tn_c_add, Tn_c_pow2_mul]
      have hK2 : K_c (2 * n) (2 ^ n * p.1) = K_c n p.1 := by
        have hK0 : K_c n (2 ^ n * p.1) = 0 := by
          rw [K_c, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i hi
          have hev := Tn_c_even_of_lt n p.1 i (Finset.mem_range.mp hi)
          omega
        rw [show 2 * n = n + n by omega, K_c_add, hK0, Nat.zero_add, Tn_c_pow2_mul]
      refine ⟨hmem2, hTn2, hK2, ?_, fun h => by omega⟩
      intro t _ _ _
      rw [Tn_c_add, Tn_c_pow2_mul]
    · have hD_pos : 0 < d (K_c n p.1) := by omega
      have hFeq : F p = φ (piv p.1) (Tn_c (piv p.1) p.1) (d (K_c n p.1)) p := by
        dsimp only [F]; rw [if_neg hD0]
      rw [hFeq]
      set t0 := piv p.1
      set z0 := Tn_c t0 p.1
      set D0 := d (K_c n p.1)
      obtain ⟨ht0_lt, hz0_odd, hKt0⟩ := hpiv_spec p.1 hD_pos
      have hv : ∃ x0 ∈ I n, 0 < D0 ∧ D0 = d (K_c n x0) ∧ t0 < n ∧ Tn_c t0 x0 = z0 ∧ Tn_c t0 x0 % 2 = 1 ∧ K_c t0 x0 = D0 :=
        ⟨p.1, hxI, hD_pos, rfl, ht0_lt, rfl, hz0_odd, hKt0⟩
      have hpmem : p ∈ Gn t0 z0 ×ˢ Finset.range (2 ^ D0) :=
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hxI, rfl⟩, Finset.mem_range.mpr hh⟩
      have hG2mem : φ t0 z0 D0 p ∈ G2n t0 z0 := (hφ t0 z0 D0 hv).2 p hpmem
      have hmem2 : φ t0 z0 D0 p ∈ I (2 * n) := (Finset.mem_filter.mp hG2mem).1
      have hTn_piv : Tn_c (n + t0) (φ t0 z0 D0 p) = z0 := (Finset.mem_filter.mp hG2mem).2
      have hTn2 : Tn_c (2 * n) (φ t0 z0 D0 p) = Tn_c n p.1 := by
        have h1 : 2 * n = (n + t0) + (n - t0) := by omega
        have h2 : n = t0 + (n - t0) := by omega
        rw [h1, Tn_c_add, hTn_piv]
        conv_rhs => rw [h2, Tn_c_add]
      have hK2 : K_c (2 * n) (φ t0 z0 D0 p) = K_c n p.1 := by
        have hb1 := band_bounds 0 (2 * n) (φ t0 z0 D0 p)
          (by simpa using (Finset.mem_Ico.mp hmem2).1) (by simpa using (Finset.mem_Ico.mp hmem2).2)
        have hb2 := band_bounds 0 n p.1
          (by simpa using (Finset.mem_Ico.mp hxI).1) (by simpa using (Finset.mem_Ico.mp hxI).2)
        simp only [pow_zero, one_mul, mul_one] at hb1 hb2
        rw [hTn2] at hb1
        have hcontra : ∀ a b : ℕ, a < b → Tn_c n p.1 < 2 * 3 ^ a → 3 ^ b ≤ Tn_c n p.1 → False := by
          intro a b hlt hhi hlo
          have hpow : 3 * 3 ^ a ≤ 3 ^ b := by
            have : 3 ^ (a + 1) ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hlt)
            rw [pow_succ] at this; linarith
          omega
        rcases lt_trichotomy (K_c (2 * n) (φ t0 z0 D0 p)) (K_c n p.1) with hlt | heq | hgt
        · exact absurd (hcontra _ _ hlt hb1.2 hb2.1) id
        · exact heq
        · exact absurd (hcontra _ _ hgt hb2.2 hb1.1) id
      have hKpiv2 : K_c (n + t0) (φ t0 z0 D0 p) = D0 := by
        have hadd1 := K_c_add (n + t0) (n - t0) (φ t0 z0 D0 p)
        rw [show (n + t0) + (n - t0) = 2 * n by omega, hK2, hTn_piv] at hadd1
        have hadd2 := K_c_add t0 (n - t0) p.1
        rw [show t0 + (n - t0) = n by omega, hKt0] at hadd2
        change K_c n p.1 = D0 + K_c (n - t0) z0 at hadd2
        omega
      refine ⟨hmem2, hTn2, hK2, ?_, fun _ => ⟨hTn_piv, hKpiv2⟩⟩
      intro t ht_lt ht_odd hKt_ge
      have ht0_le_t : t0 ≤ t := by
        by_contra hlt
        have ht_lt_t0 : t < t0 := by omega
        have h1 : K_c (t + 1) p.1 ≤ K_c t0 p.1 := K_c_mono p.1 (Nat.succ_le_of_lt ht_lt_t0)
        rw [K_c_succ, if_pos ht_odd, hKt0] at h1
        omega
      have h1 : n + t = (n + t0) + (t - t0) := by omega
      have h2 : t = t0 + (t - t0) := by omega
      rw [h1, Tn_c_add, hTn_piv]
      conv_rhs => rw [h2, Tn_c_add]
  refine ⟨F, ?_, ?_⟩
  · -- Prove Set.InjOn F U
    intro p₁ hp₁ p₂ hp₂ heq
    rcases hp₁ with ⟨hx1, hh1⟩
    rcases hp₂ with ⟨hx2, hh2⟩
    have hp1 := hF_prop p₁ hx1 hh1
    have hp2 := hF_prop p₂ hx2 hh2
    have hK_eq : K_c n p₁.1 = K_c n p₂.1 := by
      have h1 := hp1.2.2.1
      have h2 := hp2.2.2.1
      rw [heq] at h1
      omega
    have hD_eq : d (K_c n p₁.1) = d (K_c n p₂.1) := congr_arg d hK_eq
    by_cases hD0 : d (K_c n p₁.1) = 0
    · have hD0' : d (K_c n p₂.1) = 0 := by omega
      have h1 : F p₁ = 2 ^ n * p₁.1 := by dsimp only [F]; rw [if_pos hD0]
      have h2 : F p₂ = 2 ^ n * p₂.1 := by dsimp only [F]; rw [if_pos hD0']
      rw [h1, h2] at heq
      have hx_eq : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) heq
      have hh1' : p₁.2 = 0 := by change p₁.2 < 2 ^ d (K_c n p₁.1) at hh1; rw [hD0, pow_zero] at hh1; omega
      have hh2' : p₂.2 = 0 := by change p₂.2 < 2 ^ d (K_c n p₂.1) at hh2; rw [hD0', pow_zero] at hh2; omega
      exact Prod.ext hx_eq (by omega)
    · have hD_pos : 0 < d (K_c n p₁.1) := by omega
      have hD_pos2 : 0 < d (K_c n p₂.1) := by omega
      obtain ⟨ht1_lt, hz1_odd, hKt1⟩ := hpiv_spec p₁.1 hD_pos
      obtain ⟨ht2_lt, hz2_odd, hKt2⟩ := hpiv_spec p₂.1 hD_pos2
      obtain ⟨hTn1, hKp1⟩ := hp1.2.2.2.2 hD_pos
      obtain ⟨hTn2, hKp2⟩ := hp2.2.2.2.2 hD_pos2
      -- Both n + piv p₁.1 and n + piv p₂.1 are the unique odd time < 2*n with K = d(K_c n p₁.1) for F p₁ = F p₂
      have hu := exists_unique_odd_at_count (2 * n) (F p₁) (d (K_c n p₁.1))
        (by rw [hp1.2.2.1]; exact hD_lt_K _ hD_pos)
      obtain ⟨u0, _, huniq⟩ := hu
      have hu1 : n + piv p₁.1 = u0 := huniq (n + piv p₁.1) ⟨by omega, by rw [hTn1]; exact hz1_odd, hKp1⟩
      have hu2 : n + piv p₂.1 = u0 := huniq (n + piv p₂.1)
        ⟨by omega, by rw [heq, hTn2]; exact hz2_odd, by rw [heq, hKp2, ← hD_eq]⟩
      have hpiv_eq : piv p₁.1 = piv p₂.1 := by omega
      have hz_eq : Tn_c (piv p₁.1) p₁.1 = Tn_c (piv p₂.1) p₂.1 := by
        rw [← hTn1, heq, hpiv_eq, hTn2]
      have hF1 : F p₁ = φ (piv p₁.1) (Tn_c (piv p₁.1) p₁.1) (d (K_c n p₁.1)) p₁ := by dsimp only [F]; rw [if_neg hD0]
      have hF2 : F p₂ = φ (piv p₁.1) (Tn_c (piv p₁.1) p₁.1) (d (K_c n p₁.1)) p₂ := by
        dsimp only [F]; rw [if_neg (by omega), ← hz_eq, ← hpiv_eq, ← hD_eq]
      rw [hF1, hF2] at heq
      have hv : ∃ x0 ∈ I n, 0 < d (K_c n p₁.1) ∧ d (K_c n p₁.1) = d (K_c n x0) ∧
          piv p₁.1 < n ∧ Tn_c (piv p₁.1) x0 = Tn_c (piv p₁.1) p₁.1 ∧
          Tn_c (piv p₁.1) x0 % 2 = 1 ∧ K_c (piv p₁.1) x0 = d (K_c n p₁.1) :=
        ⟨p₁.1, hx1, hD_pos, rfl, ht1_lt, rfl, hz1_odd, hKt1⟩
      have hm1 : p₁ ∈ Gn (piv p₁.1) (Tn_c (piv p₁.1) p₁.1) ×ˢ Finset.range (2 ^ d (K_c n p₁.1)) :=
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx1, rfl⟩, Finset.mem_range.mpr hh1⟩
      have hm2 : p₂ ∈ Gn (piv p₁.1) (Tn_c (piv p₁.1) p₁.1) ×ˢ Finset.range (2 ^ d (K_c n p₁.1)) :=
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx2, by conv_lhs => rw [hpiv_eq]; exact hz_eq.symm⟩,
          Finset.mem_range.mpr (by rw [hD_eq]; exact hh2)⟩
      exact (hφ _ _ _ hv).1 (Finset.mem_coe.mpr hm1) (Finset.mem_coe.mpr hm2) heq
  · intro p ⟨hxI, hh⟩
    have hp := hF_prop p hxI hh
    exact ⟨hp.1, hp.2.1, hp.2.2.2.1⟩
