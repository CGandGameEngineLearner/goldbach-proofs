import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.Sparsej4ShiftedMajority : ∀ (k : ℕ) (x y : ℝ) (color : Fin (2*k) → ℤ → Bool),
  (2*k : ℝ) * |x-y| < 1 →
  let A := Finset.univ.filter (fun i : Fin (2*k) =>
    color i ⌊x + (i.val : ℝ)/(2*k)⌋ = true)
  let B := Finset.univ.filter (fun i : Fin (2*k) =>
    color i ⌊y + (i.val : ℝ)/(2*k)⌋ = false)
  (if k < A.card then 1 else 0 : ℕ) * (if k < B.card then 1 else 0) = 0 := by
  intro k x y color h A B
  rw [mul_eq_zero]
  by_contra hne
  push_neg at hne
  obtain ⟨h1, h2⟩ := hne
  split_ifs at h1 h2 with hA hB <;> try omega
  have hu : (A ∪ B).card ≤ 2*k := by simpa using Finset.card_le_univ (A ∪ B)
  have ha0 : A.card ≤ 2*k := by simpa using Finset.card_le_univ A
  have hi := Finset.card_union_add_card_inter A B
  have h3 : 1 < (A ∩ B).card := by omega
  have hkpos : 0 < k := by omega
  have hn : (0:ℝ) < 2*k := by
    have : (0:ℝ) < k := by exact_mod_cast hkpos
    linarith
  have hxy : |x - y| < 1/(2*k) := by
    rw [lt_div_iff₀ hn, mul_comm]; exact h
  have aux : ∀ u v p : ℝ, ⌊u + p⌋ ≠ ⌊v + p⌋ → ∃ m : ℤ, (u < m - p ∧ (m:ℝ) - p ≤ v) ∨ (v < m - p ∧ (m:ℝ) - p ≤ u) := by
    intro u v p f
    rcases lt_or_gt_of_ne f with c | c
    · refine ⟨⌊v + p⌋, Or.inl ⟨?_, ?_⟩⟩
      · have h6 : ((⌊u + p⌋ : ℤ) : ℝ) + 1 ≤ ⌊v + p⌋ := by exact_mod_cast Int.add_one_le_iff.mpr c
        linarith [Int.lt_floor_add_one (u + p)]
      · linarith [Int.floor_le (v + p)]
    · refine ⟨⌊u + p⌋, Or.inr ⟨?_, ?_⟩⟩
      · have h6 : ((⌊v + p⌋ : ℤ) : ℝ) + 1 ≤ ⌊u + p⌋ := by exact_mod_cast Int.add_one_le_iff.mpr c
        linarith [Int.lt_floor_add_one (v + p)]
      · linarith [Int.floor_le (u + p)]
  have key : ∀ a b : Fin (2*k), a ∈ A ∩ B → b ∈ A ∩ B → a.val < b.val → False := by
    intro a b ha hb hab
    have ha1 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
    have ha2 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
    have hb1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2
    have hb2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
    have fa : ⌊x + (a.val:ℝ)/(2*k)⌋ ≠ ⌊y + (a.val:ℝ)/(2*k)⌋ := by
      intro e; have h7 := ha1; rw [e, ha2] at h7; simp at h7
    have fb : ⌊x + (b.val:ℝ)/(2*k)⌋ ≠ ⌊y + (b.val:ℝ)/(2*k)⌋ := by
      intro e; have h7 := hb1; rw [e, hb2] at h7; simp at h7
    have hq1 : 1/(2*(k:ℝ)) ≤ (b.val:ℝ)/(2*k) - (a.val:ℝ)/(2*k) := by
      rw [← sub_div]
      have : (a.val:ℝ) + 1 ≤ b.val := by exact_mod_cast hab
      gcongr
      linarith
    have hq2 : (b.val:ℝ)/(2*k) - (a.val:ℝ)/(2*k) ≤ 1 - 1/(2*(k:ℝ)) := by
      have hb3 : b.val + 1 ≤ 2*k := by have := b.isLt; omega
      have : (b.val:ℝ) + 1 ≤ 2*k := by exact_mod_cast hb3
      rw [← sub_div, show (1:ℝ) - 1/(2*k) = (2*k-1)/(2*k) by rw [sub_div, div_self (ne_of_gt hn)]]
      apply div_le_div_of_nonneg_right ?_ hn.le
      have : (0:ℝ) ≤ a.val := by positivity
      linarith
    obtain ⟨m1, e1⟩ := aux x y _ fa
    obtain ⟨m2, e2⟩ := aux x y _ fb
    obtain ⟨c1, c2⟩ := abs_lt.mp hxy
    have D1 : (0:ℝ) < (m2:ℝ) - m1 := by
      rcases e1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases e2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have D2 : (m2:ℝ) - m1 < 1 := by
      rcases e1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases e2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have I1 : (0:ℤ) < m2 - m1 := by exact_mod_cast D1
    have I2 : m2 - m1 < 1 := by exact_mod_cast D2
    omega
  obtain ⟨i, hi', j, hj', hij⟩ := Finset.one_lt_card.mp h3
  rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e)) with c | c
  · exact key i j hi' hj' c
  · exact key j i hj' hi' c
