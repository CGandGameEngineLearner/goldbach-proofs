import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Cuts.Task395ba02c0b7383d46aab4a6b : (∀ (x1 x2 x3 x4 : ℕ) (x5 : ℕ → Bool), (0 : ℕ) < x3 → x4 < x3 → {x8 ∈ Finset.Icc x1 x2 | x8 % x3 = x4 ∧ x5 (x8 / x3) = Bool.true}.card = {x8 ∈ Finset.Ico ((x1 - x4) ⌈/⌉ x3) ((x2 + (1 : ℕ) - x4) ⌈/⌉ x3) | x5 x8 = Bool.true}.card) := by
  intro lo hi q r keep hq hr
  have lower (k : ℕ) : (lo - r) ⌈/⌉ q ≤ k ↔ lo ≤ r + q * k := by
    rw [ceilDiv_le_iff_le_mul hq]
    omega
  have upper (k : ℕ) : k < (hi + 1 - r) ⌈/⌉ q ↔ r + q * k ≤ hi := by
    rw [← not_le, ceilDiv_le_iff_le_mul hq]
    omega
  have reconstruct {n : ℕ} (hn : n % q = r) : r + q * (n / q) = n := by
    simpa only [hn] using Nat.mod_add_div n q
  have quotient (k : ℕ) : (r + q * k) / q = k := by
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, zero_add]
  have remainder (k : ℕ) : (r + q * k) % q = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  -- Euclidean division gives the bijection between progression values and indices.
  refine Finset.card_nbij' (fun n => n / q) (fun k => r + q * k) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnInterval, hnResidue, hnKeep⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnLower, hnUpper⟩ := Finset.mem_Icc.mp hnInterval
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hnKeep⟩
    · exact (lower (n / q)).2 (by rwa [reconstruct hnResidue])
    · exact (upper (n / q)).2 (by rwa [reconstruct hnResidue])
  · intro k hk
    obtain ⟨hkInterval, hkKeep⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkLower, hkUpper⟩ := Finset.mem_Ico.mp hkInterval
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(lower k).1 hkLower,
      (upper k).1 hkUpper⟩, remainder k, by rwa [quotient]⟩
  · intro n hn
    exact reconstruct (Finset.mem_filter.mp hn).2.1
  · intro k _
    exact quotient k
