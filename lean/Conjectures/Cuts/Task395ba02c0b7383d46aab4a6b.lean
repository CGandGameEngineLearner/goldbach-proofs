import Mathlib

theorem Conjectures.Cuts.Task395ba02c0b7383d46aab4a6b : (∀ (x1 x2 x3 x4 : ℕ) (x5 : ℕ → Bool), (0 : ℕ) < x3 → x4 < x3 → {x8 ∈ Finset.Icc x1 x2 | x8 % x3 = x4 ∧ x5 (x8 / x3) = Bool.true}.card = {x8 ∈ Finset.Ico ((x1 - x4) ⌈/⌉ x3) ((x2 + (1 : ℕ) - x4) ⌈/⌉ x3) | x5 x8 = Bool.true}.card) := by
  intro l u d r keep hd hr
  have bound (a k : ℕ) : (a - r) ⌈/⌉ d ≤ k ↔ a ≤ d * k + r := by
    rw [ceilDiv_le_iff_le_mul hd, Nat.sub_le_iff_le_add]
  have quot (k : ℕ) : (d * k + r) / d = k := by
    simp [Nat.mul_add_div hd, Nat.div_eq_of_lt hr]
  have rem (k : ℕ) : (d * k + r) % d = r := by
    simp [Nat.mod_eq_of_lt hr]
  refine Finset.card_bij' (fun x _ => x / d) (fun k _ => d * k + r) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have he : d * (x / d) + r = x := hx.2.1 ▸ Nat.div_add_mod x d
    refine ⟨⟨(bound l _).2 (by simpa only [he] using hx.1.1), ?_⟩, hx.2.2⟩
    apply lt_of_not_ge
    intro hn
    have ht := (bound (u + 1) _).1 hn
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    simp only [Finset.mem_filter, Finset.mem_Icc, rem, quot, true_and]
    refine ⟨⟨(bound l _).1 hk.1.1, ?_⟩, hk.2⟩
    apply le_of_not_gt
    intro hn
    exact (Nat.not_le_of_gt hk.1.2) ((bound (u + 1) _).2 (by omega))
  · intro x hx
    simp only [Finset.mem_filter] at hx
    simpa only [hx.2.1] using Nat.div_add_mod x d
  · intro k _
    exact quot k
