import Mathlib

/-!
A nonempty set of Goldbach representations of `2 * x1 ^ 6` inside `Finset.range (2 * x1 ^ 6 + 1)`
yields an ordered representation with `x3 ≤ x4`.

The counted set is symmetric under `x2 ↦ 2 * x1 ^ 6 - x2`, so its minimum element `m` satisfies
`m ≤ 2 * x1 ^ 6 - m`, and `(m, 2 * x1 ^ 6 - m)` is the required pair.

Self-contained on top of Mathlib; no community module is needed.
-/

namespace Conjectures.Cuts.Taska0dc5f5e20a8512a09ff1272_aux

/-- The set of representations counted in the statement. -/
def repSet (N : ℕ) : Finset ℕ :=
  {x2 ∈ Finset.range (N + 1) | Nat.Prime x2 ∧ Nat.Prime (N - x2)}

/-- The representation set is symmetric under `x2 ↦ N - x2`. -/
theorem mem_repSet_sub {N x : ℕ} (hx : x ∈ repSet N) : N - x ∈ repSet N := by
  have h := Finset.mem_filter.mp hx
  have hxlt : x < N + 1 := Finset.mem_range.mp h.1
  have hxle : x ≤ N := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h.2.2, ?_⟩
  have hsub : N - (N - x) = x := by omega
  rw [hsub]
  exact h.2.1

/-- A nonempty representation set contains an element not exceeding its complement. -/
theorem exists_le_half {N : ℕ} (h : 0 < (repSet N).card) : ∃ x, x ∈ repSet N ∧ x ≤ N - x := by
  have hne : (repSet N).Nonempty := Finset.card_pos.mp h
  refine ⟨(repSet N).min' hne, (repSet N).min'_mem hne, ?_⟩
  exact (repSet N).min'_le (N - (repSet N).min' hne) (mem_repSet_sub ((repSet N).min'_mem hne))

/-- A nonempty representation set gives a Goldbach decomposition with the smaller part first. -/
theorem exists_ordered {N : ℕ} (h : 0 < (repSet N).card) :
    ∃ x3 x4 : ℕ, Nat.Prime x3 ∧ Nat.Prime x4 ∧ x3 + x4 = N ∧ x3 ≤ x4 := by
  obtain ⟨x, hx, hle⟩ := exists_le_half h
  have hm := Finset.mem_filter.mp hx
  have hxlt : x < N + 1 := Finset.mem_range.mp hm.1
  have hxle : x ≤ N := by omega
  refine ⟨x, N - x, hm.2.1, hm.2.2, by omega, hle⟩

end Conjectures.Cuts.Taska0dc5f5e20a8512a09ff1272_aux

theorem Conjectures.Cuts.Taska0dc5f5e20a8512a09ff1272 : ∀ (x1 : ℕ), (0 : ℕ) < {x2 ∈ Finset.range ((2 : ℕ) * x1 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime ((2 : ℕ) * x1 ^ (6 : ℕ) - x2)}.card → ∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ x3 + x4 = (2 : ℕ) * x1 ^ (6 : ℕ) ∧ x3 ≤ x4 := by
  intro x1 h
  exact Conjectures.Cuts.Taska0dc5f5e20a8512a09ff1272_aux.exists_ordered h
