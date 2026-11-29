import Mathlib

namespace Conjectures.Cuts.Task80b5e893e6ef9223f3433152_aux

private lemma abs_mid_sub {a b : ℝ} (h : |a - b| < 1) : |(a + b) / 2 - a| < 1 / 2 := by
  have h1 : (a + b) / 2 - a = (b - a) / 2 := by ring
  have h2 : |(b - a) / 2| = |a - b| / 2 := by
    rw [abs_div, abs_sub_comm]
    norm_num
  rw [h1, h2]
  linarith

end Conjectures.Cuts.Task80b5e893e6ef9223f3433152_aux

theorem Conjectures.Cuts.Task80b5e893e6ef9223f3433152 :
    ∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x4 x5 = (0 : ℝ)) → (∀ (x6 : Fin (17 : ℕ)), x3 x6 ≥ |x4 x6|) → (∀ (x7 : Fin (17 : ℕ)), x3 x7 ^ (2 : ℕ) + x4 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x7| + |x4 x7| ≤ (2 : ℝ) * x1 x7 ∧ |x3 x7| + |x4 x7| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x7) ∧ |x3 x7| + |x4 x7| ≤ (2 : ℝ) * x2 x7 ∧ |x3 x7| + |x4 x7| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x7)) → (∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x3 x8 * (x11 - x1 x8) + x4 x8 * (x12 - x2 x8)| < (1 / 2 : ℝ) ∧ |-x4 x8 * (x11 - x1 x8) + x3 x8 * (x12 - x2 x8)| < (1 / 2 : ℝ) → ¬(|x3 x9 * (x11 - x1 x9) + x4 x9 * (x12 - x2 x9)| < (1 / 2 : ℝ) ∧ |-x4 x9 * (x11 - x1 x9) + x3 x9 * (x12 - x2 x9)| < (1 / 2 : ℝ))) → False := by
  intro x1 x2 x3 x4 h4 h3 hbox hdisj
  have hx3 : ∀ i, x3 i = 1 := by
    intro i
    have hsq : x3 i ^ (2 : ℕ) = 1 := by
      have := (hbox i).1
      rw [h4 i] at this
      linarith
    have hnonneg : (0 : ℝ) ≤ x3 i := by
      have := h3 i
      rw [h4 i] at this
      simpa using this
    have hfac : (x3 i - 1) * (x3 i + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  have hnorm : ∀ i, |x3 i| + |x4 i| = 1 := by
    intro i
    rw [hx3 i, h4 i]
    norm_num
  have hbound : ∀ i, (0 : ℝ) ≤ x1 i - 1 / 2 ∧ x1 i - 1 / 2 < 4 ∧ (0 : ℝ) ≤ x2 i - 1 / 2 ∧ x2 i - 1 / 2 < 4 := by
    intro i
    obtain ⟨_, h2, h3', h4', h5⟩ := hbox i
    rw [hnorm i] at h2 h3' h4' h5
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsep : ∀ i j : Fin 17, i ≠ j → |x1 i - x1 j| < 1 → |x2 i - x2 j| < 1 → False := by
    intro i j hij hx hy
    have hXi : |x3 i * ((x1 i + x1 j) / 2 - x1 i) + x4 i * ((x2 i + x2 j) / 2 - x2 i)| < (1 / 2 : ℝ) := by
      rw [hx3 i, h4 i]
      have := Conjectures.Cuts.Task80b5e893e6ef9223f3433152_aux.abs_mid_sub hx
      simpa using this
    have hYi : |-x4 i * ((x1 i + x1 j) / 2 - x1 i) + x3 i * ((x2 i + x2 j) / 2 - x2 i)| < (1 / 2 : ℝ) := by
      rw [hx3 i, h4 i]
      have := Conjectures.Cuts.Task80b5e893e6ef9223f3433152_aux.abs_mid_sub (a := x2 i) (b := x2 j) hy
      simpa using this
    have hXj : |x3 j * ((x1 i + x1 j) / 2 - x1 j) + x4 j * ((x2 i + x2 j) / 2 - x2 j)| < (1 / 2 : ℝ) := by
      rw [hx3 j, h4 j]
      have := Conjectures.Cuts.Task80b5e893e6ef9223f3433152_aux.abs_mid_sub (a := x1 j) (b := x1 i) (by rw [abs_sub_comm]; exact hx)
      simpa [add_comm] using this
    have hYj : |-x4 j * ((x1 i + x1 j) / 2 - x1 j) + x3 j * ((x2 i + x2 j) / 2 - x2 j)| < (1 / 2 : ℝ) := by
      rw [hx3 j, h4 j]
      have := Conjectures.Cuts.Task80b5e893e6ef9223f3433152_aux.abs_mid_sub (a := x2 j) (b := x2 i) (by rw [abs_sub_comm]; exact hy)
      simpa [add_comm] using this
    exact hdisj i j hij _ _ ⟨hXi, hYi⟩ ⟨hXj, hYj⟩
  let f : Fin 17 → Fin 4 × Fin 4 := fun i =>
    (⟨⌊x1 i - 1 / 2⌋₊, by
        have := (hbound i).2.1
        have hle := Nat.floor_le (hbound i).1
        exact_mod_cast (by linarith : (⌊x1 i - 1 / 2⌋₊ : ℝ) < 4)⟩,
     ⟨⌊x2 i - 1 / 2⌋₊, by
        have := (hbound i).2.2.2
        have hle := Nat.floor_le (hbound i).2.2.1
        exact_mod_cast (by linarith : (⌊x2 i - 1 / 2⌋₊ : ℝ) < 4)⟩)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hij
    obtain ⟨ha, hb⟩ := hij
    have hx : |x1 i - x1 j| < 1 := by
      have h1 : (⌊x1 j - 1 / 2⌋₊ : ℝ) ≤ x1 i - 1 / 2 := by
        rw [← ha]; exact Nat.floor_le (hbound i).1
      have h2 : x1 j - 1 / 2 < (⌊x1 j - 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (⌊x1 i - 1 / 2⌋₊ : ℝ) ≤ x1 j - 1 / 2 := by
        rw [ha]; exact Nat.floor_le (hbound j).1
      have h4 : x1 i - 1 / 2 < (⌊x1 i - 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_lt]
      constructor <;> linarith
    have hy : |x2 i - x2 j| < 1 := by
      have h1 : (⌊x2 j - 1 / 2⌋₊ : ℝ) ≤ x2 i - 1 / 2 := by
        rw [← hb]; exact Nat.floor_le (hbound i).2.2.1
      have h2 : x2 j - 1 / 2 < (⌊x2 j - 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (⌊x2 i - 1 / 2⌋₊ : ℝ) ≤ x2 j - 1 / 2 := by
        rw [hb]; exact Nat.floor_le (hbound j).2.2.1
      have h4 : x2 i - 1 / 2 < (⌊x2 i - 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_lt]
      constructor <;> linarith
    exact hsep i j hne hx hy
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  omega
