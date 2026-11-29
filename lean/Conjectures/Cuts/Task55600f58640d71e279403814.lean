import Mathlib

namespace Conjectures.Cuts.Task55600f58640d71e279403814_aux

theorem exists_cell (x1 : ℝ) (hx1 : 0 < x1) (x3 : ℕ) (hx3 : 0 < x3) (x5 : ℝ) :
    ∃ (x6 : ℤ), ∃ x7 < x3, x1 * ↑x6 + x1 * ↑x7 / ↑x3 ≤ x5 ∧
      x5 ≤ x1 * ↑x6 + x1 * ↑x7 / ↑x3 + x1 / ↑x3 := by
  have hx3r : (0 : ℝ) < (x3 : ℝ) := by exact_mod_cast hx3
  set a : ℝ := x5 / x1
  set n : ℤ := ⌊a⌋
  have hn1 : (n : ℝ) ≤ a := Int.floor_le a
  have hn2 : a < (n : ℝ) + 1 := Int.lt_floor_add_one a
  set b : ℝ := (a - (n : ℝ)) * (x3 : ℝ)
  have hb0 : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hn1) hx3r.le
  have hb1 : b < (x3 : ℝ) := by
    have h : a - (n : ℝ) < 1 := by linarith
    nlinarith
  set m : ℕ := ⌊b⌋₊
  have hm1 : (m : ℝ) ≤ b := Nat.floor_le hb0
  have hm2 : b < (m : ℝ) + 1 := Nat.lt_floor_add_one b
  have hm3 : m < x3 := by
    have h : (m : ℝ) < (x3 : ℝ) := lt_of_le_of_lt hm1 hb1
    exact_mod_cast h
  have ha : x1 * a = x5 := by
    dsimp [a]
    field_simp
  refine ⟨n, m, hm3, ?_, ?_⟩
  · have hstep : (m : ℝ) / (x3 : ℝ) ≤ a - (n : ℝ) := by
      rw [div_le_iff₀ hx3r]
      exact hm1
    have hstep2 : x1 * ((n : ℝ) + (m : ℝ) / (x3 : ℝ)) ≤ x1 * a :=
      mul_le_mul_of_nonneg_left (by linarith) hx1.le
    have hid : x1 * (n : ℝ) + x1 * (m : ℝ) / (x3 : ℝ) =
        x1 * ((n : ℝ) + (m : ℝ) / (x3 : ℝ)) := by ring
    linarith
  · have hstep : a - (n : ℝ) < ((m : ℝ) + 1) / (x3 : ℝ) := by
      rw [lt_div_iff₀ hx3r]
      exact hm2
    have hstep2 : x1 * a ≤ x1 * ((n : ℝ) + ((m : ℝ) + 1) / (x3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hx1.le
    have hid : x1 * ((n : ℝ) + ((m : ℝ) + 1) / (x3 : ℝ)) =
        x1 * (n : ℝ) + x1 * (m : ℝ) / (x3 : ℝ) + x1 / (x3 : ℝ) := by ring
    linarith

end Conjectures.Cuts.Task55600f58640d71e279403814_aux

theorem Conjectures.Cuts.Task55600f58640d71e279403814 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), (0 : ℕ) < x3 → ∀ (x5 : ℝ), ∃ (x6 : ℤ), ∃ x7 < x3, x1 * ↑x6 + x1 * ↑x7 / ↑x3 ≤ x5 ∧ x5 ≤ x1 * ↑x6 + x1 * ↑x7 / ↑x3 + x1 / ↑x3 := by
  intro x1 hx1 x3 hx3 x5
  exact Conjectures.Cuts.Task55600f58640d71e279403814_aux.exists_cell x1 hx1 x3 hx3 x5
