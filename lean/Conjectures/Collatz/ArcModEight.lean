import Mathlib

theorem Conjectures.Collatz.ArcModEight : (by
  classical
  exact (∀ x y a : ℕ, x % 2 = 1 → y % 2 = 1 → 0 < a →
      2 ^ a * y = 3 * x + 1 → (a ≤ 2 ↔ x % 8 ≠ 5))) := by
  intro x y a hx hy ha h
  have hA : 3 ≤ a → x % 8 = 5 := by
    intro ha3
    have h8 : 8 ∣ 3 * x + 1 := by
      rw [← h]
      have hd : 2 ^ 3 ∣ 2 ^ a := pow_dvd_pow 2 ha3
      simpa using dvd_mul_of_dvd_left hd y
    obtain ⟨k, hk⟩ := h8
    omega
  have hB : x % 8 = 5 → 3 ≤ a := by
    intro h5
    by_contra h3
    push_neg at h3
    interval_cases a
    · norm_num at h; omega
    · norm_num at h; omega
  constructor
  · intro hle h5
    have := hB h5
    omega
  · intro hne
    by_contra hlt
    have ha3 : 3 ≤ a := by omega
    exact hne (hA ha3)
