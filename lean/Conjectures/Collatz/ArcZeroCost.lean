import Mathlib

private lemma step_le_two_of_ne5 {u v a : ℕ} (hu : u % 2 = 1) (_hv : v % 2 = 1) (_ha : 0 < a)
    (heq : 2 ^ a * v = 3 * u + 1) (hu8 : u % 8 ≠ 5) : a ≤ 2 := by
  by_contra h
  push Not at h
  rcases (show u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 7 by omega) with h1 | h3 | h7
  · have hpow : (2 : ℕ) ^ a = 8 * 2 ^ (a - 3) := by
      conv_lhs => rw [show a = 3 + (a - 3) by omega]
      rw [pow_add]
      norm_num
    rw [hpow] at heq
    have hlin : 8 * (2 ^ (a - 3) * v) = 3 * u + 1 := by
      calc 8 * (2 ^ (a - 3) * v) = (8 * 2 ^ (a - 3)) * v := by ring
        _ = 3 * u + 1 := heq
    omega
  · have hpow : (2 : ℕ) ^ a = 4 * 2 ^ (a - 2) := by
      conv_lhs => rw [show a = 2 + (a - 2) by omega]
      rw [pow_add]
      norm_num
    rw [hpow] at heq
    have hlin : 4 * (2 ^ (a - 2) * v) = 3 * u + 1 := by
      calc 4 * (2 ^ (a - 2) * v) = (4 * 2 ^ (a - 2)) * v := by ring
        _ = 3 * u + 1 := heq
    omega
  · have hpow : (2 : ℕ) ^ a = 4 * 2 ^ (a - 2) := by
      conv_lhs => rw [show a = 2 + (a - 2) by omega]
      rw [pow_add]
      norm_num
    rw [hpow] at heq
    have hlin : 4 * (2 ^ (a - 2) * v) = 3 * u + 1 := by
      calc 4 * (2 ^ (a - 2) * v) = (4 * 2 ^ (a - 2)) * v := by ring
        _ = 3 * u + 1 := heq
    omega

private lemma ne5_of_step_le_two {u v a : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) (ha : 0 < a)
    (heq : 2 ^ a * v = 3 * u + 1) (hle : a ≤ 2) : u % 8 ≠ 5 := by
  have hcase : a = 1 ∨ a = 2 := by omega
  rcases hcase with h | h <;> subst h <;> norm_num at heq <;> omega

theorem Conjectures.Collatz.ArcZeroCost : (by
  classical
  exact (let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let arc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg (K - 1) x a ∧ Set.InjOn x (Set.Iio K);
    let E : ℕ → (ℕ → ℕ) → ℕ := fun K a => ∑ i ∈ Finset.range (K - 1), (a i - 2);
    ∀ (K : ℕ) (x a : ℕ → ℕ), arc K x a →
      (E K a = 0 ↔ (∀ i : ℕ, i < K - 1 → x i % 8 ≠ 5)))):= by
  dsimp only
  intro K x a harc
  obtain ⟨hK, ⟨hodd, hstep⟩, hinj⟩ := harc
  constructor
  · intro hE i hi hx5
    have hmem : i ∈ Finset.range (K - 1) := Finset.mem_range.mpr hi
    have hle : a i - 2 ≤ ∑ j ∈ Finset.range (K - 1), (a j - 2) :=
      Finset.single_le_sum (f := fun j => a j - 2) (fun j _ => Nat.zero_le _) hmem
    have hsum : (∑ j ∈ Finset.range (K - 1), (a j - 2)) = 0 := hE
    rw [hsum] at hle
    have hai : a i ≤ 2 := by omega
    have hoi := hodd i (by omega)
    have hov := hodd (i + 1) (by omega)
    obtain ⟨hai_pos, heq⟩ := hstep i hi
    exact ne5_of_step_le_two hoi hov hai_pos heq hai hx5
  · intro hall
    apply Finset.sum_eq_zero
    intro i hi
    have hilt : i < K - 1 := Finset.mem_range.mp hi
    have hoi := hodd i (by omega)
    have hov := hodd (i + 1) (by omega)
    obtain ⟨hai_pos, heq⟩ := hstep i hilt
    have hle := step_le_two_of_ne5 hoi hov hai_pos heq (hall i hilt)
    omega
