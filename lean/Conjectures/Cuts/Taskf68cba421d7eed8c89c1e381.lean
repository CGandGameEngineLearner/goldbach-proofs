import Mathlib

namespace Conjectures.Cuts.Taskf68cba421d7eed8c89c1e381_aux

noncomputable def A1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ)
noncomputable def A2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ)
noncomputable def A3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ A2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(A2 x3) / (↑x5 * ↑x3)}
noncomputable def A4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then A1 x5 else (0 : ℝ)
noncomputable def A5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => A1 x6 - A4 x5 x6
noncomputable def A6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ))
noncomputable def A7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (A6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(A6 x7)
noncomputable def A8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ A3 x8 ∧ (1 / 2 : ℝ) < A7 x8 x9}
noncomputable def A9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((A8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume
noncomputable def A10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11)
noncomputable def A11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ)

theorem key : ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 →
    ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (A6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13,
      if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x16 then
        (A10 x13 x16 (A5 x13) - ↑(x13 + (1 : ℕ) - x16) * A11 x16) * A9 x13 x16
      else (0 : ℝ)) ≤ ↑x13 / (36864 : ℝ) := by
  refine ⟨276480, ?_⟩
  intro n hn heven
  have hfloor : n / 2 + n / 4 + n / 4 ≥ n - 1 := by
    have e2 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd heven.two_dvd
    have e4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    omega
  have hA1 : A1 0 = 0 := by simp [A1]
  have hA4 : A4 n 0 = 0 := by simp [A4, hA1]
  have hA5 : A5 n 0 = 0 := by simp [A5, hA1, hA4]
  have hA10 : A10 n n (A5 n) = 0 := by simp [A10, hA5]
  have hA11 : |A11 n| ≤ 15 / 4 := by unfold A11; split_ifs <;> norm_num
  have hA9 : |A9 n n| ≤ 1 := by
    unfold A9
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun (x : ℝ) => (A8 n).indicator (fun (t : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑n * t)) x)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (C := (1 : ℝ))
      (fun x _ => by
        simp only [Real.norm_eq_abs]
        by_cases hx : x ∈ A8 n
        · simp [Set.indicator, hx]; exact Real.abs_cos_le_one _
        · simp [Set.indicator, hx])
    simpa using h
  have hterm : ∀ h ∈ Finset.Icc (A6 n ^ (2 : ℕ) + (1 : ℕ)) n, h ≠ n →
      (if n.sqrt < h ∧ n / 2 + n / 4 + n / 4 < h then
        (A10 n h (A5 n) - ↑(n + (1 : ℕ) - h) * A11 h) * A9 n h else (0 : ℝ)) = 0 := by
    intro h hh hne
    have hle : h ≤ n := (Finset.mem_Icc.mp hh).2
    have hno : ¬ (n / 2 + n / 4 + n / 4 < h) := by omega
    simp [hno]
  have hnR : (276480 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hmem : n ∈ Finset.Icc (A6 n ^ (2 : ℕ) + (1 : ℕ)) n
  · rw [Finset.sum_eq_single n (fun h hh hne => hterm h hh hne) (fun hnot => absurd hmem hnot)]
    by_cases hP : n.sqrt < n ∧ n / 2 + n / 4 + n / 4 < n
    · simp only [ite_eq_left hP]
      have hcast : ((n + (1 : ℕ) - n : ℕ) : ℝ) = 1 := by simp
      rw [hA10, hcast]
      have hmul : |A11 n * A9 n n| ≤ (15 / 4 : ℝ) * 1 := by
        rw [abs_mul]; exact mul_le_mul hA11 hA9 (abs_nonneg _) (by norm_num)
      have hneg : -(A11 n * A9 n n) ≤ |A11 n * A9 n n| := by
        rw [← abs_neg]; exact le_abs_self _
      have key2 : (2 : ℝ) * ((0 - 1 * A11 n) * A9 n n) ≤ 2 * ((15 / 4 : ℝ) * 1) := by
        have : (0 - 1 * A11 n) * A9 n n = -(A11 n * A9 n n) := by ring
        rw [this]; linarith
      linarith
    · simp only [ite_eq_right hP]
      simp only [mul_zero]
      have : (0 : ℝ) ≤ (n : ℝ) / 36864 := by positivity
      linarith
  · rw [Finset.sum_eq_zero (fun h hh => hterm h hh (fun he => by subst he; exact hmem hh))]
    simp only [mul_zero]
    have : (0 : ℝ) ≤ (n : ℝ) / 36864 := by positivity
    linarith


end Conjectures.Cuts.Taskf68cba421d7eed8c89c1e381_aux

theorem Conjectures.Cuts.Taskf68cba421d7eed8c89c1e381 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (36864 : ℝ) :=
  Conjectures.Cuts.Taskf68cba421d7eed8c89c1e381_aux.key
