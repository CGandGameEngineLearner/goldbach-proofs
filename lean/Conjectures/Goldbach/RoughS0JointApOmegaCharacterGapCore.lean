import Mathlib

theorem Conjectures.Goldbach.RoughS0JointApOmegaCharacterGapCore : (by
  classical
  exact
    (∀ (S : Finset ℕ) (m : ℕ → ℕ) (j : ℕ → ℤ) (a0 : ℕ),
      a0 ∈ S → (∀ a ∈ S, 2 ≤ m a) → ¬ ((m a0 : ℤ) ∣ j a0) →
      (1 / (S.card : ℝ)) * (∑ a ∈ S, Real.cos (2 * Real.pi * (j a : ℝ) / (m a : ℝ))) ≤
        1 - (1 / (S.card : ℝ)) * (1 - Real.cos (2 * Real.pi / (m a0 : ℝ))) ∧
      (1 - (1 / (S.card : ℝ)) * (1 - Real.cos (2 * Real.pi / (m a0 : ℝ)))) < 1) ∧
    (∀ (o1 o3 r1 r3 : ℕ),
      (1 / 4 : ℝ) * ∑ j1 ∈ ({0, 1} : Finset ℕ), ∑ j3 ∈ ({0, 1} : Finset ℕ),
        ((-1 : ℝ) ^ (j1 * (o1 + r1)) * (-1 : ℝ) ^ (j3 * (o3 + r3))) =
      if (o1 % 2 = r1 % 2 ∧ o3 % 2 = r3 % 2) then (1 : ℝ) else 0) ∧
    (∀ (j1 j3 : ℕ), j1 ∈ ({0, 1} : Finset ℕ) → j3 ∈ ({0, 1} : Finset ℕ) →
      (j1 ≠ 0 ∨ j3 ≠ 0) → (((-1 : ℝ) ^ j1 + (-1 : ℝ) ^ j3) / 2) ≤ 0)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro S m j a0 ha0 hm hdvd
    have hm0_nat : 2 ≤ m a0 := hm a0 ha0
    have hm0_pos : (0 : ℝ) < (m a0 : ℝ) := by exact_mod_cast (by omega : 0 < m a0)
    have hm0_ge2 : (2 : ℝ) ≤ (m a0 : ℝ) := by exact_mod_cast hm0_nat
    have hcard_pos_nat : 0 < S.card := Finset.card_pos.mpr ⟨a0, ha0⟩
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hcard_pos_nat
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hbase_pos : 0 < 2 * Real.pi / (m a0 : ℝ) := by positivity
    have hbase_le_pi : 2 * Real.pi / (m a0 : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hm0_pos]
      nlinarith
    have hcos_lt_one : Real.cos (2 * Real.pi / (m a0 : ℝ)) < 1 := by
      have h := Real.strictAntiOn_cos
        (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by constructor <;> linarith)
        (show 2 * Real.pi / (m a0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨hbase_pos.le, hbase_le_pi⟩)
        hbase_pos
      simpa using h
    constructor
    · -- Bound cos(2π j(a0) / m(a0)) ≤ cos(2π / m(a0))
      have hm0_zpos : (0 : ℤ) < (m a0 : ℤ) := by omega
      let q : ℤ := j a0 / (m a0 : ℤ)
      let r : ℤ := j a0 % (m a0 : ℤ)
      have hqr : j a0 = (m a0 : ℤ) * q + r := (Int.mul_ediv_add_emod (j a0) (m a0 : ℤ)).symm
      have hr_nn : 0 ≤ r := Int.emod_nonneg (j a0) (ne_of_gt hm0_zpos)
      have hr_lt : r < (m a0 : ℤ) := Int.emod_lt_of_pos (j a0) hm0_zpos
      have hr_ne : r ≠ 0 := fun h => hdvd (Int.dvd_of_emod_eq_zero h)
      have hr_ge1 : 1 ≤ r := by omega
      have harg : 2 * Real.pi * (j a0 : ℝ) / (m a0 : ℝ) =
          2 * Real.pi * (r : ℝ) / (m a0 : ℝ) + (q : ℝ) * (2 * Real.pi) := by
        have hm0_ne : (m a0 : ℝ) ≠ 0 := ne_of_gt hm0_pos
        have hqrR : (j a0 : ℝ) = (m a0 : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr
        rw [hqrR]
        field_simp [hm0_ne]
        ring
      have hcos_eq : Real.cos (2 * Real.pi * (j a0 : ℝ) / (m a0 : ℝ)) =
          Real.cos (2 * Real.pi * (r : ℝ) / (m a0 : ℝ)) := by
        rw [harg, Real.cos_add_int_mul_two_pi]
      have hcos_le : Real.cos (2 * Real.pi * (j a0 : ℝ) / (m a0 : ℝ)) ≤
          Real.cos (2 * Real.pi / (m a0 : ℝ)) := by
        rw [hcos_eq]
        by_cases hhalf : 2 * r ≤ (m a0 : ℤ)
        · have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
          have hhalfR : 2 * (r : ℝ) ≤ (m a0 : ℝ) := by exact_mod_cast hhalf
          have hlo : 2 * Real.pi / (m a0 : ℝ) ≤ 2 * Real.pi * (r : ℝ) / (m a0 : ℝ) := by
            apply div_le_div_of_nonneg_right _ hm0_pos.le
            nlinarith
          have hhi : 2 * Real.pi * (r : ℝ) / (m a0 : ℝ) ≤ Real.pi := by
            rw [div_le_iff₀ hm0_pos]
            nlinarith
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨hbase_pos.le, hbase_le_pi⟩ ⟨by linarith, hhi⟩ hlo
        · let r' : ℤ := (m a0 : ℤ) - r
          have hr'1 : 1 ≤ r' := by omega
          have hr'half : 2 * r' ≤ (m a0 : ℤ) := by omega
          have hr'1R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
          have hr'halfR : 2 * (r' : ℝ) ≤ (m a0 : ℝ) := by exact_mod_cast hr'half
          have hsub : 2 * Real.pi * (r : ℝ) / (m a0 : ℝ) =
              2 * Real.pi - 2 * Real.pi * (r' : ℝ) / (m a0 : ℝ) := by
            have hm0_ne : (m a0 : ℝ) ≠ 0 := ne_of_gt hm0_pos
            have hr'R : (r' : ℝ) = (m a0 : ℝ) - (r : ℝ) := by exact_mod_cast (rfl : r' = (m a0 : ℤ) - r)
            rw [hr'R]
            field_simp [hm0_ne]
            ring
          rw [hsub, Real.cos_two_pi_sub]
          have hlo : 2 * Real.pi / (m a0 : ℝ) ≤ 2 * Real.pi * (r' : ℝ) / (m a0 : ℝ) := by
            apply div_le_div_of_nonneg_right _ hm0_pos.le
            nlinarith
          have hhi : 2 * Real.pi * (r' : ℝ) / (m a0 : ℝ) ≤ Real.pi := by
            rw [div_le_iff₀ hm0_pos]
            nlinarith
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨hbase_pos.le, hbase_le_pi⟩ ⟨by linarith, hhi⟩ hlo
      have hsum_split :
          ∑ a ∈ S, Real.cos (2 * Real.pi * (j a : ℝ) / (m a : ℝ)) =
            Real.cos (2 * Real.pi * (j a0 : ℝ) / (m a0 : ℝ)) +
            ∑ a ∈ S.erase a0, Real.cos (2 * Real.pi * (j a : ℝ) / (m a : ℝ)) :=
        (Finset.add_sum_erase S _ ha0).symm
      have herase_le :
          ∑ a ∈ S.erase a0, Real.cos (2 * Real.pi * (j a : ℝ) / (m a : ℝ)) ≤
            (S.card : ℝ) - 1 := by
        calc
          ∑ a ∈ S.erase a0, Real.cos (2 * Real.pi * (j a : ℝ) / (m a : ℝ))
              ≤ ∑ _a ∈ S.erase a0, (1 : ℝ) := Finset.sum_le_sum (fun a _ => Real.cos_le_one _)
          _ = ((S.erase a0).card : ℝ) := by simp
          _ = (S.card : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem ha0]
            exact Nat.cast_pred hcard_pos_nat
      have hsum_le :
          ∑ a ∈ S, Real.cos (2 * Real.pi * (j a : ℝ) / (m a : ℝ)) ≤
            (S.card : ℝ) - (1 - Real.cos (2 * Real.pi / (m a0 : ℝ))) := by
        rw [hsum_split]
        linarith
      have hinv_pos : 0 < 1 / (S.card : ℝ) := one_div_pos.mpr hcard_pos
      have hmul := mul_le_mul_of_nonneg_left hsum_le hinv_pos.le
      have hne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
      calc
        (1 / (S.card : ℝ)) * (∑ a ∈ S, Real.cos (2 * Real.pi * (j a : ℝ) / (m a : ℝ)))
            ≤ (1 / (S.card : ℝ)) * ((S.card : ℝ) - (1 - Real.cos (2 * Real.pi / (m a0 : ℝ)))) := hmul
        _ = 1 - (1 / (S.card : ℝ)) * (1 - Real.cos (2 * Real.pi / (m a0 : ℝ))) := by
            field_simp [hne]
    · have hinv_pos : 0 < 1 / (S.card : ℝ) := one_div_pos.mpr hcard_pos
      have hdiff_pos : 0 < 1 - Real.cos (2 * Real.pi / (m a0 : ℝ)) := by linarith
      nlinarith
  · intro o1 o3 r1 r3
    have hpow : ∀ a b : ℕ, (-1 : ℝ) ^ (a + b) = if a % 2 = b % 2 then (1 : ℝ) else -1 := by
      intro a b
      rw [neg_one_pow_eq_pow_mod_two]
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [Nat.add_mod, ha, hb]
    simp [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), hpow]
    by_cases h1 : o1 % 2 = r1 % 2 <;> by_cases h3 : o3 % 2 = r3 % 2 <;>
      simp [h1, h3] <;> norm_num
  · intro j1 j3 hj1 hj3 hne
    simp at hj1 hj3
    rcases hj1 with rfl | rfl <;> rcases hj3 with rfl | rfl <;> simp at hne ⊢ <;> norm_num
