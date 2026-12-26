import Mathlib

theorem Conjectures.Goldbach.RedAllMomentsSpike : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  exact ∃ f : ℕ → ℝ, (∀ n, f n = 0 ∨ f n = -1) ∧ (∀ b : ℕ, ∃ n > b, Even n ∧ f n = -1) ∧
    ∀ k a : ℕ, 0 < k → Ev fun n => (∑ m ∈ (Finset.Ioc n (2*n)).filter Even, |f m|^k) * (Real.log n)^a ≤ (n:ℝ)) := by
  classical
  let f : ℕ → ℝ := fun n => if n = 2 ^ Nat.log 2 n then -1 else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n
    dsimp [f]
    split_ifs <;> simp
  · intro b
    refine ⟨2 ^ (b + 1), ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le (Nat.lt_succ_self b) (le_of_lt Nat.lt_two_pow_self)
    · exact ⟨2 ^ b, by ring⟩
    · dsimp [f]
      have hlog : Nat.log 2 (2 ^ (b + 1)) = b + 1 := Nat.log_pow (by norm_num) (b + 1)
      simp [hlog]
  · intro k a hk
    refine ⟨max 40003 ((a + 1) ^ (a * (a + 1))), le_max_left _ _, ?_⟩
    intro n hn _heven
    have hsum_le : ∑ m ∈ (Finset.Ioc n (2 * n)).filter Even, |f m| ^ k ≤ 1 := by
      have hterm : ∀ m, |f m| ^ k = if m = 2 ^ Nat.log 2 m then (1 : ℝ) else 0 := by
        intro m
        dsimp [f]
        split_ifs <;> simp [hk.ne']
      simp_rw [hterm]
      rw [Finset.sum_boole]
      have hcard : (((Finset.Ioc n (2 * n)).filter Even).filter fun m => m = 2 ^ Nat.log 2 m).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro m₁ hm₁ m₂ hm₂
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hm₁ hm₂
        obtain ⟨⟨⟨hn₁, hle₁⟩, _⟩, heq₁⟩ := hm₁
        obtain ⟨⟨⟨hn₂, hle₂⟩, _⟩, heq₂⟩ := hm₂
        have h1 : m₁ = 2 ^ Nat.log 2 m₁ := heq₁
        have h2 : m₂ = 2 ^ Nat.log 2 m₂ := heq₂
        by_contra hne
        have hlog_ne : Nat.log 2 m₁ ≠ Nat.log 2 m₂ := fun h => hne (by rw [h1, h2, h])
        rcases lt_or_gt_of_ne hlog_ne with hlt | hgt
        · have : 2 * m₁ ≤ m₂ := by
            rw [h1, h2]
            calc 2 * 2 ^ Nat.log 2 m₁ = 2 ^ (Nat.log 2 m₁ + 1) := by ring
              _ ≤ 2 ^ Nat.log 2 m₂ := Nat.pow_le_pow_right (by norm_num) hlt
          omega
        · have : 2 * m₂ ≤ m₁ := by
            rw [h1, h2]
            calc 2 * 2 ^ Nat.log 2 m₂ = 2 ^ (Nat.log 2 m₂ + 1) := by ring
              _ ≤ 2 ^ Nat.log 2 m₁ := Nat.pow_le_pow_right (by norm_num) hgt
          omega
      exact_mod_cast hcard
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := le_trans (by norm_num) (le_trans (le_max_left _ _) hn)
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) hn_ge1
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hlog_pow_le : (Real.log (n : ℝ)) ^ a ≤ (n : ℝ) := by
      have ha1_pos : (0 : ℝ) < (a + 1 : ℝ) := by positivity
      have hlog_le : Real.log (n : ℝ) ≤ (a + 1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ)) := by
        have hr_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
        have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ))) ≤ (n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ)) :=
          le_trans (Real.log_le_sub_one_of_pos hr_pos) (by linarith)
        rw [Real.log_rpow hn_pos] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 ha1_pos.le
        have hcancel : (a + 1 : ℝ) * ((1 : ℝ) / (a + 1 : ℝ) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
          field_simp [ha1_pos.ne']
        linarith
      have hpow1 : (Real.log (n : ℝ)) ^ a ≤ (a + 1 : ℝ) ^ a * (n : ℝ) ^ ((a : ℝ) / (a + 1 : ℝ)) := by
        calc (Real.log (n : ℝ)) ^ a
            ≤ ((a + 1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ))) ^ a :=
              pow_le_pow_left₀ hlog_nonneg hlog_le a
          _ = (a + 1 : ℝ) ^ a * ((n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ))) ^ a := mul_pow _ _ _
          _ = (a + 1 : ℝ) ^ a * (n : ℝ) ^ ((a : ℝ) / (a + 1 : ℝ)) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
              congr 2; ring
      have hbase_le : (a + 1 : ℝ) ^ a ≤ (n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ)) := by
        have hnat : (a + 1) ^ (a * (a + 1)) ≤ n := le_trans (le_max_right _ _) hn
        have hreal : ((a + 1 : ℝ) ^ a) ^ (a + 1) ≤ (n : ℝ) := by
          rw [← pow_mul]
          exact_mod_cast hnat
        have hpow_eq : ((n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ))) ^ (a + 1) = (n : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
          have : (1 : ℝ) / (a + 1 : ℝ) * ((a + 1 : ℕ) : ℝ) = 1 := by
            push_cast
            field_simp [ha1_pos.ne']
          rw [this, Real.rpow_one]
        by_contra hlt
        have hlt' : (n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ)) < (a + 1 : ℝ) ^ a := not_le.mp hlt
        have : ((n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ))) ^ (a + 1) < ((a + 1 : ℝ) ^ a) ^ (a + 1) :=
          pow_lt_pow_left₀ hlt' (Real.rpow_nonneg hn_pos.le _) (Nat.succ_ne_zero a)
        linarith
      calc (Real.log (n : ℝ)) ^ a
          ≤ (a + 1 : ℝ) ^ a * (n : ℝ) ^ ((a : ℝ) / (a + 1 : ℝ)) := hpow1
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / (a + 1 : ℝ)) * (n : ℝ) ^ ((a : ℝ) / (a + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hbase_le (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]
            have : (1 : ℝ) / (a + 1 : ℝ) + (a : ℝ) / (a + 1 : ℝ) = 1 := by
              field_simp [ha1_pos.ne']
              ring
            rw [this, Real.rpow_one]
    calc (∑ m ∈ (Finset.Ioc n (2 * n)).filter Even, |f m| ^ k) * (Real.log (n : ℝ)) ^ a
        ≤ 1 * (Real.log (n : ℝ)) ^ a :=
          mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hlog_nonneg a)
      _ = (Real.log (n : ℝ)) ^ a := one_mul _
      _ ≤ (n : ℝ) := hlog_pow_le
