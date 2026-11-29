import Mathlib

theorem Conjectures.Cuts.Task49b3e892f39f28b7db4f96d1 :
    have x1 : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => ArithmeticFunction.vonMangoldt x2 * ArithmeticFunction.vonMangoldt x3; have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => if Nat.Prime x3 ∧ Nat.Prime x4 then (0 : ℝ) else x2 x3 x4; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → (2 : ℕ) ≤ x7 → Nat.Prime x8 → (x8 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x7 → x7 ≤ (4 : ℕ) * (x8 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x14 ≤ x7, x1 x3 x14 (x8 ^ (2 : ℕ)) ≤ ↑x7 ^ ((1 : ℝ) + x4) / (2 : ℝ) := by
  intro x1 x2 x3 ε hε
  have fin : ∀ (H L Ψ s y Xr : ℝ), 0 ≤ H → 0 ≤ L → 0 ≤ Ψ → 0 ≤ s → 0 ≤ y → 0 ≤ Xr →
      s * s = Xr → H ≤ 4 * s → Ψ ≤ 2 * s * L → L ≤ 1 / 8 * y →
      H * (2 * L * Ψ) ≤ Xr * (y * y) / 2 := by
    intro H L Ψ s y Xr hH0 hL0 hΨ0 hs0 hy0 hX0 hss hH hΨ hL
    have e1 : H * (2 * L * Ψ) ≤ (4 * s) * (2 * L * (2 * s * L)) :=
      mul_le_mul hH (mul_le_mul_of_nonneg_left hΨ (by positivity)) (by positivity) (by positivity)
    have e2 : (4 * s) * (2 * L * (2 * s * L)) = 16 * Xr * L ^ 2 := by
      rw [← hss]
      ring
    have e3 : L ^ 2 ≤ (1 / 8 * y) ^ 2 := pow_le_pow_left₀ hL0 hL 2
    have e4 : 16 * Xr * L ^ 2 ≤ 16 * Xr * (1 / 8 * y) ^ 2 :=
      mul_le_mul_of_nonneg_left e3 (by positivity)
    have e5 : 0 ≤ Xr * (y * y) := by positivity
    nlinarith [e1, e2, e4, e5]
  have hlog := (isLittleO_log_rpow_atTop (half_pos hε)).bound (show (0 : ℝ) < 1 / 8 by norm_num)
  rw [Filter.eventually_atTop] at hlog
  obtain ⟨a, ha⟩ := hlog
  refine ⟨⌈a⌉₊ + 2, ?_⟩
  intro X q hXa hX2 hq hqlo hqhi N hN
  show (∑ h ∈ Finset.Icc 1 ((N - 1) / q ^ 2), ∑ m ∈ Finset.range (N - q ^ 2 * h),
      (if Nat.Prime m ∧ Nat.Prime (m + q ^ 2 * h) then (0 : ℝ)
        else ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (m + q ^ 2 * h)))
      ≤ (X : ℝ) ^ ((1 : ℝ) + ε) / 2
  have hX1 : 1 ≤ X := by omega
  have hXr1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hL0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXr1
  have hΛle : ∀ n : ℕ, n ≤ X → ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]
      simpa using hL0
    · calc ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hn)
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ,
      ∀ n, P n = if ¬ Nat.Prime n then ArithmeticFunction.vonMangoldt n else 0 :=
    ⟨fun n => if ¬ Nat.Prime n then ArithmeticFunction.vonMangoldt n else 0, fun _ => rfl⟩
  have hP0 : ∀ n, 0 ≤ P n := by
    intro n
    rw [hP]
    split_ifs
    · exact le_refl _
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hPnp : ∀ n, ¬ Nat.Prime n → P n = ArithmeticFunction.vonMangoldt n := by
    intro n hn
    rw [hP]
    simp [hn]
  have hPzero : P 0 = 0 := by
    rw [hPnp 0 Nat.not_prime_zero]
    simp
  have hpt : ∀ a b : ℕ, a ≤ X → b ≤ X →
      (if Nat.Prime a ∧ Nat.Prime b then (0 : ℝ)
        else ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b)
      ≤ P a * Real.log (X : ℝ) + Real.log (X : ℝ) * P b := by
    intro a b ha' hb'
    have hPa := hP0 a
    have hPb := hP0 b
    have hΛa0 : 0 ≤ ArithmeticFunction.vonMangoldt a := ArithmeticFunction.vonMangoldt_nonneg
    have hΛb0 : 0 ≤ ArithmeticFunction.vonMangoldt b := ArithmeticFunction.vonMangoldt_nonneg
    have hΛa := hΛle a ha'
    have hΛb := hΛle b hb'
    split_ifs with h
    · nlinarith [mul_nonneg hPa hL0, mul_nonneg hL0 hPb]
    · by_cases hpa : Nat.Prime a
      · have hpb : ¬ Nat.Prime b := fun hb'' => h ⟨hpa, hb''⟩
        rw [hPnp b hpb]
        nlinarith [mul_nonneg hPa hL0, mul_le_mul_of_nonneg_right hΛa hΛb0]
      · rw [hPnp a hpa]
        nlinarith [mul_nonneg hL0 hPb, mul_le_mul_of_nonneg_left hΛb hΛa0]
  have hsumP : ∀ t : ℕ, ∑ m ∈ Finset.range (N - t), P m ≤ ∑ n ∈ Finset.range N, P n := by
    intro t
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_range] at hm ⊢
      omega
    · intro n _ _
      exact hP0 n
  have hsumP' : ∀ t : ℕ,
      ∑ m ∈ Finset.range (N - t), P (m + t) ≤ ∑ n ∈ Finset.range N, P n := by
    intro t
    calc ∑ m ∈ Finset.range (N - t), P (m + t)
        = ∑ n ∈ (Finset.range (N - t)).image (fun m => m + t), P n := by
          rw [Finset.sum_image]
          intro u _ v _ huv
          exact Nat.add_right_cancel huv
      _ ≤ ∑ n ∈ Finset.range N, P n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [Finset.mem_image, Finset.mem_range] at hn ⊢
            obtain ⟨m, hm, rfl⟩ := hn
            omega
          · intro n _ _
            exact hP0 n
  have hinner : ∀ h : ℕ, ∑ m ∈ Finset.range (N - q ^ 2 * h),
      (if Nat.Prime m ∧ Nat.Prime (m + q ^ 2 * h) then (0 : ℝ)
        else ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (m + q ^ 2 * h))
      ≤ 2 * Real.log (X : ℝ) * ∑ n ∈ Finset.range N, P n := by
    intro h
    have h1 := hsumP (q ^ 2 * h)
    have h2 := hsumP' (q ^ 2 * h)
    calc ∑ m ∈ Finset.range (N - q ^ 2 * h),
          (if Nat.Prime m ∧ Nat.Prime (m + q ^ 2 * h) then (0 : ℝ)
            else ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (m + q ^ 2 * h))
        ≤ ∑ m ∈ Finset.range (N - q ^ 2 * h),
          (P m * Real.log (X : ℝ) + Real.log (X : ℝ) * P (m + q ^ 2 * h)) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm' : m < N - q ^ 2 * h := Finset.mem_range.mp hm
          exact hpt m (m + q ^ 2 * h) (by omega) (by omega)
      _ = (∑ m ∈ Finset.range (N - q ^ 2 * h), P m) * Real.log (X : ℝ)
          + Real.log (X : ℝ) * ∑ m ∈ Finset.range (N - q ^ 2 * h), P (m + q ^ 2 * h) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ ≤ 2 * Real.log (X : ℝ) * ∑ n ∈ Finset.range N, P n := by
          nlinarith [mul_le_mul_of_nonneg_right h1 hL0, mul_le_mul_of_nonneg_left h2 hL0]
  have houter : (∑ h ∈ Finset.Icc 1 ((N - 1) / q ^ 2), ∑ m ∈ Finset.range (N - q ^ 2 * h),
      (if Nat.Prime m ∧ Nat.Prime (m + q ^ 2 * h) then (0 : ℝ)
        else ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (m + q ^ 2 * h)))
      ≤ (((N - 1) / q ^ 2 : ℕ) : ℝ) * (2 * Real.log (X : ℝ) * ∑ n ∈ Finset.range N, P n) := by
    calc (∑ h ∈ Finset.Icc 1 ((N - 1) / q ^ 2), ∑ m ∈ Finset.range (N - q ^ 2 * h),
          (if Nat.Prime m ∧ Nat.Prime (m + q ^ 2 * h) then (0 : ℝ)
            else ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (m + q ^ 2 * h)))
        ≤ ∑ h ∈ Finset.Icc 1 ((N - 1) / q ^ 2),
          (2 * Real.log (X : ℝ) * ∑ n ∈ Finset.range N, P n) :=
          Finset.sum_le_sum (fun h _ => hinner h)
      _ = (((N - 1) / q ^ 2 : ℕ) : ℝ) * (2 * Real.log (X : ℝ) * ∑ n ∈ Finset.range N, P n) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
  have hH : (N - 1) / q ^ 2 ≤ 4 * q ^ 2 := by
    have hq2pos : 0 < q ^ 2 := pow_pos hq.pos 2
    have hle : N - 1 ≤ 4 * q ^ 2 * q ^ 2 := by
      calc N - 1 ≤ N := Nat.sub_le _ _
        _ ≤ X := hN
        _ ≤ 4 * (q ^ 2) ^ 2 := hqhi
        _ = 4 * q ^ 2 * q ^ 2 := by ring
    calc (N - 1) / q ^ 2 ≤ 4 * q ^ 2 * q ^ 2 / q ^ 2 := Nat.div_le_div_right hle
      _ = 4 * q ^ 2 := Nat.mul_div_cancel _ hq2pos
  have hHr : (((N - 1) / q ^ 2 : ℕ) : ℝ) ≤ 4 * Real.sqrt (X : ℝ) := by
    have h1 : (((N - 1) / q ^ 2 : ℕ) : ℝ) ≤ ((4 * q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hH
    have hsq : (((q ^ 2 : ℕ) : ℝ)) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hqlo
    have h2 : ((q ^ 2 : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
      calc ((q ^ 2 : ℕ) : ℝ) = Real.sqrt ((((q ^ 2 : ℕ) : ℝ)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hsq
    have h3 : ((4 * q ^ 2 : ℕ) : ℝ) = 4 * ((q ^ 2 : ℕ) : ℝ) := by push_cast; ring
    linarith
  have hΨ : ∑ n ∈ Finset.range N, P n ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    calc ∑ n ∈ Finset.range N, P n
        = ∑ n ∈ (Finset.range N).filter (fun n => n ≠ 0), P n := by
          symm
          apply Finset.sum_filter_of_ne
          intro n _ hn h0
          apply hn
          rw [h0]
          exact hPzero
      _ ≤ ∑ n ∈ Finset.Ioc 0 X, P n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hn ⊢
            omega
          · intro n _ _
            exact hP0 n
      _ = Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
          rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n _
          exact hP n
      _ ≤ |Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ)| := le_abs_self _
      _ ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
          Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hXr1
  have hΨ0 : 0 ≤ ∑ n ∈ Finset.range N, P n := Finset.sum_nonneg (fun n _ => hP0 n)
  have hXa' : a ≤ (X : ℝ) := by
    have h1 : (⌈a⌉₊ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : ⌈a⌉₊ ≤ X)
    exact (Nat.le_ceil a).trans h1
  have hy0 : 0 ≤ (X : ℝ) ^ (ε / 2) := Real.rpow_nonneg hXpos.le _
  have hy : Real.log (X : ℝ) ≤ 1 / 8 * (X : ℝ) ^ (ε / 2) := by
    have h := ha (X : ℝ) hXa'
    simp only [Real.norm_eq_abs] at h
    rwa [abs_of_nonneg hL0, abs_of_nonneg hy0] at h
  have hyy : (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) = (X : ℝ) ^ ε := by
    rw [← Real.rpow_add hXpos]
    congr 1
    ring
  have hX1e : (X : ℝ) ^ ((1 : ℝ) + ε) = (X : ℝ) * (X : ℝ) ^ ε := by
    rw [Real.rpow_add hXpos, Real.rpow_one]
  have hs0 : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have hss : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
  calc (∑ h ∈ Finset.Icc 1 ((N - 1) / q ^ 2), ∑ m ∈ Finset.range (N - q ^ 2 * h),
        (if Nat.Prime m ∧ Nat.Prime (m + q ^ 2 * h) then (0 : ℝ)
          else ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (m + q ^ 2 * h)))
      ≤ (((N - 1) / q ^ 2 : ℕ) : ℝ) * (2 * Real.log (X : ℝ) * ∑ n ∈ Finset.range N, P n) := houter
    _ ≤ (X : ℝ) * ((X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2)) / 2 :=
        fin _ _ _ _ _ _ (Nat.cast_nonneg _) hL0 hΨ0 hs0 hy0 hXpos.le hss hHr hΨ hy
    _ = (X : ℝ) ^ ((1 : ℝ) + ε) / 2 := by rw [hX1e, hyy]
