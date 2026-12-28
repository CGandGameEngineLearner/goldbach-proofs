import Mathlib
theorem EBIndicatorMul : ∀ (L : Finset ℕ) (Y c : ℕ), (∑ ℓ ∈ L, c * (if ℓ ≤ Y then 1 else 0)) = c * (L.filter (fun ℓ => ℓ ≤ Y)).card := by
  intro L Y c
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  simp [Finset.sum_const, mul_comm]
theorem EBRationalEight : ∀ (L : Finset ℕ) (B m Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 k0 k1 k2 k3 k4 k5 k6 k7 k8 C1 C2 C3 C4 C5 C6 C7 C8 : ℕ), (∏ ℓ ∈ L, ℓ) ≤ 3 ^ B → (∀ ℓ ∈ L, 43 ≤ ℓ) → Y1 ≤ Y2 → Y2 ≤ Y3 → Y3 ≤ Y4 → Y4 ≤ Y5 → Y5 ≤ Y6 → Y6 ≤ Y7 → Y7 ≤ Y8 → k0 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → k4 ≤ k5 → k5 ≤ k6 → k6 ≤ k7 → k7 ≤ k8 → 3 ^ k0 ≤ 43 ^ m → 3 ^ k1 ≤ (Y1 + 1) ^ m → 3 ^ k2 ≤ (Y2 + 1) ^ m → 3 ^ k3 ≤ (Y3 + 1) ^ m → 3 ^ k4 ≤ (Y4 + 1) ^ m → 3 ^ k5 ≤ (Y5 + 1) ^ m → 3 ^ k6 ≤ (Y6 + 1) ^ m → 3 ^ k7 ≤ (Y7 + 1) ^ m → 3 ^ k8 ≤ (Y8 + 1) ^ m → (L.filter (fun ℓ => ℓ ≤ Y1)).card ≤ C1 → (L.filter (fun ℓ => ℓ ≤ Y2)).card ≤ C2 → (L.filter (fun ℓ => ℓ ≤ Y3)).card ≤ C3 → (L.filter (fun ℓ => ℓ ≤ Y4)).card ≤ C4 → (L.filter (fun ℓ => ℓ ≤ Y5)).card ≤ C5 → (L.filter (fun ℓ => ℓ ≤ Y6)).card ≤ C6 → (L.filter (fun ℓ => ℓ ≤ Y7)).card ≤ C7 → (L.filter (fun ℓ => ℓ ≤ Y8)).card ≤ C8 → (∑ ℓ ∈ L, if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8) ≤ m * B ∧ k8 * L.card ≤ m * B + (k1 - k0) * C1 + (k2 - k1) * C2 + (k3 - k2) * C3 + (k4 - k3) * C4 + (k5 - k4) * C5 + (k6 - k5) * C6 + (k7 - k6) * C7 + (k8 - k7) * C8 := by
  intro L B m Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 k0 k1 k2 k3 k4 k5 k6 k7 k8 C1 C2 C3 C4 C5 C6 C7 C8 hprod_le h43 hY12 hY23 hY34 hY45 hY56 hY67 hY78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8
  set w : ℕ → ℕ := fun ℓ => if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8 with hwdef
  have hw_le : ∀ ℓ : ℕ, w ℓ ≤ k8 := by
    intro ℓ
    show (if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8) ≤ k8
    split_ifs <;> omega
  have hw_pow : ∀ ℓ ∈ L, 3 ^ (w ℓ) ≤ ℓ ^ m := by
    intro ℓ hℓ
    have h43ℓ : 43 ≤ ℓ := h43 ℓ hℓ
    show 3 ^ (if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8) ≤ ℓ ^ m
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    · exact le_trans hp0 (Nat.pow_le_pow_left h43ℓ m)
    · exact le_trans hp1 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp2 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp3 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp4 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp5 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp6 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp7 (Nat.pow_le_pow_left (by omega) m)
    · exact le_trans hp8 (Nat.pow_le_pow_left (by omega) m)
  have hw_deficit : ∀ ℓ : ℕ, k8 - w ℓ ≤ (k1 - k0) * (if ℓ ≤ Y1 then 1 else 0) + (k2 - k1) * (if ℓ ≤ Y2 then 1 else 0) + (k3 - k2) * (if ℓ ≤ Y3 then 1 else 0) + (k4 - k3) * (if ℓ ≤ Y4 then 1 else 0) + (k5 - k4) * (if ℓ ≤ Y5 then 1 else 0) + (k6 - k5) * (if ℓ ≤ Y6 then 1 else 0) + (k7 - k6) * (if ℓ ≤ Y7 then 1 else 0) + (k8 - k7) * (if ℓ ≤ Y8 then 1 else 0) := by
    intro ℓ
    show k8 - (if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8) ≤ (k1 - k0) * (if ℓ ≤ Y1 then 1 else 0) + (k2 - k1) * (if ℓ ≤ Y2 then 1 else 0) + (k3 - k2) * (if ℓ ≤ Y3 then 1 else 0) + (k4 - k3) * (if ℓ ≤ Y4 then 1 else 0) + (k5 - k4) * (if ℓ ≤ Y5 then 1 else 0) + (k6 - k5) * (if ℓ ≤ Y6 then 1 else 0) + (k7 - k6) * (if ℓ ≤ Y7 then 1 else 0) + (k8 - k7) * (if ℓ ≤ Y8 then 1 else 0)
    by_cases h1 : ℓ ≤ Y1
    · simp [show ℓ ≤ Y1 from by omega, show ℓ ≤ Y2 from by omega, show ℓ ≤ Y3 from by omega, show ℓ ≤ Y4 from by omega, show ℓ ≤ Y5 from by omega, show ℓ ≤ Y6 from by omega, show ℓ ≤ Y7 from by omega, show ℓ ≤ Y8 from by omega] <;> omega
    ·
      by_cases h2 : ℓ ≤ Y2
      · simp [h1, show ℓ ≤ Y2 from by omega, show ℓ ≤ Y3 from by omega, show ℓ ≤ Y4 from by omega, show ℓ ≤ Y5 from by omega, show ℓ ≤ Y6 from by omega, show ℓ ≤ Y7 from by omega, show ℓ ≤ Y8 from by omega] <;> omega
      ·
        by_cases h3 : ℓ ≤ Y3
        · simp [h1, h2, show ℓ ≤ Y3 from by omega, show ℓ ≤ Y4 from by omega, show ℓ ≤ Y5 from by omega, show ℓ ≤ Y6 from by omega, show ℓ ≤ Y7 from by omega, show ℓ ≤ Y8 from by omega] <;> omega
        ·
          by_cases h4 : ℓ ≤ Y4
          · simp [h1, h2, h3, show ℓ ≤ Y4 from by omega, show ℓ ≤ Y5 from by omega, show ℓ ≤ Y6 from by omega, show ℓ ≤ Y7 from by omega, show ℓ ≤ Y8 from by omega] <;> omega
          ·
            by_cases h5 : ℓ ≤ Y5
            · simp [h1, h2, h3, h4, show ℓ ≤ Y5 from by omega, show ℓ ≤ Y6 from by omega, show ℓ ≤ Y7 from by omega, show ℓ ≤ Y8 from by omega] <;> omega
            ·
              by_cases h6 : ℓ ≤ Y6
              · simp [h1, h2, h3, h4, h5, show ℓ ≤ Y6 from by omega, show ℓ ≤ Y7 from by omega, show ℓ ≤ Y8 from by omega] <;> omega
              ·
                by_cases h7 : ℓ ≤ Y7
                · simp [h1, h2, h3, h4, h5, h6, show ℓ ≤ Y7 from by omega, show ℓ ≤ Y8 from by omega] <;> omega
                ·
                  by_cases h8 : ℓ ≤ Y8
                  · simp [h1, h2, h3, h4, h5, h6, h7, show ℓ ≤ Y8 from by omega] <;> omega
                  · simp [h1, h2, h3, h4, h5, h6, h7, h8] <;> omega
  have hprod_pow : 3 ^ (∑ ℓ ∈ L, w ℓ) ≤ 3 ^ (m * B) := by
    calc 3 ^ (∑ ℓ ∈ L, w ℓ) = ∏ ℓ ∈ L, 3 ^ (w ℓ) := (Finset.prod_pow_eq_pow_sum L w 3).symm
      _ ≤ ∏ ℓ ∈ L, ℓ ^ m := Finset.prod_le_prod' (fun ℓ hℓ => hw_pow ℓ hℓ)
      _ = (∏ ℓ ∈ L, ℓ) ^ m := Finset.prod_pow L m (fun ℓ => ℓ)
      _ ≤ (3 ^ B) ^ m := Nat.pow_le_pow_left hprod_le m
      _ = 3 ^ (m * B) := by rw [← pow_mul, mul_comm]
  have hweighted : (∑ ℓ ∈ L, w ℓ) ≤ m * B := by
    by_contra hcon
    push_neg at hcon
    have hge : 3 ^ (m * B + 1) ≤ 3 ^ (∑ ℓ ∈ L, w ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3pow : 3 ^ (m * B + 1) = 3 * 3 ^ (m * B) := by
      rw [pow_succ]
      ring
    have hpos : 1 ≤ 3 ^ (m * B) := Nat.one_le_pow (m * B) 3 (by norm_num)
    omega
  have hcard_eq : k8 * L.card = (∑ ℓ ∈ L, w ℓ) + ∑ ℓ ∈ L, (k8 - w ℓ) := by
    have hsum : (∑ ℓ ∈ L, (w ℓ + (k8 - w ℓ))) = ∑ ℓ ∈ L, k8 := Finset.sum_congr rfl (fun ℓ _ => by have h := hw_le ℓ; omega)
    rw [← Finset.sum_add_distrib, hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdef_sum : (∑ ℓ ∈ L, (k8 - w ℓ)) ≤ (k1 - k0) * C1 + (k2 - k1) * C2 + (k3 - k2) * C3 + (k4 - k3) * C4 + (k5 - k4) * C5 + (k6 - k5) * C6 + (k7 - k6) * C7 + (k8 - k7) * C8 := by
    calc (∑ ℓ ∈ L, (k8 - w ℓ)) ≤ ∑ ℓ ∈ L, ((k1 - k0) * (if ℓ ≤ Y1 then 1 else 0) + (k2 - k1) * (if ℓ ≤ Y2 then 1 else 0) + (k3 - k2) * (if ℓ ≤ Y3 then 1 else 0) + (k4 - k3) * (if ℓ ≤ Y4 then 1 else 0) + (k5 - k4) * (if ℓ ≤ Y5 then 1 else 0) + (k6 - k5) * (if ℓ ≤ Y6 then 1 else 0) + (k7 - k6) * (if ℓ ≤ Y7 then 1 else 0) + (k8 - k7) * (if ℓ ≤ Y8 then 1 else 0)) := Finset.sum_le_sum (fun ℓ _ => hw_deficit ℓ)
      _ = (∑ ℓ ∈ L, (k1 - k0) * (if ℓ ≤ Y1 then 1 else 0)) + (∑ ℓ ∈ L, (k2 - k1) * (if ℓ ≤ Y2 then 1 else 0)) + (∑ ℓ ∈ L, (k3 - k2) * (if ℓ ≤ Y3 then 1 else 0)) + (∑ ℓ ∈ L, (k4 - k3) * (if ℓ ≤ Y4 then 1 else 0)) + (∑ ℓ ∈ L, (k5 - k4) * (if ℓ ≤ Y5 then 1 else 0)) + (∑ ℓ ∈ L, (k6 - k5) * (if ℓ ≤ Y6 then 1 else 0)) + (∑ ℓ ∈ L, (k7 - k6) * (if ℓ ≤ Y7 then 1 else 0)) + (∑ ℓ ∈ L, (k8 - k7) * (if ℓ ≤ Y8 then 1 else 0)) := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (k1 - k0) * (L.filter (fun ℓ => ℓ ≤ Y1)).card + (k2 - k1) * (L.filter (fun ℓ => ℓ ≤ Y2)).card + (k3 - k2) * (L.filter (fun ℓ => ℓ ≤ Y3)).card + (k4 - k3) * (L.filter (fun ℓ => ℓ ≤ Y4)).card + (k5 - k4) * (L.filter (fun ℓ => ℓ ≤ Y5)).card + (k6 - k5) * (L.filter (fun ℓ => ℓ ≤ Y6)).card + (k7 - k6) * (L.filter (fun ℓ => ℓ ≤ Y7)).card + (k8 - k7) * (L.filter (fun ℓ => ℓ ≤ Y8)).card := by rw [EBIndicatorMul L Y1 (k1 - k0), EBIndicatorMul L Y2 (k2 - k1), EBIndicatorMul L Y3 (k3 - k2), EBIndicatorMul L Y4 (k4 - k3), EBIndicatorMul L Y5 (k5 - k4), EBIndicatorMul L Y6 (k6 - k5), EBIndicatorMul L Y7 (k7 - k6), EBIndicatorMul L Y8 (k8 - k7)]
      _ ≤ (k1 - k0) * C1 + (k2 - k1) * C2 + (k3 - k2) * C3 + (k4 - k3) * C4 + (k5 - k4) * C5 + (k6 - k5) * C6 + (k7 - k6) * C7 + (k8 - k7) * C8 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (k1 - k0) hC1) (Nat.mul_le_mul_left (k2 - k1) hC2)) (Nat.mul_le_mul_left (k3 - k2) hC3)) (Nat.mul_le_mul_left (k4 - k3) hC4)) (Nat.mul_le_mul_left (k5 - k4) hC5)) (Nat.mul_le_mul_left (k6 - k5) hC6)) (Nat.mul_le_mul_left (k7 - k6) hC7)) (Nat.mul_le_mul_left (k8 - k7) hC8)
  exact ⟨hweighted, by omega⟩
theorem Conjectures.ArxivProblems.EvenBandBlockingSetMultiscaleEightRationalTradeoffBound : (∀ t B : ℕ, ∀ L : Finset ℕ, 0 < t → 2 ^ (6 * t) ≤ 2 * 3 ^ (B + 1) + 1 → L = (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1) → (∀ ℓ ∈ L, 43 ≤ ℓ) → (∏ ℓ ∈ L, ℓ) ≤ 3 ^ B ∧ ∀ m Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 k0 k1 k2 k3 k4 k5 k6 k7 k8 C1 C2 C3 C4 C5 C6 C7 C8 : ℕ, Y1 ≤ Y2 → Y2 ≤ Y3 → Y3 ≤ Y4 → Y4 ≤ Y5 → Y5 ≤ Y6 → Y6 ≤ Y7 → Y7 ≤ Y8 → k0 ≤ k1 → k1 ≤ k2 → k2 ≤ k3 → k3 ≤ k4 → k4 ≤ k5 → k5 ≤ k6 → k6 ≤ k7 → k7 ≤ k8 → 3 ^ k0 ≤ 43 ^ m → 3 ^ k1 ≤ (Y1 + 1) ^ m → 3 ^ k2 ≤ (Y2 + 1) ^ m → 3 ^ k3 ≤ (Y3 + 1) ^ m → 3 ^ k4 ≤ (Y4 + 1) ^ m → 3 ^ k5 ≤ (Y5 + 1) ^ m → 3 ^ k6 ≤ (Y6 + 1) ^ m → 3 ^ k7 ≤ (Y7 + 1) ^ m → 3 ^ k8 ≤ (Y8 + 1) ^ m → (L.filter (fun ℓ => ℓ ≤ Y1)).card ≤ C1 → (L.filter (fun ℓ => ℓ ≤ Y2)).card ≤ C2 → (L.filter (fun ℓ => ℓ ≤ Y3)).card ≤ C3 → (L.filter (fun ℓ => ℓ ≤ Y4)).card ≤ C4 → (L.filter (fun ℓ => ℓ ≤ Y5)).card ≤ C5 → (L.filter (fun ℓ => ℓ ≤ Y6)).card ≤ C6 → (L.filter (fun ℓ => ℓ ≤ Y7)).card ≤ C7 → (L.filter (fun ℓ => ℓ ≤ Y8)).card ≤ C8 → (∑ ℓ ∈ L, if ℓ ≤ Y1 then k0 else if ℓ ≤ Y2 then k1 else if ℓ ≤ Y3 then k2 else if ℓ ≤ Y4 then k3 else if ℓ ≤ Y5 then k4 else if ℓ ≤ Y6 then k5 else if ℓ ≤ Y7 then k6 else if ℓ ≤ Y8 then k7 else k8) ≤ m * B ∧ k8 * L.card ≤ m * B + (k1 - k0) * C1 + (k2 - k1) * C2 + (k3 - k2) * C3 + (k4 - k3) * C4 + (k5 - k4) * C5 + (k6 - k5) * C6 + (k7 - k6) * C7 + (k8 - k7) * C8) := by
  intro t B L ht hmax hL h43
  have hmem : ∀ ℓ ∈ L, Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ∣ 2 ^ (6 * t - 1) + 1 := by
    intro ℓ hℓ
    rw [hL] at hℓ
    have h := Finset.mem_filter.mp hℓ
    have hdvd := (Nat.mem_divisors.mp h.1).1
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, hdvd⟩
  have hprod_dvd : (∏ ℓ ∈ L, ℓ) ∣ 2 ^ (6 * t - 1) + 1 := Finset.prod_primes_dvd (2 ^ (6 * t - 1) + 1) (fun ℓ hℓ => (hmem ℓ hℓ).1.prime) (fun ℓ hℓ => (hmem ℓ hℓ).2.2.2)
  have hNle : 2 ^ (6 * t - 1) + 1 ≤ 3 ^ (B + 1) + 1 := by
    have h2 : 2 ^ (6 * t - 1) * 2 = 2 ^ (6 * t) := by
      rw [← pow_succ]
      congr 1
      omega
    omega
  have h3dvd : 3 ∣ 2 ^ (6 * t - 1) + 1 := by
    have hexp : 6 * t - 1 = 2 * (3 * t - 1) + 1 := by omega
    have hpow : 2 ^ (6 * t - 1) = 2 * 4 ^ (3 * t - 1) := by
      rw [hexp, pow_succ, pow_mul]
      ring
    have hmod : 4 ^ (3 * t - 1) % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    rw [hpow]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hcop : Nat.Coprime 3 (∏ ℓ ∈ L, ℓ) := by
    rw [Nat.coprime_prod_right_iff]
    intro ℓ hℓ
    have hprime : Nat.Prime ℓ := (hmem ℓ hℓ).1
    have hne : ℓ ≠ 3 := (hmem ℓ hℓ).2.1
    rw [Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)]
    intro hdvd
    rcases hprime.eq_one_or_self_of_dvd 3 hdvd with h | h
    · omega
    · exact hne h.symm
  have h3prod : 3 * (∏ ℓ ∈ L, ℓ) ∣ 2 ^ (6 * t - 1) + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3dvd hprod_dvd
  have hprod_le : (∏ ℓ ∈ L, ℓ) ≤ 3 ^ B := by
    have hle : 3 * (∏ ℓ ∈ L, ℓ) ≤ 3 ^ (B + 1) + 1 := le_trans (Nat.le_of_dvd (by positivity) h3prod) hNle
    have h3pow : 3 ^ (B + 1) = 3 * 3 ^ B := by
      rw [pow_succ]
      ring
    omega
  refine ⟨hprod_le, ?_⟩
  intro m Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 k0 k1 k2 k3 k4 k5 k6 k7 k8 C1 C2 C3 C4 C5 C6 C7 C8 hY12 hY23 hY34 hY45 hY56 hY67 hY78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8
  exact EBRationalEight L B m Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 k0 k1 k2 k3 k4 k5 k6 k7 k8 C1 C2 C3 C4 C5 C6 C7 C8 hprod_le h43 hY12 hY23 hY34 hY45 hY56 hY67 hY78 hk01 hk12 hk23 hk34 hk45 hk56 hk67 hk78 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8
