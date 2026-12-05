import Mathlib

set_option maxHeartbeats 1000000

theorem Conjectures.Goldbach.Cert121 :
    ∀ a:ℕ, Nat.Coprime a 121 → (∑ b ∈ (Finset.range 121).filter (fun b => Nat.Coprime b 121), Complex.exp (((2*Real.pi*(a:ℝ)*b/121:ℝ):ℂ)*Complex.I))/(110:ℂ)=(0:ℂ)/110 := by
  intro a ha
  set ε : ℂ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (121:ℂ)) with hε
  have hterm : ∀ b : ℕ, Complex.exp (((2*Real.pi*(a:ℝ)*b/121:ℝ):ℂ)*Complex.I) = ε ^ b := by
    intro b
    rw [hε, ← Complex.exp_nat_mul]
    rw [show ((b:ℂ) * (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (121:ℂ)))
        = (((2*Real.pi*(a:ℝ)*b/121:ℝ):ℂ)*Complex.I) by
      push_cast
      ring]
  have hε1 : ε ≠ 1 := by
    rw [hε]
    exact fun h => absurd ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := a) (N := 121) (by norm_num)).mp h) (by
      intro hd
      have hg : Nat.gcd a 121 = 1 := Nat.Coprime.gcd_eq_one ha
      have : 121 ∣ Nat.gcd a 121 := Nat.dvd_gcd hd (by norm_num)
      omega)
  have hεq : ε ^ 121 = 1 := by
    rw [hε, ← Complex.exp_nat_mul]
    rw [show ((↑(121:ℕ) : ℂ) * (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (121:ℂ)))
        = ((a:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)) by
      push_cast
      field_simp
      try ring]
    exact Complex.exp_int_mul_two_pi_mul_I (a : ℤ)
  have hT : (∑ b ∈ Finset.range 121, ε ^ b) = 0 := by
    rw [geom_sum_eq hε1]
    rw [hεq]
    simp
  have hcop : ∀ b : ℕ, Nat.Coprime b 121 ↔ ¬ 11 ∣ b := by
    intro b
    have h1 : (121:ℕ) = 11^2 := by norm_num
    rw [h1, Nat.coprime_pow_right_iff (by norm_num : 0 < 2), Nat.coprime_comm]
    exact Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 11)
  have hDset : (Finset.range 121).filter (fun b => ¬ Nat.Coprime b 121) = (Finset.range 11).image (fun c => 11 * c) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hb
      obtain ⟨hlt, hnc⟩ := hb
      have h11 : 11 ∣ b := by
        by_contra hnd
        exact hnc ((hcop b).mpr hnd)
      obtain ⟨c, rfl⟩ := h11
      have hc : c < 11 := by omega
      exact ⟨c, hc, rfl⟩
    · intro hb
      obtain ⟨c, hc, rfl⟩ := hb
      constructor
      · omega
      · intro hc2
        exact ((hcop (11 * c)).mp hc2) (dvd_mul_right 11 c)
  have hD : (∑ b ∈ (Finset.range 121).filter (fun b => ¬ Nat.Coprime b 121), ε ^ b) = 0 := by
    rw [hDset, Finset.sum_image]
    · have hζ1 : ε ^ 11 ≠ 1 := by
        intro h
        have h1 : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (11:ℂ)) = 1 := by
          rw [← h]
          rw [hε, ← Complex.exp_nat_mul]
          rw [show ((↑(11:ℕ) : ℂ) * (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (121:ℂ)))
              = (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (11:ℂ)) by
            push_cast
            field_simp
            ring]
        have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := a) (N := 11) (by norm_num)).mp h1
        have hg : Nat.gcd a 121 = 1 := Nat.Coprime.gcd_eq_one ha
        have : 11 ∣ Nat.gcd a 121 := Nat.dvd_gcd hd (by norm_num)
        omega
      have hζ : (∑ c ∈ Finset.range 11, (ε ^ 11) ^ c) = 0 := by
        rw [geom_sum_eq hζ1]
        have hpow : (ε ^ 11) ^ 11 = 1 := by rw [← pow_mul]; norm_num [hεq]
        rw [hpow]
        simp
      calc (∑ c ∈ Finset.range 11, ε ^ (11 * c)) = (∑ c ∈ Finset.range 11, (ε ^ 11) ^ c) := by
            apply Finset.sum_congr rfl
            intro c hc
            rw [pow_mul]
      _ = 0 := hζ
    · intro x hx y hy hxy
      exact Nat.mul_left_cancel (by norm_num) hxy
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range 121) (p := fun b => Nat.Coprime b 121) (f := fun b => ε ^ b)
  have hS : (∑ b ∈ (Finset.range 121).filter (fun b => Nat.Coprime b 121), ε ^ b) = 0 := by
    rw [hT, hD] at hsplit
    simpa using hsplit
  have hS2 : (∑ b ∈ (Finset.range 121).filter (fun b => Nat.Coprime b 121), Complex.exp (((2*Real.pi*(a:ℝ)*b/121:ℝ):ℂ)*Complex.I)) = 0 := by
    rw [← hS]
    apply Finset.sum_congr rfl
    intro b hb
    exact hterm b
  rw [hS2]
