import Mathlib

theorem Conjectures.Goldbach.Cert125 :
    ∀ a:ℕ, Nat.Coprime a 125 → (∑ b ∈ (Finset.range 125).filter (fun b => Nat.Coprime b 125), Complex.exp (((2*Real.pi*(a:ℝ)*b/125:ℝ):ℂ)*Complex.I))/(100:ℂ)=(0:ℂ)/100 := by
  intro a ha
  set ε : ℂ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (125:ℂ)) with hε
  have hterm : ∀ b : ℕ, Complex.exp (((2*Real.pi*(a:ℝ)*b/125:ℝ):ℂ)*Complex.I) = ε ^ b := by
    intro b
    rw [hε, ← Complex.exp_nat_mul]
    rw [show ((b:ℂ) * (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (125:ℂ)))
        = (((2*Real.pi*(a:ℝ)*b/125:ℝ):ℂ)*Complex.I) by
      push_cast
      ring]
  have hε1 : ε ≠ 1 := by
    rw [hε]
    exact fun h => absurd ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := a) (N := 125) (by norm_num)).mp h) (by
      intro hd
      have hg : Nat.gcd a 125 = 1 := Nat.Coprime.gcd_eq_one ha
      have : 125 ∣ Nat.gcd a 125 := Nat.dvd_gcd hd (by norm_num)
      omega)
  have hεq : ε ^ 125 = 1 := by
    rw [hε, ← Complex.exp_nat_mul]
    rw [show ((↑(125:ℕ) : ℂ) * (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (125:ℂ)))
        = ((a:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)) by
      push_cast
      field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I (a : ℤ)
  have hT : (∑ b ∈ Finset.range 125, ε ^ b) = 0 := by
    rw [geom_sum_eq hε1]
    rw [hεq]
    simp
  have hcop : ∀ b : ℕ, Nat.Coprime b 125 ↔ ¬ 5 ∣ b := by
    intro b
    have h1 : (125:ℕ) = 5^3 := by norm_num
    rw [h1, Nat.coprime_pow_right_iff (by norm_num : 0 < 3), Nat.coprime_comm]
    exact Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)
  have hDset : (Finset.range 125).filter (fun b => ¬ Nat.Coprime b 125) = (Finset.range 25).image (fun c => 5 * c) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hb
      obtain ⟨hlt, hnc⟩ := hb
      have h5 : 5 ∣ b := by
        by_contra hnd
        exact hnc ((hcop b).mpr hnd)
      obtain ⟨c, rfl⟩ := h5
      have hc : c < 25 := by omega
      exact ⟨c, hc, rfl⟩
    · intro hb
      obtain ⟨c, hc, rfl⟩ := hb
      constructor
      · omega
      · intro hc2
        exact ((hcop (5 * c)).mp hc2) (dvd_mul_right 5 c)
  have hD : (∑ b ∈ (Finset.range 125).filter (fun b => ¬ Nat.Coprime b 125), ε ^ b) = 0 := by
    rw [hDset, Finset.sum_image]
    · have hζ1 : ε ^ 5 ≠ 1 := by
        intro h
        have h1 : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (25:ℂ)) = 1 := by
          rw [← h]
          rw [hε, ← Complex.exp_nat_mul]
          rw [show ((↑(5:ℕ) : ℂ) * (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (125:ℂ)))
              = (2 * (Real.pi:ℂ) * Complex.I * (a:ℂ) / (25:ℂ)) by
            push_cast
            field_simp
            ring]
        have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := a) (N := 25) (by norm_num)).mp h1
        have hg : Nat.gcd a 125 = 1 := Nat.Coprime.gcd_eq_one ha
        have : 25 ∣ Nat.gcd a 125 := Nat.dvd_gcd hd (by norm_num)
        omega
      have hζ : (∑ c ∈ Finset.range 25, (ε ^ 5) ^ c) = 0 := by
        rw [geom_sum_eq hζ1]
        have hpow : (ε ^ 5) ^ 25 = 1 := by rw [← pow_mul]; norm_num [hεq]
        rw [hpow]
        simp
      calc (∑ c ∈ Finset.range 25, ε ^ (5 * c)) = (∑ c ∈ Finset.range 25, (ε ^ 5) ^ c) := by
            apply Finset.sum_congr rfl
            intro c hc
            rw [pow_mul]
      _ = 0 := hζ
    · intro x hx y hy hxy
      exact Nat.mul_left_cancel (by norm_num) hxy
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range 125) (p := fun b => Nat.Coprime b 125) (f := fun b => ε ^ b)
  have hS : (∑ b ∈ (Finset.range 125).filter (fun b => Nat.Coprime b 125), ε ^ b) = 0 := by
    rw [hT, hD] at hsplit
    simpa using hsplit
  have hS2 : (∑ b ∈ (Finset.range 125).filter (fun b => Nat.Coprime b 125), Complex.exp (((2*Real.pi*(a:ℝ)*b/125:ℝ):ℂ)*Complex.I)) = 0 := by
    rw [← hS]
    apply Finset.sum_congr rfl
    intro b hb
    exact hterm b
  rw [hS2]
