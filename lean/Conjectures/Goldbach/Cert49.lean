import Mathlib

theorem Conjectures.Goldbach.Cert49 :
    ∀ a:ℕ, Nat.Coprime a 49 → (∑ b ∈ (Finset.range 49).filter (fun b => Nat.Coprime b 49), Complex.exp (((2*Real.pi*(a:ℝ)*b/49:ℝ):ℂ)*Complex.I))/(42:ℂ)=(0:ℂ)/42 := by
  intro a ha
  have hU : (Finset.range 49).filter (fun b => Nat.Coprime b 49) = ({1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ) := by decide
  have hd : ¬ (7 ∣ a) := by
    intro h
    have hg : Nat.gcd a 49 ≠ 1 := by
      have : 7 ∣ Nat.gcd a 49 := Nat.dvd_gcd h (by norm_num)
      omega
    exact hg (Nat.Coprime.gcd_eq_one ha)
  set ε : ℂ := Complex.exp (((2*Real.pi*((a:ℝ)/49):ℝ):ℂ)*Complex.I) with hε
  set ζ : ℂ := Complex.exp (((2*Real.pi*((a:ℝ)/7):ℝ):ℂ)*Complex.I) with hζ
  have hterm : ∀ b : ℕ, Complex.exp (((2*Real.pi*(a:ℝ)*b/49:ℝ):ℂ)*Complex.I) = ε ^ b := by
    intro b
    rw [hε, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hεs : ε ^ 7 = ζ := by
    rw [hε, hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  have hpow : ∀ j : ℕ, ε ^ (j * 7) = ζ ^ j := by
    intro j
    rw [mul_comm, pow_mul, hεs]
  have hζd : ζ ^ 7 = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have harg : ((↑(7:ℕ) : ℂ) * (((2*Real.pi*((a:ℝ)/7):ℝ):ℂ) * Complex.I)) = ((a:ℂ) * (2*(Real.pi:ℂ)*Complex.I)) := by
      push_cast
      field_simp
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (a : ℤ)
  have hζ1 : ζ ≠ 1 := by
    rw [hζ]
    intro h
    have hdvd : 7 ∣ a := by
      have h' := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := a) (N := 7) (by norm_num)).mp ?_
      · exact h'
      convert h using 2
      push_cast
      ring
    exact hd hdvd
  have hgeom : (1:ℂ) + ζ + ζ^2 + ζ^3 + ζ^4 + ζ^5 + ζ^6 = 0 := by
    have h1 : (ζ - 1) * (1 + ζ + ζ^2 + ζ^3 + ζ^4 + ζ^5 + ζ^6) = 0 := by
      have : (ζ - 1) * (1 + ζ + ζ^2 + ζ^3 + ζ^4 + ζ^5 + ζ^6) = ζ^7 - 1 := by ring
      rw [this, hζd]; ring
    rcases mul_eq_zero.mp h1 with h|h
    · exact absurd h (sub_ne_zero.mpr hζ1)
    · exact h
  have hsum : (∑ b ∈ ({1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ), Complex.exp (((2*Real.pi*(a:ℝ)*b/49:ℝ):ℂ)*Complex.I)) = 0 := by
    rw [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (2:ℕ) ∉ ({3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (3:ℕ) ∉ ({4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (4:ℕ) ∉ ({5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (5:ℕ) ∉ ({6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (6:ℕ) ∉ ({8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (8:ℕ) ∉ ({9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (9:ℕ) ∉ ({10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (10:ℕ) ∉ ({11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (11:ℕ) ∉ ({12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (12:ℕ) ∉ ({13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (13:ℕ) ∉ ({15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (15:ℕ) ∉ ({16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (16:ℕ) ∉ ({17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (17:ℕ) ∉ ({18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (18:ℕ) ∉ ({19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (19:ℕ) ∉ ({20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (20:ℕ) ∉ ({22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (22:ℕ) ∉ ({23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (23:ℕ) ∉ ({24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (24:ℕ) ∉ ({25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (25:ℕ) ∉ ({26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (26:ℕ) ∉ ({27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (27:ℕ) ∉ ({29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (29:ℕ) ∉ ({30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (30:ℕ) ∉ ({31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (31:ℕ) ∉ ({32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (32:ℕ) ∉ ({33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (33:ℕ) ∉ ({34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (34:ℕ) ∉ ({36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (36:ℕ) ∉ ({37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (37:ℕ) ∉ ({38, 39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (38:ℕ) ∉ ({39, 40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (39:ℕ) ∉ ({40, 41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (40:ℕ) ∉ ({41, 43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (41:ℕ) ∉ ({43, 44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (43:ℕ) ∉ ({44, 45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (44:ℕ) ∉ ({45, 46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (45:ℕ) ∉ ({46, 47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (46:ℕ) ∉ ({47, 48} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (47:ℕ) ∉ ({48} : Finset ℕ))]
    rw [Finset.sum_singleton]
    simp only [hterm]
    rw [show ε ^ 8 = ε ^ 1 * ζ by rw [show (8:ℕ) = 1 + 1*7 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 9 = ε ^ 2 * ζ by rw [show (9:ℕ) = 2 + 1*7 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 10 = ε ^ 3 * ζ by rw [show (10:ℕ) = 3 + 1*7 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 11 = ε ^ 4 * ζ by rw [show (11:ℕ) = 4 + 1*7 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 12 = ε ^ 5 * ζ by rw [show (12:ℕ) = 5 + 1*7 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 13 = ε ^ 6 * ζ by rw [show (13:ℕ) = 6 + 1*7 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 15 = ε ^ 1 * ζ ^ 2 by rw [show (15:ℕ) = 1 + 2*7 by norm_num, pow_add, hpow 2]; try simp,
        show ε ^ 16 = ε ^ 2 * ζ ^ 2 by rw [show (16:ℕ) = 2 + 2*7 by norm_num, pow_add, hpow 2]; try simp,
        show ε ^ 17 = ε ^ 3 * ζ ^ 2 by rw [show (17:ℕ) = 3 + 2*7 by norm_num, pow_add, hpow 2]; try simp,
        show ε ^ 18 = ε ^ 4 * ζ ^ 2 by rw [show (18:ℕ) = 4 + 2*7 by norm_num, pow_add, hpow 2]; try simp,
        show ε ^ 19 = ε ^ 5 * ζ ^ 2 by rw [show (19:ℕ) = 5 + 2*7 by norm_num, pow_add, hpow 2]; try simp,
        show ε ^ 20 = ε ^ 6 * ζ ^ 2 by rw [show (20:ℕ) = 6 + 2*7 by norm_num, pow_add, hpow 2]; try simp,
        show ε ^ 22 = ε ^ 1 * ζ ^ 3 by rw [show (22:ℕ) = 1 + 3*7 by norm_num, pow_add, hpow 3]; try simp,
        show ε ^ 23 = ε ^ 2 * ζ ^ 3 by rw [show (23:ℕ) = 2 + 3*7 by norm_num, pow_add, hpow 3]; try simp,
        show ε ^ 24 = ε ^ 3 * ζ ^ 3 by rw [show (24:ℕ) = 3 + 3*7 by norm_num, pow_add, hpow 3]; try simp,
        show ε ^ 25 = ε ^ 4 * ζ ^ 3 by rw [show (25:ℕ) = 4 + 3*7 by norm_num, pow_add, hpow 3]; try simp,
        show ε ^ 26 = ε ^ 5 * ζ ^ 3 by rw [show (26:ℕ) = 5 + 3*7 by norm_num, pow_add, hpow 3]; try simp,
        show ε ^ 27 = ε ^ 6 * ζ ^ 3 by rw [show (27:ℕ) = 6 + 3*7 by norm_num, pow_add, hpow 3]; try simp,
        show ε ^ 29 = ε ^ 1 * ζ ^ 4 by rw [show (29:ℕ) = 1 + 4*7 by norm_num, pow_add, hpow 4]; try simp,
        show ε ^ 30 = ε ^ 2 * ζ ^ 4 by rw [show (30:ℕ) = 2 + 4*7 by norm_num, pow_add, hpow 4]; try simp,
        show ε ^ 31 = ε ^ 3 * ζ ^ 4 by rw [show (31:ℕ) = 3 + 4*7 by norm_num, pow_add, hpow 4]; try simp,
        show ε ^ 32 = ε ^ 4 * ζ ^ 4 by rw [show (32:ℕ) = 4 + 4*7 by norm_num, pow_add, hpow 4]; try simp,
        show ε ^ 33 = ε ^ 5 * ζ ^ 4 by rw [show (33:ℕ) = 5 + 4*7 by norm_num, pow_add, hpow 4]; try simp,
        show ε ^ 34 = ε ^ 6 * ζ ^ 4 by rw [show (34:ℕ) = 6 + 4*7 by norm_num, pow_add, hpow 4]; try simp,
        show ε ^ 36 = ε ^ 1 * ζ ^ 5 by rw [show (36:ℕ) = 1 + 5*7 by norm_num, pow_add, hpow 5]; try simp,
        show ε ^ 37 = ε ^ 2 * ζ ^ 5 by rw [show (37:ℕ) = 2 + 5*7 by norm_num, pow_add, hpow 5]; try simp,
        show ε ^ 38 = ε ^ 3 * ζ ^ 5 by rw [show (38:ℕ) = 3 + 5*7 by norm_num, pow_add, hpow 5]; try simp,
        show ε ^ 39 = ε ^ 4 * ζ ^ 5 by rw [show (39:ℕ) = 4 + 5*7 by norm_num, pow_add, hpow 5]; try simp,
        show ε ^ 40 = ε ^ 5 * ζ ^ 5 by rw [show (40:ℕ) = 5 + 5*7 by norm_num, pow_add, hpow 5]; try simp,
        show ε ^ 41 = ε ^ 6 * ζ ^ 5 by rw [show (41:ℕ) = 6 + 5*7 by norm_num, pow_add, hpow 5]; try simp,
        show ε ^ 43 = ε ^ 1 * ζ ^ 6 by rw [show (43:ℕ) = 1 + 6*7 by norm_num, pow_add, hpow 6]; try simp,
        show ε ^ 44 = ε ^ 2 * ζ ^ 6 by rw [show (44:ℕ) = 2 + 6*7 by norm_num, pow_add, hpow 6]; try simp,
        show ε ^ 45 = ε ^ 3 * ζ ^ 6 by rw [show (45:ℕ) = 3 + 6*7 by norm_num, pow_add, hpow 6]; try simp,
        show ε ^ 46 = ε ^ 4 * ζ ^ 6 by rw [show (46:ℕ) = 4 + 6*7 by norm_num, pow_add, hpow 6]; try simp,
        show ε ^ 47 = ε ^ 5 * ζ ^ 6 by rw [show (47:ℕ) = 5 + 6*7 by norm_num, pow_add, hpow 6]; try simp,
        show ε ^ 48 = ε ^ 6 * ζ ^ 6 by rw [show (48:ℕ) = 6 + 6*7 by norm_num, pow_add, hpow 6]; try simp]

    have hgroup : ε ^ 1 + (ε ^ 2 + (ε ^ 3 + (ε ^ 4 + (ε ^ 5 + (ε ^ 6 + (ε ^ 1 * ζ + (ε ^ 2 * ζ + (ε ^ 3 * ζ + (ε ^ 4 * ζ + (ε ^ 5 * ζ + (ε ^ 6 * ζ + (ε ^ 1 * ζ ^ 2 + (ε ^ 2 * ζ ^ 2 + (ε ^ 3 * ζ ^ 2 + (ε ^ 4 * ζ ^ 2 + (ε ^ 5 * ζ ^ 2 + (ε ^ 6 * ζ ^ 2 + (ε ^ 1 * ζ ^ 3 + (ε ^ 2 * ζ ^ 3 + (ε ^ 3 * ζ ^ 3 + (ε ^ 4 * ζ ^ 3 + (ε ^ 5 * ζ ^ 3 + (ε ^ 6 * ζ ^ 3 + (ε ^ 1 * ζ ^ 4 + (ε ^ 2 * ζ ^ 4 + (ε ^ 3 * ζ ^ 4 + (ε ^ 4 * ζ ^ 4 + (ε ^ 5 * ζ ^ 4 + (ε ^ 6 * ζ ^ 4 + (ε ^ 1 * ζ ^ 5 + (ε ^ 2 * ζ ^ 5 + (ε ^ 3 * ζ ^ 5 + (ε ^ 4 * ζ ^ 5 + (ε ^ 5 * ζ ^ 5 + (ε ^ 6 * ζ ^ 5 + (ε ^ 1 * ζ ^ 6 + (ε ^ 2 * ζ ^ 6 + (ε ^ 3 * ζ ^ 6 + (ε ^ 4 * ζ ^ 6 + (ε ^ 5 * ζ ^ 6 + (ε ^ 6 * ζ ^ 6))))))))))))))))))))))))))))))))))))))))) = (ε ^ 1 + ε ^ 2 + ε ^ 3 + ε ^ 4 + ε ^ 5 + ε ^ 6) * (1 + ζ + ζ^2 + ζ^3 + ζ^4 + ζ^5 + ζ^6) := by ring
    rw [hgroup, hgeom]
    ring
  rw [hU, hsum]
