import Mathlib

theorem Conjectures.Goldbach.Cert64 :
    ∀ a:ℕ, Nat.Coprime a 64 → (∑ b ∈ (Finset.range 64).filter (fun b => Nat.Coprime b 64), Complex.exp (((2*Real.pi*(a:ℝ)*b/64:ℝ):ℂ)*Complex.I))/(32:ℂ)=(0:ℂ)/32 := by
  intro a ha
  have hU : (Finset.range 64).filter (fun b => Nat.Coprime b 64) = ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ) := by decide
  have hd : ¬ (2 ∣ a) := by
    intro h
    have hg : Nat.gcd a 64 ≠ 1 := by
      have : 2 ∣ Nat.gcd a 64 := Nat.dvd_gcd h (by norm_num)
      omega
    exact hg (Nat.Coprime.gcd_eq_one ha)
  set ε : ℂ := Complex.exp (((2*Real.pi*((a:ℝ)/64):ℝ):ℂ)*Complex.I) with hε
  set ζ : ℂ := Complex.exp (((2*Real.pi*((a:ℝ)/2):ℝ):ℂ)*Complex.I) with hζ
  have hterm : ∀ b : ℕ, Complex.exp (((2*Real.pi*(a:ℝ)*b/64:ℝ):ℂ)*Complex.I) = ε ^ b := by
    intro b
    rw [hε, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hεs : ε ^ 32 = ζ := by
    rw [hε, hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  have hpow : ∀ j : ℕ, ε ^ (j * 32) = ζ ^ j := by
    intro j
    rw [mul_comm, pow_mul, hεs]
  have hζd : ζ ^ 2 = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have harg : ((↑(2:ℕ) : ℂ) * (((2*Real.pi*((a:ℝ)/2):ℝ):ℂ) * Complex.I)) = ((a:ℂ) * (2*(Real.pi:ℂ)*Complex.I)) := by
      push_cast
      field_simp
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (a : ℤ)
  have hζ1 : ζ ≠ 1 := by
    rw [hζ]
    intro h
    have hdvd : 2 ∣ a := by
      have h' := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := a) (N := 2) (by norm_num)).mp ?_
      · exact h'
      convert h using 2
      push_cast
      ring
    exact hd hdvd
  have hgeom : (1:ℂ) + ζ = 0 := by
    have h1 : (ζ - 1) * (1 + ζ) = 0 := by
      have : (ζ - 1) * (1 + ζ) = ζ^2 - 1 := by ring
      rw [this, hζd]; ring
    rcases mul_eq_zero.mp h1 with h|h
    · exact absurd h (sub_ne_zero.mpr hζ1)
    · exact h
  have hsum : (∑ b ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ), Complex.exp (((2*Real.pi*(a:ℝ)*b/64:ℝ):ℂ)*Complex.I)) = 0 := by
    rw [Finset.sum_insert (by decide : (1:ℕ) ∉ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (3:ℕ) ∉ ({5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (5:ℕ) ∉ ({7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (7:ℕ) ∉ ({9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (9:ℕ) ∉ ({11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (11:ℕ) ∉ ({13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (13:ℕ) ∉ ({15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (15:ℕ) ∉ ({17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (17:ℕ) ∉ ({19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (19:ℕ) ∉ ({21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (21:ℕ) ∉ ({23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (23:ℕ) ∉ ({25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (25:ℕ) ∉ ({27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (27:ℕ) ∉ ({29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (29:ℕ) ∉ ({31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (31:ℕ) ∉ ({33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (33:ℕ) ∉ ({35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (35:ℕ) ∉ ({37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (37:ℕ) ∉ ({39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (39:ℕ) ∉ ({41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (41:ℕ) ∉ ({43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (43:ℕ) ∉ ({45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (45:ℕ) ∉ ({47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (47:ℕ) ∉ ({49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (49:ℕ) ∉ ({51, 53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (51:ℕ) ∉ ({53, 55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (53:ℕ) ∉ ({55, 57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (55:ℕ) ∉ ({57, 59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (57:ℕ) ∉ ({59, 61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (59:ℕ) ∉ ({61, 63} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (61:ℕ) ∉ ({63} : Finset ℕ))]
    rw [Finset.sum_singleton]
    simp only [hterm]
    rw [show ε ^ 33 = ε ^ 1 * ζ by rw [show (33:ℕ) = 1 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 35 = ε ^ 3 * ζ by rw [show (35:ℕ) = 3 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 37 = ε ^ 5 * ζ by rw [show (37:ℕ) = 5 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 39 = ε ^ 7 * ζ by rw [show (39:ℕ) = 7 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 41 = ε ^ 9 * ζ by rw [show (41:ℕ) = 9 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 43 = ε ^ 11 * ζ by rw [show (43:ℕ) = 11 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 45 = ε ^ 13 * ζ by rw [show (45:ℕ) = 13 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 47 = ε ^ 15 * ζ by rw [show (47:ℕ) = 15 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 49 = ε ^ 17 * ζ by rw [show (49:ℕ) = 17 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 51 = ε ^ 19 * ζ by rw [show (51:ℕ) = 19 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 53 = ε ^ 21 * ζ by rw [show (53:ℕ) = 21 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 55 = ε ^ 23 * ζ by rw [show (55:ℕ) = 23 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 57 = ε ^ 25 * ζ by rw [show (57:ℕ) = 25 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 59 = ε ^ 27 * ζ by rw [show (59:ℕ) = 27 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 61 = ε ^ 29 * ζ by rw [show (61:ℕ) = 29 + 1*32 by norm_num, pow_add, hpow 1]; try simp,
        show ε ^ 63 = ε ^ 31 * ζ by rw [show (63:ℕ) = 31 + 1*32 by norm_num, pow_add, hpow 1]; try simp]

    have hζm : ζ = -1 := by rw [eq_neg_iff_add_eq_zero]; simpa [add_comm] using hgeom
    rw [hζm]
    ring
  rw [hU, hsum]
