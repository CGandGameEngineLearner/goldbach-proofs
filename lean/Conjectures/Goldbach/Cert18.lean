import Mathlib

theorem Conjectures.Goldbach.Cert18 :
    ∀ a:ℕ, Nat.Coprime a 18 → (∑ b ∈ (Finset.range 18).filter (fun b => Nat.Coprime b 18), Complex.exp (((2*Real.pi*(a:ℝ)*b/18:ℝ):ℂ)*Complex.I))/(6:ℂ)=(0:ℂ)/6 := by
  intro a ha
  have hU : (Finset.range 18).filter (fun b => Nat.Coprime b 18) = ({1,5,7,11,13,17} : Finset ℕ) := by decide
  have h3 : ¬ (3 ∣ a) := by
    intro h
    have hg : Nat.gcd a 18 ≠ 1 := by
      have : 3 ∣ Nat.gcd a 18 := Nat.dvd_gcd h (by norm_num)
      omega
    exact hg (Nat.Coprime.gcd_eq_one ha)
  set ε : ℂ := Complex.exp (((2*Real.pi*((a:ℝ)/18):ℝ):ℂ)*Complex.I) with hε
  set ζ : ℂ := Complex.exp (((2*Real.pi*((a:ℝ)/3):ℝ):ℂ)*Complex.I) with hζ
  have hterm : ∀ b : ℕ, Complex.exp (((2*Real.pi*(a:ℝ)*b/18:ℝ):ℂ)*Complex.I) = ε ^ b := by
    intro b
    rw [hε, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hε6 : ε ^ 6 = ζ := by
    rw [hε, hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hζ3 : ζ ^ 3 = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have harg : ((↑(3:ℕ) : ℂ) * (((2*Real.pi*((a:ℝ)/3):ℝ):ℂ) * Complex.I)) = ((a:ℂ) * (2*(Real.pi:ℂ)*Complex.I)) := by
      push_cast
      field_simp
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (a : ℤ)
  have hζ1 : ζ ≠ 1 := by
    rw [hζ]
    intro h
    have hdvd : 3 ∣ a := by
      have h' := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := a) (N := 3) (by norm_num)).mp ?_
      · exact h'
      convert h using 2
      push_cast
      ring
    exact h3 hdvd
  have hgeom : (1:ℂ) + ζ + ζ^2 = 0 := by
    have h1 : (ζ - 1) * (1 + ζ + ζ^2) = 0 := by
      have : (ζ - 1) * (1 + ζ + ζ^2) = ζ^3 - 1 := by ring
      rw [this, hζ3]; ring
    rcases mul_eq_zero.mp h1 with h|h
    · exact absurd h (sub_ne_zero.mpr hζ1)
    · exact h
  have hsum : (∑ b ∈ ({1,5,7,11,13,17} : Finset ℕ), Complex.exp (((2*Real.pi*(a:ℝ)*b/18:ℝ):ℂ)*Complex.I)) = 0 := by
    rw [Finset.sum_insert (by decide : (1:ℕ) ∉ ({5,7,11,13,17} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (5:ℕ) ∉ ({7,11,13,17} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (7:ℕ) ∉ ({11,13,17} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (11:ℕ) ∉ ({13,17} : Finset ℕ))]
    rw [Finset.sum_insert (by decide : (13:ℕ) ∉ ({17} : Finset ℕ))]
    rw [Finset.sum_singleton]
    simp only [hterm]
    rw [show ε ^ 7 = ε * ζ by rw [show (7:ℕ) = 1 + 6 by norm_num, pow_add, hε6]; ring,
        show ε ^ 13 = ε * ζ^2 by rw [show (13:ℕ) = 1 + 6 + 6 by norm_num, pow_add, pow_add, hε6]; ring,
        show ε ^ 11 = ε^5 * ζ by rw [show (11:ℕ) = 5 + 6 by norm_num, pow_add, hε6],
        show ε ^ 17 = ε^5 * ζ^2 by rw [show (17:ℕ) = 5 + 6 + 6 by norm_num, pow_add, pow_add, hε6]; ring]
    have hgroup : ε ^ 1 + (ε ^ 5 + (ε * ζ + (ε ^ 5 * ζ + (ε * ζ ^ 2 + ε ^ 5 * ζ ^ 2))))
        = (ε + ε^5) * (1 + ζ + ζ^2) := by ring
    rw [hgroup, hgeom]
    ring
  rw [hU, hsum]
