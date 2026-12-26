import Mathlib

theorem Conjectures.CenterManuscripts.HqqEllipticSwitch : (by
  classical
  exact (∀ z h : ℚ, h*(h+1)=z^3 → z=0 ∧ (h=0 ∨ h= -1))) := by
  intro z h eqn
  by_cases hz : z = 0
  · rw [hz] at eqn
    norm_num at eqn
    exact ⟨hz, by rcases eqn with u|u; exact Or.inl u; right; linarith⟩
  exfalso
  let A := 9*z^3 + (2*h+1)*(z^3-2)
  let B := 9*z^3 - (2*h+1)*(z^3-2)
  let C := 6*z*(z^3+1)
  have hc : C ≠ 0 := by
    have h1 : 0 < z^3 + 1 := by nlinarith [sq_nonneg (2*h+1)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz) h1.ne'
  have cubes : A^3 + B^3 = C^3 := by
    dsimp [A,B,C]
    linear_combination 216*z^3*(z^3-2)^2 * eqn
  have same : (A+B)^3 = C^3 := by
    by_cases a : A = 0
    · simpa [a] using cubes
    by_cases b : B = 0
    · simpa [b] using cubes
    exact ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) A B C a b hc cubes).elim
  have eq : A+B=C := by
    have odd : Odd 3 := by decide
    exact odd.strictMono_pow.injective same
  have bad : z^3 - 3*z^2 + 1 = 0 := by
    apply (mul_eq_zero.mp (show z*(z^3 - 3*z^2 + 1) = 0 by
      dsimp [A,B,C] at eq
      linear_combination -eq / 6)).resolve_left hz
  have ints : z.num^3 - 3*z.num^2*(z.den:ℤ) + (z.den:ℤ)^3 = 0 := by
    have den : (z.den:ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    have p : (z.num:ℚ)^3 - 3*(z.num:ℚ)^2*(z.den:ℚ) + (z.den:ℚ)^3 = 0 := by
      have f : (z.num:ℚ) / (z.den:ℚ) = z := z.num_div_den
      have e : (z.num:ℚ) = z * (z.den:ℚ) := (div_eq_iff den).mp f
      rw [e]
      linear_combination (z.den:ℚ)^3 * bad
    exact_mod_cast p
  have modtwo := congrArg (fun t : ℤ => (t : ZMod 2)) ints
  push_cast at modtwo
  have two : ∀ x y : ZMod 2, x^3 - 3*x^2*y + y^3 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨m,k⟩ := two z.num z.den modtwo
  have d1 : (2:ℤ) ∣ z.num := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd z.num 2).mp m
  have d3 : 2 ∣ z.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr d1
  have d4 : 2 ∣ z.den := (ZMod.natCast_eq_zero_iff _ _).mp k
  have contra := Nat.dvd_gcd d3 d4
  rw [z.reduced.gcd_eq_one] at contra
  exact (by decide : ¬(2:ℕ) ∣ 1) contra
