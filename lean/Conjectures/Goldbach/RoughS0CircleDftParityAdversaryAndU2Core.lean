import Mathlib

theorem partCirc1 : (∀ (M : ℕ) [NeZero M] (f g : ZMod M → ℂ) (n0 : ZMod M),
      let e : ZMod M → ℂ := fun x =>
        Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℝ) / (M : ℝ)))
      let S : (ZMod M → ℂ) → ZMod M → ℂ := fun h k => ∑ x : ZMod M, h x * e (k * x)
      ((1 / (M : ℝ)) * ∑ k : ZMod M, ‖S f k‖ ^ 2 = ∑ x : ZMod M, ‖f x‖ ^ 2) ∧
      ((1 / (M : ℂ)) * ∑ k : ZMod M, S f k * S g k * star (e (k * n0)) =
        ∑ x : ZMod M, f x * g (n0 - x))) := by
  intro M _ f g n0 e S
  have he (a : ZMod M) : e a = ZMod.stdAddChar a := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    dsimp [e]
    push_cast
    congr 1
    ring
  have ha (a b : ZMod M) : e (a+b) = e a * e b := by
    simp only [he, AddChar.map_add_eq_mul]
  have hs (a : ZMod M) : star (e a) = e (-a) := by
    rw [he, he, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    rfl
  have ortho (a : ZMod M) : ∑ k : ZMod M, e (k*a) = if a = 0 then (M:ℂ) else 0 := by
    simp only [he, mul_comm _ a]
    split_ifs with h
    · simp [h, AddChar.map_zero_eq_one, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M h)
  have inv (h : ZMod M → ℂ) (a : ZMod M) :
      ∑ k, S h k * e (-(k*a)) = (M:ℂ) * h a := by
    simp only [S, Finset.sum_mul, mul_assoc, ← ha, ← mul_neg, ← mul_add]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, ortho, add_neg_eq_zero, mul_ite, mul_comm (h a)]
  have hn : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have conv (h : ZMod M → ℂ) (a : ZMod M) :
      (1 / (M : ℂ)) * ∑ k, S f k * S h k * star (e (k*a)) =
        ∑ x, f x * h (a-x) := by
    rw [one_div, ← div_eq_inv_mul, div_eq_iff hn, mul_comm _ (M:ℂ)]
    simp only [show ∀ k, S f k = ∑ x, f x * e (k*x) from fun _ => rfl,
      Finset.sum_mul, hs]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc
      _ = f x * ∑ k, S h k * e (-(k*(a-x))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_sub, neg_sub, sub_eq_add_neg, ha]
        ring
      _ = _ := by rw [inv]; ring
  refine ⟨?_, conv g n0⟩
  let h := fun x => star (f (-x))
  have hstar (k : ZMod M) : S h k = star (S f k) := by
    simp only [S, h, star_sum, star_mul, hs]
    apply Fintype.sum_equiv (Equiv.neg _) _ _
    intro x
    simp [mul_comm]
  have hc := conv h 0
  have hp (z : ℂ) : z * star z = (‖z‖:ℂ)^2 := Complex.mul_conj' z
  have h0 : e 0 = 1 := by rw [he, AddChar.map_zero_eq_one]
  apply Complex.ofReal_injective
  push_cast
  simpa only [hstar, mul_zero, h0, star_one, mul_one, h, zero_sub, neg_neg, hp] using hc

theorem partCirc2 : (∀ (M : ℕ) [NeZero M] (f lam : ZMod M → ℝ) (n0 : ZMod M),
      (∀ x : ZMod M, (lam x) ^ 2 = 1) →
      let ftilde : ZMod M → ℝ := fun x => (1 + lam (n0 - x)) * f x
      let delta : ZMod M → ℝ := fun x => lam (n0 - x) * f x
      (∑ x : ZMod M, (delta x) ^ 2 = ∑ x : ZMod M, (f x) ^ 2) ∧
      (∑ x : ZMod M, (ftilde x) ^ 2 =
        2 * (∑ x : ZMod M, (f x) ^ 2) + 2 * (∑ x : ZMod M, (f x) ^ 2 * lam (n0 - x))) ∧
      ((∀ x : ZMod M, f x ≠ 0 → lam x = -1) →
        (∑ x : ZMod M, delta x * f (n0 - x) = -(∑ x : ZMod M, f x * f (n0 - x))) ∧
        (∑ x : ZMod M, ftilde x * ftilde (n0 - x) = 0))) := by
  intro M _ f lam n0 hl ft d
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro x _
    dsimp [d]
    rw [mul_pow, hl, one_mul]
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [ft]
    rw [mul_pow, add_sq, hl]
    ring
  · intro hs
    constructor
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      dsimp [d]
      by_cases hx : f (n0 - x) = 0
      · simp [hx]
      rw [hs _ hx]
      ring
    · apply Finset.sum_eq_zero
      intro x _
      dsimp [ft]
      by_cases hx : f (n0 - x) = 0
      · simp [hx]
      simp [hs _ hx]

theorem partCirc3 : (∀ (M : ℕ) [NeZero M],
      Odd M →
      let e : ZMod M → ℂ := fun x =>
        Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℝ) / (M : ℝ)))
      let f : ZMod M → ℂ := fun x => e (x * x)
      (∀ x : ZMod M, ‖f x‖ = 1) ∧
      (∑ x : ZMod M, f x * star (f (-x)) = (M : ℂ)) ∧
      (∑ x : ZMod M, ∑ h1 : ZMod M, ∑ h2 : ZMod M,
        f x * star (f (x + h1)) * star (f (x + h2)) * f (x + h1 + h2) =
        ((M : ℂ) ^ 2))) := by
  intro M inst ho e f
  have he (x : ZMod M) : e x = ZMod.stdAddChar x := by
    have he' := ZMod.stdAddChar_coe (N := M) (x.val : ℤ)
    push_cast at he'
    rw [ZMod.natCast_zmod_val] at he'
    rw [he']
    dsimp [e]
    push_cast
    rw [mul_div_assoc]
  have hstar (x : ZMod M) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    exact (AddChar.map_neg_eq_conj _ _).symm
  have hf (x : ZMod M) : f x = ZMod.stdAddChar (x * x) := he _
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hf, ZMod.stdAddChar_apply]
    simp
  · simp only [hf, neg_mul_neg, hstar, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
    simp [ZMod.card]
  · have hu : IsUnit (2 : ZMod M) := by
      simpa using (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.coprime_two_left.mpr ho)
    have hstep (x h u : ZMod M) :
        f x * star (f (x + h)) * star (f (x + u)) * f (x + h + u) =
        ZMod.stdAddChar (2 * h * u) := by
      simp only [hf, hstar, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    have horth (h : ZMod M) : ∑ u, ZMod.stdAddChar (2 * h * u) =
        if h = 0 then (M : ℂ) else 0 := by
      split_ifs with hh
      · simp [hh, ZMod.card]
      · exact AddChar.sum_eq_zero_of_ne_one
          (ZMod.isPrimitive_stdAddChar M (mt hu.mul_right_eq_zero.mp hh))
    simp only [hstep, horth]
    simp [ZMod.card, pow_two]

theorem Conjectures.Goldbach.RoughS0CircleDftParityAdversaryAndU2Core : (by
  classical
  exact
    (∀ (M : ℕ) [NeZero M] (f g : ZMod M → ℂ) (n0 : ZMod M),
      let e : ZMod M → ℂ := fun x =>
        Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℝ) / (M : ℝ)))
      let S : (ZMod M → ℂ) → ZMod M → ℂ := fun h k => ∑ x : ZMod M, h x * e (k * x)
      ((1 / (M : ℝ)) * ∑ k : ZMod M, ‖S f k‖ ^ 2 = ∑ x : ZMod M, ‖f x‖ ^ 2) ∧
      ((1 / (M : ℂ)) * ∑ k : ZMod M, S f k * S g k * star (e (k * n0)) =
        ∑ x : ZMod M, f x * g (n0 - x))) ∧
    (∀ (M : ℕ) [NeZero M] (f lam : ZMod M → ℝ) (n0 : ZMod M),
      (∀ x : ZMod M, (lam x) ^ 2 = 1) →
      let ftilde : ZMod M → ℝ := fun x => (1 + lam (n0 - x)) * f x
      let delta : ZMod M → ℝ := fun x => lam (n0 - x) * f x
      (∑ x : ZMod M, (delta x) ^ 2 = ∑ x : ZMod M, (f x) ^ 2) ∧
      (∑ x : ZMod M, (ftilde x) ^ 2 =
        2 * (∑ x : ZMod M, (f x) ^ 2) + 2 * (∑ x : ZMod M, (f x) ^ 2 * lam (n0 - x))) ∧
      ((∀ x : ZMod M, f x ≠ 0 → lam x = -1) →
        (∑ x : ZMod M, delta x * f (n0 - x) = -(∑ x : ZMod M, f x * f (n0 - x))) ∧
        (∑ x : ZMod M, ftilde x * ftilde (n0 - x) = 0))) ∧
    (∀ (M : ℕ) [NeZero M],
      Odd M →
      let e : ZMod M → ℂ := fun x =>
        Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℝ) / (M : ℝ)))
      let f : ZMod M → ℂ := fun x => e (x * x)
      (∀ x : ZMod M, ‖f x‖ = 1) ∧
      (∑ x : ZMod M, f x * star (f (-x)) = (M : ℂ)) ∧
      (∑ x : ZMod M, ∑ h1 : ZMod M, ∑ h2 : ZMod M,
        f x * star (f (x + h1)) * star (f (x + h2)) * f (x + h1 + h2) =
        ((M : ℂ) ^ 2)))) := by
  exact ⟨partCirc1, partCirc2, partCirc3⟩
