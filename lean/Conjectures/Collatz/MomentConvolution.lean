import Mathlib

open Finset

namespace CollatzMoment

variable {n : ℕ} [NeZero n]

private lemma phase (x : ZMod n) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (n : ℂ)) =
      ZMod.stdAddChar x := by
  simpa using (ZMod.stdAddChar_coe (N := n) (x.val : ℤ)).symm

private lemma fourier_moment (b : ℕ) (p K : ZMod n → ℝ)
    (hK : ∀ k, (K k : ℂ) = ∑ x, (p x : ℂ) * ZMod.stdAddChar (x * k)) :
    ∑ k, K k ^ b = (n : ℝ) * ∑ x : Fin b → ZMod n,
      if (∑ j, x j) = 0 then (∏ j, p (x j)) else 0 := by
  have hprod (f : Fin b → ZMod n) :
      (∏ j, ZMod.stdAddChar (f j)) = ZMod.stdAddChar (∑ j, f j) := by
    simpa only [← ofAdd_sum, AddChar.toMonoidHom_apply, toAdd_ofAdd] using
      (map_prod (ZMod.stdAddChar (N := n)).toMonoidHom
        (fun j => Multiplicative.ofAdd (f j)) univ).symm
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_prod, apply_ite Complex.ofReal, Complex.ofReal_zero, hK]
  simp only [Fintype.sum_pow, prod_mul_distrib, hprod, ← Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← Finset.mul_sum, mul_comm (∑ j, x j), AddChar.sum_mulShift _
    (ZMod.isPrimitive_stdAddChar n), ZMod.card, Nat.cast_ite, Nat.cast_zero]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_comm]

private lemma weighted_power {ι : Type*} [Fintype ι] (b : ℕ) (hb : 1 ≤ b)
    (W K : ι → ℝ) (hW : ∀ i, 0 ≤ W i) (hK : ∀ i, 0 ≤ K i) :
    (∑ i, W i * K i) ^ b ≤ (∑ i, W i) ^ (b - 1) * ∑ i, W i * K i ^ b := by
  have hS : 0 ≤ ∑ i, W i := sum_nonneg fun i _ => hW i
  rcases hS.eq_or_lt with hz | hpos
  · have hw0 : ∀ i, W i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (fun j _ => hW j)).mp hz.symm i (mem_univ _)
    simp [hw0, zero_pow (Nat.ne_of_gt hb)]
  have hj := (convexOn_pow (𝕜 := ℝ) b).map_sum_le
    (w := fun i => (∑ j, W j)⁻¹ * W i) (p := K) (t := univ)
    (fun i _ => mul_nonneg (inv_nonneg.mpr hS) (hW i))
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']) (fun i _ => hK i)
  simp only [smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_pow, inv_pow,
    inv_mul_le_iff₀ (pow_pos hpos b)] at hj
  simpa only [pow_sub₀ _ hpos.ne' hb, pow_one, mul_assoc] using hj

end CollatzMoment

open CollatzMoment

theorem Conjectures.Collatz.MomentConvolution : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (b : ℕ) (p W K : ZMod n → ℝ)
      (M : ℝ), 1 ≤ b → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∀ i, 0 ≤ W i ∧ W i ≤ M) → (∀ i, 0 ≤ K i) →
      let e : ℕ → ℕ → ℂ := fun d r => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ))
      (∀ k, (K k : ℂ) = ∑ x : ZMod n, (p x : ℂ) * e n (x * k).val) →
      let P : ℝ := ∑ x : Fin b → ZMod n,
        if (∑ j, x j) = 0 then (∏ j, p (x j)) else 0
      (∑ k, W k * K k) ^ b ≤ (∑ k, W k) ^ (b - 1) * M * (n : ℝ) * P) := by
  intro n _ b p W K M hb _hp _hs hW hK e hF P
  have hF' : ∀ k, (K k : ℂ) = ∑ x, (p x : ℂ) * ZMod.stdAddChar (x * k) := by
    simpa only [e, phase] using hF
  refine (weighted_power b hb W K (fun i => (hW i).1) hK).trans ?_
  rw [mul_assoc _ (n : ℝ) P, ← show ∑ k, K k ^ b = (n : ℝ) * P from fourier_moment b p K hF',
    mul_assoc, Finset.mul_sum _ _ M]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hW i).2 (pow_nonneg (hK i) b))
    (pow_nonneg (sum_nonneg fun i _ => (hW i).1) _)
