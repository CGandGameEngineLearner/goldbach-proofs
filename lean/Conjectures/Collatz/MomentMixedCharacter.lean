import Mathlib

open Finset
open scoped ComplexConjugate

namespace Majorant
variable {n : ℕ} [NeZero n] {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma orthog (a b : ZMod n) (x y : ℂ) :
    (∑ t : ZMod n, (ZMod.stdAddChar (t*a)*x) * conj (ZMod.stdAddChar (t*b)*y)) =
      (if a = b then (n:ℂ) else 0) * (x*conj y) := by
  have e (t : ZMod n) :
      (ZMod.stdAddChar (t*a)*x) * conj (ZMod.stdAddChar (t*b)*y) =
        ZMod.stdAddChar (t*(a-b)) * (x*conj y) := by
    rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  simp_rw [e]
  rw [← sum_mul,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n)]
  simp [ZMod.card,sub_eq_zero]

/-- Squared Fourier mass groups the coefficients by equal labels. -/
private lemma mass (z : ι → ZMod n) (x : ι → ℂ) :
    ((∑ t, ‖∑ a, ZMod.stdAddChar (t*z a)*x a‖^2 : ℝ):ℂ) =
      ∑ a, ∑ b, (if z a = z b then (n:ℂ) else 0) * (x a * conj (x b)) := by
  have h : (∑ t, ((∑ a, ZMod.stdAddChar (t*z a)*x a) *
      conj (∑ a, ZMod.stdAddChar (t*z a)*x a))) =
      ∑ a, ∑ b, (if z a = z b then (n:ℂ) else 0) * (x a * conj (x b)) := by
    simp only [map_sum,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => orthog _ _ _ _
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum] at h
  exact h

private lemma phase (d : ℕ) [NeZero d] (x : ZMod d) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val:ℂ) / (d:ℂ)) =
      ZMod.stdAddChar x := by
  simpa using (ZMod.stdAddChar_coe (N := d) (x.val:ℤ)).symm

end Majorant

open Majorant

theorem Conjectures.Collatz.MomentMixedCharacter : (by
  classical
  exact ∀ (n m : ℕ) [NeZero n] [NeZero m]
      (p : ZMod n × ZMod m → ℝ), (∀ a, 0 ≤ p a) →
      let e : ℕ → ℕ → ℂ := fun d r => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ))
      let F : ZMod n → ZMod m → ℂ := fun t k =>
        ∑ a, (p a : ℂ) * e n (t * a.1).val * e m (k * a.2).val
      let H : ZMod m → ℝ := fun k => ∑ t, ‖F t k‖ ^ 2 * ‖F t 0‖ ^ 2
      ∀ k : ZMod m,
        (H k : ℂ) = (n : ℂ) * (∑ a : ZMod n × ZMod m, ∑ b : ZMod n × ZMod m, ∑ c : ZMod n × ZMod m, ∑ d : ZMod n × ZMod m,
          if a.1 + b.1 = c.1 + d.1 then
            ((p a * p b * p c * p d : ℝ) : ℂ) * e m (k * (a.2 - c.2)).val
          else 0) ∧ 0 ≤ H k ∧ H k ≤ H 0) := by
  intro n m _ _ p hp e F H
  let I := ZMod n × ZMod m
  let Z : I × I → ZMod n := fun a => a.1.1 + a.2.1
  let W (k : ZMod m) (a : I × I) := ((p a.1:ℂ) * p a.2) * ZMod.stdAddChar (k*a.1.2)
  have expd (t : ZMod n) (k : ZMod m) :
      F t k * F t 0 = ∑ a, ZMod.stdAddChar (t*Z a) * W k a := by
    rw [Fintype.sum_prod_type]
    dsimp only [F,e]
    simp only [phase,zero_mul,AddChar.map_zero_eq_one,mul_one,sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    dsimp only [Z,W]
    rw [mul_add,AddChar.map_add_eq_mul]; ring
  have formula (k : ZMod m) : (H k:ℂ) = (n:ℂ) *
      ∑ a, ∑ b, ∑ c, ∑ d, if a.1 + b.1 = c.1 + d.1 then
        ((p a * p b * p c * p d : ℝ):ℂ) * ZMod.stdAddChar (k*(a.2-c.2)) else 0 := by
    have e1 (t) : ‖F t k‖^2 * ‖F t 0‖^2 =
        ‖∑ a, ZMod.stdAddChar (t*Z a) * W k a‖^2 := by
      rw [← expd,norm_mul,mul_pow]
    unfold H
    simp_rw [e1]
    rw [mass Z (W k)]
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    dsimp only [Z,W]
    split
    · rw [map_mul (starRingEnd ℂ),map_mul (starRingEnd ℂ),← AddChar.map_neg_eq_conj,
        mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
      simp only [Complex.conj_ofReal,Complex.ofReal_mul]
      ring
    · simp
  intro k
  refine ⟨?_,sum_nonneg fun t _ => by positivity,?_⟩
  · dsimp only [e]
    simp_rw [phase]
    exact formula k
  · rw [← Complex.ofReal_re (H k),← Complex.ofReal_re (H 0),formula,formula]
    simp only [zero_mul,AddChar.map_zero_eq_one,mul_one,Complex.mul_re,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.re_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ =>
      sum_le_sum fun c _ => sum_le_sum fun d _ => ?_
    split
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      apply mul_le_of_le_one_right
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _)) (hp _)
      · exact (Complex.re_le_norm _).trans_eq (AddChar.norm_apply _ _)
    · exact le_rfl
