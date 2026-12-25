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

private lemma phase (d : ℕ) [NeZero d] (x : ZMod d) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val:ℂ) / (d:ℂ)) =
      ZMod.stdAddChar x := by
  simpa using (ZMod.stdAddChar_coe (N := d) (x.val:ℤ)).symm

private noncomputable def weight (v : ZMod n → ℝ) (k : ZMod n) :=
  ‖∑ i, ((v i ^ 2:ℝ):ℂ) * ZMod.stdAddChar (i*k)‖^2 / (n:ℝ)

private noncomputable def pair (v : ZMod n → ℝ) (r : ZMod n) := ∑ i, v i ^ 2 * v (i+r)^2

private lemma corr (v : ZMod n → ℝ) (r : ZMod n) :
    pair v r = ∑ k, weight v k * (ZMod.stdAddChar (k*r)).re := by
  let x (i : ZMod n) : ℂ := ((v i ^ 2:ℝ):ℂ)
  let F (t : ZMod n) := ∑ i, ZMod.stdAddChar (t*i) * x i
  have left (t : ZMod n) :
      ∑ i, ZMod.stdAddChar (t*(i+r)) * x i = ZMod.stdAddChar (t*r) * F t := by
    unfold F
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_add,AddChar.map_add_eq_mul]; ring
  have eq : ∑ t, (∑ i, ZMod.stdAddChar (t*(i+r)) * x i) * conj (F t) =
      (n:ℂ) * (pair v r : ℂ) := by
    unfold F
    simp only [map_sum,sum_mul]
    simp only [mul_sum]
    rw [sum_comm,pair,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp_rw [orthog]
    simp [ite_mul,x]
  have e (t : ZMod n) :
      ((∑ i, ZMod.stdAddChar (t*(i+r)) * x i) * conj (F t)).re =
        n * (weight v t * (ZMod.stdAddChar (t*r)).re) := by
    have u : F t = ∑ i, ((v i ^ 2:ℝ):ℂ) * ZMod.stdAddChar (i*t) := by
      exact sum_congr rfl fun i _ => by dsimp [x]; rw [mul_comm t i,mul_comm]
    rw [left,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,weight,← u]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
  have he := congrArg Complex.re eq
  rw [Complex.re_sum] at he
  simp only [e,← mul_sum,Complex.mul_re,Complex.natCast_im,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.natCast_re,Complex.ofReal_re] at he
  exact mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n) he.symm

private lemma shift (v : ZMod n → ℝ) (a c : ZMod n) :
    ∑ i, v (i-a)^2*v (i-c)^2 = pair v (a-c) := by
  rw [← Equiv.sum_comp (Equiv.addRight a)]
  simp [pair,add_sub_assoc]

private lemma byLaw {d : ℕ} (p : Fin d → ℝ) (a b : Fin d → ZMod n)
    (h : ∀ r, (∑ j, if a j = r then p j else 0) = ∑ j, if b j = r then p j else 0)
    (w : ZMod n → ℝ) : (∑ j, p j * w (a j)) = ∑ j, p j * w (b j) := by
  have expand (c : Fin d → ZMod n) : ∑ j, p j * w (c j) =
      ∑ r, (∑ j, if c j = r then p j else 0) * w r := by
    simp only [sum_mul]
    rw [sum_comm (s := (univ : Finset (ZMod n)))]
    simp [ite_mul]
  rw [expand a,expand b]
  simp_rw [h]

end Majorant
open Majorant

theorem Conjectures.Collatz.MomentPairedShifts : (by
  classical
  exact ∀ (m d : ℕ) [NeZero m] (v : ZMod m → ℝ) (p : Fin d → ℝ)
      (a b c g : Fin d → ZMod m), (∀ j, 0 ≤ p j) →
      (∀ r : ZMod m, (∑ j, if a j - c j = r then p j else 0) =
        ∑ j, if b j - g j = r then p j else 0) →
      let e : ℕ → ℕ → ℂ := fun d r => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ))
      let W : ZMod m → ℝ := fun k =>
        ‖∑ i : ZMod m, ((v i ^ 2 : ℝ) : ℂ) * e m (i * k).val‖ ^ 2 / (m : ℝ)
      let R : ZMod m → ℝ := fun k =>
        ∑ j, p j * (e m (k * (a j - c j)).val).re
      (∑ j, p j * ∑ i : ZMod m, v (i - a j) * v (i - b j) * v (i - c j) * v (i - g j)) ≤
        ∑ k, W k * R k) := by
  intro m d _ v p a b c g hp h e W R
  have l := byLaw p (fun j => a j-c j) (fun j => b j-g j) h (Majorant.pair v)
  calc
    _ ≤ ∑ j, p j * ((Majorant.pair v (a j-c j) + Majorant.pair v (b j-g j))/2) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j)
      rw [← shift,← shift,← sum_add_distrib,sum_div]
      refine sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (v (i-a j)*v (i-c j) - v (i-b j)*v (i-g j))]
    _ = ∑ j, p j * Majorant.pair v (a j-c j) := by
      simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
      linarith only [l]
    _ = _ := by
      dsimp only [W,R,e]
      simp_rw [phase,corr]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      rw [mul_left_comm]
      rfl
