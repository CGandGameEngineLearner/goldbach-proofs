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
    (∑ t, ‖∑ a, ZMod.stdAddChar (t*z a) * x a‖ ^ 2) =
      ∑ a, ∑ b, (if z a = z b then (n:ℝ) else 0) * (x a * conj (x b)).re := by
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
  rw [← Complex.ofReal_re (∑ t, ‖∑ a, ZMod.stdAddChar (t*z a) * x a‖ ^ 2),h]
  simp only [Complex.re_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split <;> simp

private lemma corr (x y : κ → ℂ) (T : ℝ)
    (h : ∑ i, ‖x i‖^2 ≤ T) (g : ∑ i, ‖y i‖^2 ≤ T) :
    ∑ i, (x i * conj (y i)).re ≤ T := by
  calc
    _ ≤ ∑ i, (‖x i‖^2 + ‖y i‖^2)/2 := by
      refine sum_le_sum fun i _ => (Complex.re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]
    _ ≤ T := by rw [← sum_div,sum_add_distrib]; linarith

private lemma dominated (z : ι → ZMod n) (p : ι → ℝ) (V : ι → κ → ℂ) (T : ℝ)
    (hp : ∀ a, 0 ≤ p a) (hV : ∀ a, ∑ i, ‖V a i‖^2 ≤ T) :
    (∑ t, ∑ i, ‖∑ a, ZMod.stdAddChar (t*z a) * ((p a:ℂ)*V a i)‖^2) ≤
      (∑ t, ‖∑ a, ZMod.stdAddChar (t*z a) * (p a:ℂ)‖^2) * T := by
  rw [sum_comm,mass z (fun a => (p a:ℂ)),sum_mul]
  simp_rw [show ∀ i, (∑ t, ‖∑ a, ZMod.stdAddChar (t*z a) * ((p a:ℂ)*V a i)‖^2) = _
    from fun i => mass z (fun a => (p a:ℂ)*V a i)]
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by split <;> positivity)
  have eq (i) : ((p a:ℂ)*V a i) * conj ((p b:ℂ)*V b i) =
      ((p a*p b:ℝ):ℂ) * (V a i * conj (V b i)) := by
    rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]; ring
  simp only [eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.conj_ofReal,mul_zero,← mul_sum]
  exact mul_le_mul_of_nonneg_left (corr _ _ _ (hV a) (hV b)) (mul_nonneg (hp a) (hp b))

private lemma products {q : ℕ} (hq : 1 ≤ q) (g : κ → ℂ) (π : Fin q → Equiv.Perm κ)
    (u : Fin q → κ → ℂ) (hu : ∀ j k, ‖u j k‖ ≤ 1) :
    ∑ k, ‖∏ j, u j k * g (π j k)‖^2 ≤ ∑ k, ‖g k‖^(2*q) := by
  have hh : q ≠ 0 := by omega
  calc
    _ ≤ ∑ k, ∑ j : Fin q, ((q:ℝ)⁻¹ * ‖g (π j k)‖^(2*q)) := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_prod,← prod_pow]
      have eq (j : Fin q) :
          (‖g (π j k)‖^(2*q))^((q:ℝ)⁻¹) = ‖g (π j k)‖^2 := by
        rw [pow_mul,Real.pow_rpow_inv_natCast (by positivity) hh]
      have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin q => (q:ℝ)⁻¹)
        (fun j => ‖g (π j k)‖^(2*q)) (fun _ _ => by positivity)
        (by simp [hh]) (fun _ _ => by positivity)
      simp only [eq] at h
      refine le_trans (prod_le_prod₀ (fun j _ => by positivity) ?_) h
      intro j _
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hu j k)) _
    _ = _ := by
      rw [sum_comm]
      have e (j : Fin q) :
          ∑ k, (q:ℝ)⁻¹ * ‖g (π j k)‖^(2*q) = (q:ℝ)⁻¹ * ∑ k, ‖g k‖^(2*q) := by
        rw [← mul_sum]
        exact congrArg ((q:ℝ)⁻¹ * ·) (Equiv.sum_comp (π j) (fun k => ‖g k‖^(2*q)))
      simp_rw [e]
      simp [hh]

private lemma wordSum {q : ℕ} (z : ι → ZMod n) (p : ι → ℝ) (g : ι → ℂ) (t : ZMod n) :
    (∑ a, (p a:ℂ)*ZMod.stdAddChar (t*z a)*g a)^q =
      ∑ w : Fin q → ι, ZMod.stdAddChar (t * ∑ j, z (w j)) *
        (((∏ j, p (w j) : ℝ):ℂ) * ∏ j, g (w j)) := by
  rw [Fintype.sum_pow]
  refine sum_congr rfl fun w _ => ?_
  have s (S : Finset (Fin q)) :
      (∏ j ∈ S, ZMod.stdAddChar (t*z (w j))) = ZMod.stdAddChar (t * ∑ j ∈ S, z (w j)) := by
    induction S using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | @insert j S hj ih =>
      rw [prod_insert hj,sum_insert hj,mul_add,AddChar.map_add_eq_mul,ih]
  rw [prod_mul_distrib,prod_mul_distrib,s,Complex.ofReal_prod]
  ring


private lemma evenMoments (p : ι → ℝ) (z : ι → ZMod n) (f : κ → ℂ)
    (π : ι → Equiv.Perm κ) (u : ι → κ → ℂ) (hp : ∀ j, 0 ≤ p j) (hu : ∀ j k, ‖u j k‖ ≤ 1)
    (q : ℕ) (hq : 1 ≤ q) :
    (∑ t, ∑ k, ‖∑ j, (p j:ℂ)*ZMod.stdAddChar (t*z j)*u j k*f (π j k)‖^(2*q)) ≤
    (∑ t, ‖∑ j, (p j:ℂ)*ZMod.stdAddChar (t*z j)‖^(2*q)) * ∑ k, ‖f k‖^(2*q) := by
  let W (w : Fin q → ι) := ∑ j, z (w j)
  let P (w : Fin q → ι) := ∏ j, p (w j)
  let V (w : Fin q → ι) (k : κ) := ∏ j, u (w j) k * f (π (w j) k)
  have H := dominated W P V (∑ k, ‖f k‖^(2*q))
    (fun w => prod_nonneg fun j _ => hp (w j))
    (fun w => products hq f (fun i => π (w i)) (fun i => u (w i)) (fun i => hu (w i)))
  have pow (x : ℂ) : ‖x‖^(2*q) = ‖x^q‖^2 := by rw [norm_pow,← pow_mul,mul_comm q]
  have left (t : ZMod n) (k : κ) :
      (∑ j, (p j:ℂ)*ZMod.stdAddChar (t*z j)*u j k*f (π j k))^q =
        ∑ w, ZMod.stdAddChar (t*W w) * ((P w:ℂ)*V w k) := by
    simp only [mul_assoc]
    simpa only [mul_assoc,W,P,V] using
      wordSum (q := q) z p (fun j => u j k*f (π j k)) t
  have right (t : ZMod n) :
      (∑ j, (p j:ℂ)*ZMod.stdAddChar (t*z j))^q =
        ∑ w, ZMod.stdAddChar (t*W w) * (P w:ℂ) := by
    simpa only [mul_one,prod_const_one,W,P] using wordSum (q := q) z p (fun _ => 1) t
  simp_rw [pow,left,right]
  simpa only [pow] using H

end Majorant

theorem Conjectures.Collatz.MomentPrefixBlock : (by
  classical
  exact ∀ (n d : ℕ) [NeZero n] (p : Fin d → ℝ) (z : Fin d → ZMod n)
      (M : ℕ) (f : Fin M → ℂ) (π : Fin d → Equiv.Perm (Fin M))
      (u : Fin d → Fin M → ℂ),
      (∀ j, 0 ≤ p j) → (∀ j k, ‖u j k‖ ≤ 1) →
      let e : ℕ → ℕ → ℂ := fun d r => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (d : ℂ))
      let c : ZMod n → ℂ := fun t => ∑ j, (p j : ℂ) * e n (t * z j).val
      let B : ZMod n → Fin M → ℂ := fun t k =>
        ∑ j, (p j : ℂ) * e n (t * z j).val * u j k * f (π j k)
      ∀ q : ℕ, 1 ≤ q →
        (∑ t, ∑ k, ‖B t k‖ ^ (2 * q)) ≤
          (∑ t, ‖c t‖ ^ (2 * q)) * ∑ k, ‖f k‖ ^ (2 * q)) := by
  intro n d _ p z M f π u hp hu e c B q hq
  have char (x : ZMod n) : e n x.val = ZMod.stdAddChar x := by
    have a := ZMod.stdAddChar_coe (N := n) (x.val:ℤ)
    simpa [e] using a.symm
  dsimp only [B,c]
  simp_rw [char]
  exact Majorant.evenMoments p z f π u hp hu q hq
