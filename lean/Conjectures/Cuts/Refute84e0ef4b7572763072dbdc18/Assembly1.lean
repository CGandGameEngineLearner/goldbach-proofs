import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Basic
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Moment
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Tail
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.TailBuild
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.TailH
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.TailAdj
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.ElemSym
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 400000 in
/-- Quadratic remainder bound for `Complex.log (1 + w) - w` when `‖w‖ ≤ 1/2`. -/
lemma norm_log_one_add_sub_self_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - w‖ ≤ 2 * ‖w‖ ^ 2 := by
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + (t : ℂ) * w ∈ Complex.slitPlane := fun t ht => by
    left
    have hre : -‖(t : ℂ) * w‖ ≤ ((t : ℂ) * w).re := by
      have h := Complex.abs_re_le_norm ((t : ℂ) * w)
      linarith [neg_abs_le ((t : ℂ) * w).re]
    have hnorm : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Complex.log (1 + (u : ℂ) * w) - (u : ℂ) * w)
        (-(t : ℂ) * w ^ 2 / (1 + (t : ℂ) * w)) t := fun t ht => by
    have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun u : ℝ => (1 : ℂ) + (u : ℂ) * w) w t :=
      ((hasDerivAt_const t (1 : ℂ)).add (hu.mul_const w)).congr_deriv (by ring)
    have hlog := (Complex.hasDerivAt_log (hslit t ht)).scomp t h1
    have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w t := by simpa using hu.mul_const w
    refine (hlog.sub hlin).congr_deriv ?_
    have hne : (1 : ℂ) + (t : ℂ) * w ≠ 0 := Complex.slitPlane_ne_zero (hslit t ht)
    have hne' : (1 : ℂ) + w * (t : ℂ) ≠ 0 := by rwa [mul_comm]
    simp only [smul_eq_mul]; field_simp [hne, hne']; ring
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖-(t : ℂ) * w ^ 2 / (1 + (t : ℂ) * w)‖ ≤ 2 * ‖w‖ ^ 2 := fun t ht => by
    have hnorm : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    have hden : 1 / 2 ≤ ‖1 + (t : ℂ) * w‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * w))
      rw [norm_one, sub_neg_eq_add, norm_neg] at h; linarith
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_pow]
    calc t * ‖w‖ ^ 2 / ‖1 + (t : ℂ) * w‖ ≤ 1 * ‖w‖ ^ 2 / (1 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)) (by norm_num) hden
      _ = 2 * ‖w‖ ^ 2 := by ring
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => Complex.log (1 + (u : ℂ) * w) - (u : ℂ) * w)
    (f' := fun t : ℝ => -(t : ℂ) * w ^ 2 / (1 + (t : ℂ) * w))
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rw [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.log_one,
    sub_zero, sub_zero, show (1 : ℝ) - 0 = 1 by norm_num, Real.norm_of_nonneg zero_le_one, mul_one] at hmv
  exact hmv

private lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound (x := x) hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at h
  have h2' : Real.exp x - (1 + x) ≤ |x| ^ 2 * (((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ))) :=
    (abs_le.mp h).2
  push_cast at h2'
  have : |x| ^ 2 * ((3 : ℝ) / (2 * 2)) = (3 / 4 : ℝ) * x ^ 2 := by rw [sq_abs]; ring
  nlinarith [sq_nonneg x]

/-- Upper Bernstein tail inequality for centered independent Bernoullis. -/
lemma probE_bernstein_real {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w : E → ℝ) {lam t : ℝ}
    (hlam : 0 < lam) (hbd : ∀ e, |lam * w e| ≤ 1) :
    probE q (fun ω => if t ≤ ∑ e : E, w e * etaE q e ω then 1 else 0) ≤
      Real.exp (lam ^ 2 * (∑ e : E, q e * w e ^ 2) - lam * t) := by
  have hmono : probE q (fun ω => if t ≤ ∑ e : E, w e * etaE q e ω then 1 else 0) ≤
      probE q (fun ω => if Real.exp (lam * t) ≤ Real.exp (lam * ∑ e : E, w e * etaE q e ω) then 1 else 0) :=
    probE_mono hq fun ω => by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 hlam.le))
      · norm_num
      · exact le_rfl
  have hmk := probE_markov hq (f := fun ω => Real.exp (lam * ∑ e : E, w e * etaE q e ω))
    (fun _ => (Real.exp_pos _).le) (t := Real.exp (lam * t)) (Real.exp_pos _)
  refine (hmono.trans hmk).trans ?_
  have hmgf : probE q (fun ω => Real.exp (lam * ∑ e : E, w e * etaE q e ω)) =
      ∏ e : E, (q e * Real.exp (lam * w e * (1 - q e)) + (1 - q e) * Real.exp (-(lam * w e * q e))) := by
    have hprod : ∀ ω : E → Bool,
        Real.exp (lam * ∑ e : E, w e * etaE q e ω) =
        ∏ e : E, Real.exp (lam * w e * etaE q e ω) := fun ω => by
      rw [Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun e _ => by ring_nf
    simp_rw [hprod, etaE]
    rw [probE_prod_indep q (fun e b => Real.exp (lam * w e * ((if b then (1 : ℝ) else 0) - q e)))]
    exact Finset.prod_congr rfl fun e _ => by simp
  rw [hmgf, div_eq_mul_inv, ← Real.exp_neg]
  have hfac : ∀ e : E,
      q e * Real.exp (lam * w e * (1 - q e)) + (1 - q e) * Real.exp (-(lam * w e * q e)) ≤
        Real.exp (lam ^ 2 * q e * w e ^ 2) := fun e => by
    have h1q : 0 ≤ 1 - q e := by linarith [(hq e).2]
    have h1 : |lam * w e * (1 - q e)| ≤ 1 := by
      rw [abs_mul (lam * w e) (1 - q e), abs_of_nonneg h1q]
      calc |lam * w e| * (1 - q e) ≤ |lam * w e| * 1 := mul_le_mul_of_nonneg_left (by linarith [(hq e).1]) (abs_nonneg _)
        _ = |lam * w e| := mul_one _
        _ ≤ 1 := hbd e
    have h2 : |-(lam * w e * q e)| ≤ 1 := by
      rw [abs_neg, abs_mul (lam * w e) (q e), abs_of_nonneg (hq e).1]
      calc |lam * w e| * q e ≤ |lam * w e| * 1 := mul_le_mul_of_nonneg_left (hq e).2 (abs_nonneg _)
        _ = |lam * w e| := mul_one _
        _ ≤ 1 := hbd e
    have he1 := exp_le_one_add_add_sq h1
    have he2 := exp_le_one_add_add_sq h2
    have hlin : q e * (1 + lam * w e * (1 - q e) + (lam * w e * (1 - q e)) ^ 2) +
        (1 - q e) * (1 + -(lam * w e * q e) + (-(lam * w e * q e)) ^ 2) ≤
        1 + lam ^ 2 * q e * w e ^ 2 := by
      have : q e * (1 + lam * w e * (1 - q e) + (lam * w e * (1 - q e)) ^ 2) +
          (1 - q e) * (1 + -(lam * w e * q e) + (-(lam * w e * q e)) ^ 2) =
          1 + lam ^ 2 * q e * (1 - q e) * w e ^ 2 := by ring
      rw [this]; nlinarith [(hq e).1, (hq e).2, sq_nonneg (lam * w e)]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left he1 (hq e).1)
      (mul_le_mul_of_nonneg_left he2 h1q)
    exact (hcomb.trans hlin).trans (by linarith [Real.add_one_le_exp (lam ^ 2 * q e * w e ^ 2)])
  have hple : ∏ e : E, (q e * Real.exp (lam * w e * (1 - q e)) + (1 - q e) * Real.exp (-(lam * w e * q e))) ≤
      ∏ e : E, Real.exp (lam ^ 2 * q e * w e ^ 2) := by
    have hnn : ∀ e : E, 0 ≤ q e * Real.exp (lam * w e * (1 - q e)) + (1 - q e) * Real.exp (-(lam * w e * q e)) :=
      fun e => add_nonneg (mul_nonneg (hq e).1 (Real.exp_pos _).le) (mul_nonneg (by linarith [(hq e).2]) (Real.exp_pos _).le)
    have haux : ∀ S : Finset E,
        ∏ e ∈ S, (q e * Real.exp (lam * w e * (1 - q e)) + (1 - q e) * Real.exp (-(lam * w e * q e))) ≤
        ∏ e ∈ S, Real.exp (lam ^ 2 * q e * w e ^ 2) := fun S =>
      Finset.induction_on S (by simp) fun a T ha ih => by
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfac a) ih (Finset.prod_nonneg fun e _ => hnn e) (Real.exp_pos _).le
    exact haux Finset.univ
  calc _ ≤ (∏ e : E, Real.exp (lam ^ 2 * q e * w e ^ 2)) * Real.exp (-(lam * t)) :=
        mul_le_mul_of_nonneg_right hple (Real.exp_pos _).le
    _ = Real.exp (lam ^ 2 * (∑ e : E, q e * w e ^ 2) - lam * t) := by
        rw [← Real.exp_sum, ← Real.exp_add, Finset.mul_sum]; congr 1
        have : ∑ e : E, lam ^ 2 * q e * w e ^ 2 = ∑ e : E, lam ^ 2 * (q e * w e ^ 2) :=
          Finset.sum_congr rfl fun e _ => by ring
        rw [this]; ring

/-- Two-sided Bernstein tail inequality. -/
lemma probE_bernstein_abs {E : Type*} [Fintype E] {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (w : E → ℝ) {lam t : ℝ}
    (hlam : 0 < lam) (hbd : ∀ e, |lam * w e| ≤ 1) :
    probE q (fun ω => if t ≤ |∑ e : E, w e * etaE q e ω| then 1 else 0) ≤
      2 * Real.exp (lam ^ 2 * (∑ e : E, q e * w e ^ 2) - lam * t) := by
  have h1 := probE_bernstein_real hq w hlam hbd (t := t)
  have h2 := probE_bernstein_real hq (fun e => -w e) hlam (fun e => by simpa [mul_neg] using hbd e) (t := t)
  have hsq : ∑ e : E, q e * (-w e) ^ 2 = ∑ e : E, q e * w e ^ 2 := by simp
  rw [hsq] at h2
  have hle : probE q (fun ω => if t ≤ |∑ e : E, w e * etaE q e ω| then 1 else 0) ≤
      probE q (fun ω => (if t ≤ ∑ e : E, w e * etaE q e ω then 1 else 0) +
        (if t ≤ ∑ e : E, (-w e) * etaE q e ω then 1 else 0)) :=
    probE_mono hq fun ω => by
      have hneg : ∑ e : E, (-w e) * etaE q e ω = -(∑ e : E, w e * etaE q e ω) := by
        simp [Finset.sum_neg_distrib]
      rw [hneg]
      by_cases h : t ≤ |∑ e : E, w e * etaE q e ω|
      · rcases le_abs.mp h with hp | hn
        · rw [ite_eq_left h, ite_eq_left hp]; split_ifs <;> norm_num
        · rw [ite_eq_left h, ite_eq_left hn]; split_ifs <;> norm_num
      · rw [ite_eq_right h]; split_ifs <;> norm_num
  rw [probE_add] at hle; linarith

/-- Elementary helper: `∑_{s=l}^{ml} (Q^s / s!) * (s.choose l)^(2m) ≤ C_m^l * Q^(ml) / (ml)^(ml)`. -/
lemma chaos_sum_bound {l m : ℕ} {Q : ℝ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hQ_ge : (m * l : ℝ) ≤ Q) :
    ∑ s ∈ Finset.Icc l (m * l), (Q ^ s / (s.factorial : ℝ)) * ((s.choose l : ℝ) ^ (2 * m)) ≤
      ((6 * Real.exp 1 * (Real.exp 1 * (m : ℝ)) ^ 2) ^ m) ^ l * Q ^ (m * l) /
        ((m * l : ℝ) ^ (m * l)) := by
  have hml_pos : 0 < m * l := Nat.mul_pos hm hl
  have hQ_nn : 0 ≤ Q := le_trans (by positivity) hQ_ge
  have hstep : ∀ d : ℕ, d ≤ m * l →
      Q ^ (m * l - d) / ((m * l - d).factorial : ℝ) ≤ Q ^ (m * l) / ((m * l).factorial : ℝ) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : m * l - (d + 1) + 1 = m * l - d := by omega
      have hle_Q : ((m * l - d : ℕ) : ℝ) ≤ Q :=
        (by exact_mod_cast Nat.sub_le (m * l) d : ((m * l - d : ℕ) : ℝ) ≤ (m * l : ℝ)).trans hQ_ge
      have hmono : Q ^ (m * l - (d + 1)) / ((m * l - (d + 1)).factorial : ℝ) ≤
          Q ^ (m * l - d) / ((m * l - d).factorial : ℝ) := by
        rw [← h1, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have hf : (0 : ℝ) < ((m * l - (d + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have hsucc : (0 : ℝ) < ((m * l - (d + 1) + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hf (mul_pos hsucc hf)]
        have hle_Q' : ((m * l - (d + 1) + 1 : ℕ) : ℝ) ≤ Q := by rwa [h1]
        calc Q ^ (m * l - (d + 1)) * (((m * l - (d + 1) + 1 : ℕ) : ℝ) * ((m * l - (d + 1)).factorial : ℝ))
            = (Q ^ (m * l - (d + 1)) * ((m * l - (d + 1)).factorial : ℝ)) * ((m * l - (d + 1) + 1 : ℕ) : ℝ) := by ring
          _ ≤ (Q ^ (m * l - (d + 1)) * ((m * l - (d + 1)).factorial : ℝ)) * Q :=
              mul_le_mul_of_nonneg_left hle_Q' (mul_nonneg (pow_nonneg hQ_nn _) hf.le)
          _ = Q ^ (m * l - (d + 1)) * Q * ((m * l - (d + 1)).factorial : ℝ) := by ring
      exact hmono.trans (ih (by omega))
  have hterm_mono : ∀ s ∈ Finset.Icc l (m * l), Q ^ s / (s.factorial : ℝ) ≤
      Q ^ (m * l) / ((m * l).factorial : ℝ) := fun s hs => by
    have hle := (Finset.mem_Icc.mp hs).2
    have h := hstep (m * l - s) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hle] at h
  have hchoose_bd : ∀ s ∈ Finset.Icc l (m * l),
      (s.choose l : ℝ) ≤ (Real.exp 1 * (m : ℝ)) ^ l := fun s hs => by
    have hle : s ≤ m * l := (Finset.mem_Icc.mp hs).2
    have h1 : (s.choose l : ℝ) ≤ ((m * l).choose l : ℝ) := by exact_mod_cast Nat.choose_le_choose l hle
    have h2 : ((m * l).choose l : ℝ) ≤ ((m * l : ℝ) ^ l) / (l.factorial : ℝ) := by
      have hd' : ((m * l).choose l : ℝ) * (l.factorial : ℝ) ≤ ((m * l : ℝ) ^ l) := by
        calc ((m * l).choose l : ℝ) * (l.factorial : ℝ)
            = ((m * l).descFactorial l : ℝ) := by
              rw [mul_comm]; exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (m * l) l).symm
          _ ≤ ((m * l : ℝ) ^ l) := by exact_mod_cast Nat.descFactorial_le_pow (m * l) l
      exact (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos l)).mpr hd'
    have h3 : (l : ℝ) ^ l / (l.factorial : ℝ) ≤ Real.exp (l : ℝ) := pow_div_fact_le_exp
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
    have h4 : 1 / (l.factorial : ℝ) ≤ (Real.exp 1 / (l : ℝ)) ^ l := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one,
        div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos l) (pow_pos hl_pos l)]
      rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos l)] at h3; linarith
    refine h1.trans (h2.trans ?_)
    calc (m * l : ℝ) ^ l / (l.factorial : ℝ)
        = (m * l : ℝ) ^ l * (1 / (l.factorial : ℝ)) := by ring
      _ ≤ (m * l : ℝ) ^ l * (Real.exp 1 / (l : ℝ)) ^ l := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (Real.exp 1 * (m : ℝ)) ^ l := by
          rw [← mul_pow]; congr 1; field_simp
  have hfac_ml : 1 / ((m * l).factorial : ℝ) ≤ (Real.exp 1 / (m * l : ℝ)) ^ (m * l) := by
    have h3 : ((m * l : ℕ) : ℝ) ^ (m * l) / ((m * l).factorial : ℝ) ≤ Real.exp ((m * l : ℕ) : ℝ) :=
      pow_div_fact_le_exp
    rw [div_pow, ← Real.exp_nat_mul, mul_one,
      div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos _) (by positivity)]
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)] at h3
    push_cast at h3 ⊢; linarith
  have hcard : ((Finset.Icc l (m * l)).card : ℝ) ≤ (2 : ℝ) ^ (m * l) := by
    have h1 : (Finset.Icc l (m * l)).card ≤ m * l := by rw [Nat.card_Icc]; omega
    have h2 : m * l ≤ 2 ^ (m * l) := (Nat.lt_two_pow_self (n := m * l)).le
    exact_mod_cast h1.trans h2
  calc ∑ s ∈ Finset.Icc l (m * l), (Q ^ s / (s.factorial : ℝ)) * ((s.choose l : ℝ) ^ (2 * m))
      ≤ ∑ _s ∈ Finset.Icc l (m * l),
          (Q ^ (m * l) / ((m * l).factorial : ℝ)) * (((Real.exp 1 * (m : ℝ)) ^ l) ^ (2 * m)) :=
        Finset.sum_le_sum fun s hs => mul_le_mul (hterm_mono s hs)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (hchoose_bd s hs) (2 * m)) (by positivity) (by positivity)
    _ = ((Finset.Icc l (m * l)).card : ℝ) *
          (Q ^ (m * l) * (1 / ((m * l).factorial : ℝ)) * ((Real.exp 1 * (m : ℝ)) ^ 2) ^ (m * l)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; congr 1
        rw [← pow_mul, ← pow_mul, show l * (2 * m) = 2 * (m * l) by ring, pow_mul]; ring
    _ ≤ (2 : ℝ) ^ (m * l) *
          (Q ^ (m * l) * (Real.exp 1 / (m * l : ℝ)) ^ (m * l) * ((Real.exp 1 * (m : ℝ)) ^ 2) ^ (m * l)) := by
        refine mul_le_mul hcard (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac_ml (by positivity)) (by positivity)) (by positivity) (by positivity)
    _ = (2 * Real.exp 1 * (Real.exp 1 * (m : ℝ)) ^ 2) ^ (m * l) * Q ^ (m * l) /
          ((m * l : ℝ) ^ (m * l)) := by
        rw [div_pow, show (2 * Real.exp 1 * (Real.exp 1 * (m : ℝ)) ^ 2) ^ (m * l) =
          (2 : ℝ) ^ (m * l) * (Real.exp 1) ^ (m * l) * ((Real.exp 1 * (m : ℝ)) ^ 2) ^ (m * l) by
          rw [mul_pow, mul_pow]]; ring
    _ ≤ ((6 * Real.exp 1 * (Real.exp 1 * (m : ℝ)) ^ 2) ^ m) ^ l * Q ^ (m * l) /
          ((m * l : ℝ) ^ (m * l)) := by
        rw [← pow_mul]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1 * (m : ℝ))]) _)
          (by positivity)) (by positivity)

/-- Weighted `L¹` submultiplicativity for Dirichlet convolution. -/
lemma conv_weighted_L1_le {f g : ArithmeticFunction ℝ} {σ : ℝ} (_hσ : 0 ≤ σ)
    (hf : Summable (fun n : ℕ => |f n| / (n : ℝ) ^ σ))
    (hg : Summable (fun n : ℕ => |g n| / (n : ℝ) ^ σ)) :
    Summable (fun n : ℕ => |(f * g) n| / (n : ℝ) ^ σ) ∧
    ∑' n : ℕ, |(f * g) n| / (n : ℝ) ^ σ ≤
      (∑' n : ℕ, |f n| / (n : ℝ) ^ σ) * (∑' n : ℕ, |g n| / (n : ℝ) ^ σ) := by
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M, |(f * g) n| / (n : ℝ) ^ σ ≤
      (∑' x : ℕ, |f x| / (x : ℝ) ^ σ) * (∑' y : ℕ, |g y| / (y : ℝ) ^ σ) := fun M => by
    cases M with
    | zero => simp; exact mul_nonneg (tsum_nonneg fun _ => by positivity) (tsum_nonneg fun _ => by positivity)
    | succ M =>
      have hs : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hs, Finset.sum_insert (by simp), show (f * g) 0 = 0 from (f * g).map_zero, abs_zero, zero_div, zero_add]
      have htri : ∑ n ∈ Finset.Icc 1 M, |(f * g) n| / (n : ℝ) ^ σ ≤
          ∑ x ∈ (Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal,
            (|f x.2.1| / (x.2.1 : ℝ) ^ σ) * (|g x.2.2| / (x.2.2 : ℝ) ^ σ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [ArithmeticFunction.mul_apply]
        refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
        rw [Finset.sum_div]; refine Finset.sum_le_sum fun p hp => ?_
        rw [abs_mul, ← (Nat.mem_divisorsAntidiagonal.mp hp).1,
          Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        ring_nf; exact le_rfl
      have hbox : ∑ x ∈ (Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal,
            (|f x.2.1| / (x.2.1 : ℝ) ^ σ) * (|g x.2.2| / (x.2.2 : ℝ) ^ σ) ≤
          (∑ a ∈ Finset.Icc 1 M, |f a| / (a : ℝ) ^ σ) *
          (∑ b ∈ Finset.Icc 1 M, |g b| / (b : ℝ) ^ σ) := by
        calc _ = ∑ y ∈ ((Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal).image (fun x => x.2),
                (|f y.1| / (y.1 : ℝ) ^ σ) * (|g y.2| / (y.2 : ℝ) ^ σ) := by
              rw [Finset.sum_image]
              intro ⟨n1, a1, b1⟩ h1 ⟨n2, a2, b2⟩ h2 heq
              dsimp only at heq
              have ha : a1 = a2 := congrArg Prod.fst heq
              have hb : b1 = b2 := congrArg Prod.snd heq
              subst ha; subst hb
              have hn : n1 = n2 :=
                (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h1).2).1.symm.trans
                  (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h2).2).1
              cases hn; rfl
          _ ≤ ∑ y ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
                (|f y.1| / (y.1 : ℝ) ^ σ) * (|g y.2| / (y.2 : ℝ) ^ σ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun _ _ _ => by positivity)
              rcases Finset.mem_image.mp hy with ⟨⟨n, a, b⟩, hx, rfl⟩
              have ⟨hn, hd⟩ := Finset.mem_sigma.mp hx
              have ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hd
              have ha0 : 0 < a := Nat.pos_of_ne_zero fun h0 => hne (by rw [← hmul, h0, zero_mul])
              have hb0 : 0 < b := Nat.pos_of_ne_zero fun h0 => hne (by rw [← hmul, h0, mul_zero])
              exact Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨ha0, le_trans (Nat.le_mul_of_pos_right a hb0) (hmul.symm ▸ (Finset.mem_Icc.mp hn).2)⟩,
                 Finset.mem_Icc.mpr ⟨hb0, le_trans (Nat.le_mul_of_pos_left b ha0) (hmul.symm ▸ (Finset.mem_Icc.mp hn).2)⟩⟩
          _ = _ := by
              rw [Finset.sum_product, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by
                dsimp only; exact (Finset.mul_sum _ _ _).symm
      exact htri.trans (hbox.trans (mul_le_mul
        (hf.sum_le_tsum _ fun _ _ => by positivity)
        (hg.sum_le_tsum _ fun _ _ => by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)
        (tsum_nonneg fun _ => by positivity)))
  have hsum := summable_of_sum_range_le (fun _ => by positivity) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- Helper: finite `L¹` bound for `hSqf`. -/
lemma hSqf_weighted_L1_le {E : Type*} [Fintype E] {m : E → ℕ} (hm : ∀ e, 2 ≤ m e)
    (sgn : E → ℝ) (hsgn : ∀ e, |sgn e| = 1) (ω : E → Bool) {σ : ℝ} (hσ : 0 ≤ σ) :
    Summable (fun n : ℕ => |hSqf m sgn ω n| / (n : ℝ) ^ σ) ∧
    ∑' n : ℕ, |hSqf m sgn ω n| / (n : ℝ) ^ σ ≤
      ∏ e : E, (1 + (if ω e then (m e : ℝ) ^ (-σ) else 0)) := by
  have hfin : ∀ S : Finset E,
      Summable (fun n : ℕ => |(S.prod (fun e => sqfFactor (m e) (if ω e then sgn e else 0))) n| / (n : ℝ) ^ σ) ∧
      ∑' n : ℕ, |(S.prod (fun e => sqfFactor (m e) (if ω e then sgn e else 0))) n| / (n : ℝ) ^ σ ≤
        ∏ e ∈ S, (1 + (if ω e then (m e : ℝ) ^ (-σ) else 0)) := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      have hsupp : ∀ n : ℕ, n ∉ ({1} : Finset ℕ) →
          |((1 : ArithmeticFunction ℝ) n)| / (n : ℝ) ^ σ = 0 := fun n hn => by
        simp only [Finset.mem_singleton] at hn; rw [ArithmeticFunction.one_apply_ne hn]; simp
      refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
      simp only [Finset.prod_empty]; rw [tsum_eq_sum hsupp]; simp
    | @insert a U ha ih =>
      have hm1 : 1 ≤ m a := by have := hm a; omega
      have hne1 : m a ≠ 1 := by have := hm a; omega
      have hsupp : ∀ n : ℕ, n ∉ ({1, m a} : Finset ℕ) →
          |sqfFactor (m a) (if ω a then sgn a else 0) n| / (n : ℝ) ^ σ = 0 := fun n hn => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [sqfFactor_apply hm1, ite_eq_right hn.1, ite_eq_right hn.2]; simp
      have hsum_a : Summable (fun n : ℕ => |sqfFactor (m a) (if ω a then sgn a else 0) n| / (n : ℝ) ^ σ) :=
        summable_of_ne_finset_zero hsupp
      have hval_a : ∑' n : ℕ, |sqfFactor (m a) (if ω a then sgn a else 0) n| / (n : ℝ) ^ σ =
          1 + (if ω a then (m a : ℝ) ^ (-σ) else 0) := by
        rw [tsum_eq_sum hsupp, Finset.sum_pair hne1.symm, sqfFactor_apply hm1, sqfFactor_apply hm1,
          ite_eq_left rfl, ite_eq_right hne1, ite_eq_left rfl]
        cases ω a <;> simp [hsgn a, one_div, Real.rpow_neg (Nat.cast_nonneg _)]
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ⟨hs, hbd⟩ := conv_weighted_L1_le hσ hsum_a ih.1
      refine ⟨hs, hbd.trans ?_⟩
      rw [hval_a]; exact mul_le_mul_of_nonneg_left ih.2 (by positivity)
  exact hfin Finset.univ

/-- Combine `h_sqf` and `h_pa` floor errors with `h_pa` on the outside (pulling out `B_{0,0}`). -/
lemma combine_sqf_pa_floor_err {h_sqf h_pa : ArithmeticFunction ℝ} {H_sqf1 H_pa1 η_sqf η_pa X0 y : ℝ}
    (hH_inv : H_sqf1 * H_pa1 = 1) (hH_bd : |H_sqf1| ≤ 2)
    (hH_pa_eq : H_pa1 = ∑' d : ℕ, h_pa d / (d : ℝ))
    (h_pa1 : h_pa 1 = 1) (h_sqf1 : h_sqf 1 = 1)
    (hX0 : 1 ≤ X0)
    (h_pa_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < X0 → h_pa n = 0)
    (h_sqf_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < X0 → h_sqf n = 0)
    (hpa_sum : Summable (fun n : ℕ => |h_pa n| / (n : ℝ) ^ ((1:ℝ)/100)))
    (hpa_tail : ∑' n : ℕ, (if 2 ≤ n then |h_pa n| / (n : ℝ) ^ ((1:ℝ)/100) else 0) ≤ η_pa)
    (hη_sqf : 0 ≤ η_sqf) (hη_pa : 0 ≤ η_pa)
    (hsqf_err : ∀ z : ℝ, 1 ≤ z →
      |(∑ m ∈ Finset.Icc 1 ⌊z⌋₊, h_sqf m * (⌊z / (m : ℝ)⌋₊ : ℝ)) - z * H_sqf1 - ((⌊z⌋₊ : ℝ) - z)| ≤
        η_sqf * z ^ ((1:ℝ)/100))
    (hy : 1 ≤ y) :
    |(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (h_sqf * h_pa) n * (⌊y / (n : ℝ)⌋₊ : ℝ)) - (⌊y⌋₊ : ℝ)| ≤
      (η_sqf * (1 + η_pa) + 3 * η_pa) * y ^ ((1:ℝ)/100) := by
  by_cases hsmall : y < X0
  · have heq : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (h_sqf * h_pa) n * (⌊y / (n : ℝ)⌋₊ : ℝ) = (⌊y⌋₊ : ℝ) := by
      have hmem : 1 ∈ Finset.Icc 1 ⌊y⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor hy⟩
      rw [Finset.sum_eq_single 1]
      · rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
          h_sqf1, h_pa1]; simp
      · intro n hn hne
        have ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
        have hnX : (n : ℝ) < X0 := lt_of_le_of_lt ((by exact_mod_cast hn2 : (n : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le (by linarith))) hsmall
        have hz : (h_sqf * h_pa) n = 0 := by
          rw [ArithmeticFunction.mul_apply]
          refine Finset.sum_eq_zero fun p hp => ?_
          have ⟨hmul, hne0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          have hp1 : 0 < p.1 := Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hmul, h0, zero_mul])
          have hp2 : 0 < p.2 := Nat.pos_of_ne_zero fun h0 => hne0 (by rw [← hmul, h0, mul_zero])
          by_cases h1 : p.1 = 1
          · have hp2_eq : p.2 = n := by rw [h1, one_mul] at hmul; exact hmul
            rw [hp2_eq, h_pa_zero n (by omega) hnX, mul_zero]
          · have hlt1 : (p.1 : ℝ) < X0 :=
              lt_of_le_of_lt (by exact_mod_cast (Nat.le_mul_of_pos_right p.1 hp2 |>.trans_eq hmul)) hnX
            rw [h_sqf_zero p.1 (by omega) hlt1, zero_mul]
        rw [hz, zero_mul]
      · intro h; exact absurd hmem h
    rw [heq, sub_self, abs_zero]; positivity
  · push Not at hsmall
    have hy0 : 0 < y := by linarith
    have hflip : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (h_sqf * h_pa) n * (⌊y / (n : ℝ)⌋₊ : ℝ) =
        ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d * ∑ m ∈ Finset.Icc 1 ⌊y / (d : ℝ)⌋₊,
          h_sqf m * (⌊(y / (d : ℝ)) / (m : ℝ)⌋₊ : ℝ) := by
      rw [mul_comm h_sqf h_pa]
      trans ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ∑ p ∈ n.divisorsAntidiagonal, h_pa p.1 * h_sqf p.2 * (⌊y / (n : ℝ)⌋₊ : ℝ)
      · exact Finset.sum_congr rfl fun n _ => by rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
      rw [Finset.sum_sigma']; symm
      conv_lhs => arg 2; ext d; rw [Finset.mul_sum]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, (p.1, p.2)⟩) ?_ ?_ ?_ ?_
      · intro ⟨d, m⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        have hdm : d * m ≤ ⌊y⌋₊ := Nat.le_floor (by
          have := (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast (by omega : 0 < d))).mp
            ((by exact_mod_cast hp.2.2 : (m : ℝ) ≤ ⌊y / (d : ℝ)⌋₊).trans (Nat.floor_le (by positivity)))
          push_cast; linarith)
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdm⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by nlinarith⟩⟩
      · intro ⟨d1, m1⟩ _ ⟨d2, m2⟩ _ heq
        have h2 := eq_of_heq (Sigma.mk.inj heq).2
        exact Sigma.ext (congrArg Prod.fst h2) (heq_of_eq (congrArg Prod.snd h2))
      · intro ⟨n, d, m⟩ h
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at h
        have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => h.2.2 (by rw [← h.2.1, h0, zero_mul])
        have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => h.2.2 (by rw [← h.2.1, h0, mul_zero])
        have hdm : (d * m : ℝ) ≤ y := by
          have : (n : ℝ) ≤ y := (by exact_mod_cast h.1.2 : (n : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le hy0.le)
          have hcast : (d * m : ℝ) = n := by exact_mod_cast h.2.1
          linarith
        refine ⟨⟨d, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, le_trans (Nat.le_mul_of_pos_right d hm0) (h.2.1 ▸ h.1.2)⟩,
          Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ((le_div_iff₀ (show (0:ℝ) < d by exact_mod_cast hd0)).mpr (by linarith))⟩⟩,
          by simp [h.2.1]⟩
      · intro ⟨d, m⟩ _; dsimp only; rw [div_div, mul_assoc]; push_cast; rfl
    have hpa_sum_div : Summable (fun d : ℕ => h_pa d / (d : ℝ)) :=
      Summable.of_norm_bounded (g := fun d : ℕ => |h_pa d| / (d : ℝ) ^ ((1:ℝ)/100)) hpa_sum fun d => by
        rw [Real.norm_eq_abs, abs_div, show |(d : ℝ)| = d from abs_of_nonneg (Nat.cast_nonneg d)]
        by_cases hd0 : d = 0
        · subst hd0; simp
        · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd0
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (by simpa using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1:ℝ)/100 ≤ 1))
    have hpa_tail_sum : Summable (fun n : ℕ => if 2 ≤ n then |h_pa n| / (n : ℝ) ^ ((1:ℝ)/100) else 0) :=
      hpa_sum.of_nonneg_of_le
        (fun n => by split_ifs <;> [exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _); exact le_rfl])
        (fun n => by split_ifs <;> [exact le_rfl; exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)])
    have hfl1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor hy
    have htail_split : H_pa1 = (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d / (d : ℝ)) +
        ∑' d : ℕ, (if ⌊y⌋₊ < d then h_pa d / (d : ℝ) else 0) := by
      rw [hH_pa_eq]
      have hhead := hpa_sum_div.sum_add_tsum_nat_add (⌊y⌋₊ + 1)
      have hrange : ∑ d ∈ Finset.range (⌊y⌋₊ + 1), h_pa d / (d : ℝ) = ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d / (d : ℝ) := by
        have hs : Finset.range (⌊y⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊y⌋₊) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hs, Finset.sum_insert (by simp), show h_pa 0 = 0 from h_pa.map_zero, zero_div, zero_add]
      have htail_eq : ∑' d : ℕ, h_pa (d + (⌊y⌋₊ + 1)) / ((d + (⌊y⌋₊ + 1) : ℕ) : ℝ) =
          ∑' d : ℕ, (if ⌊y⌋₊ < d then h_pa d / (d : ℝ) else 0) := by
        symm
        have hsplit0 := (Summable.of_norm_bounded (g := fun d : ℕ => ‖h_pa d / (d : ℝ)‖) hpa_sum_div.norm
          (f := fun d => if ⌊y⌋₊ < d then h_pa d / (d : ℝ) else 0)
          fun d => by split_ifs <;> [exact le_rfl; exact by rw [norm_zero]; exact norm_nonneg _]).sum_add_tsum_nat_add (⌊y⌋₊ + 1)
        rw [← hsplit0, Finset.sum_eq_zero (fun d hd => by
          rw [Finset.mem_range] at hd; rw [ite_eq_right (by omega)]), zero_add]
        refine tsum_congr fun d => by rw [ite_eq_left (by omega)]
      rw [← hhead, hrange, htail_eq]
    have h1_term : ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d * ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ)) =
        ((⌊y⌋₊ : ℝ) - y) + ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, if 2 ≤ d then h_pa d * ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ)) else 0 := by
      have hmem1 : 1 ∈ Finset.Icc 1 ⌊y⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, hfl1⟩
      rw [← Finset.add_sum_erase _ _ hmem1, h_pa1, Nat.cast_one, div_one, one_mul]
      congr 1; rw [← Finset.add_sum_erase _ _ hmem1]; simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun d hd => by
        have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
        have hd_ge : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_erase.mp hd).2).1
        rw [ite_eq_left (by omega)]
    have hdecomp : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (h_sqf * h_pa) n * (⌊y / (n : ℝ)⌋₊ : ℝ)) - (⌊y⌋₊ : ℝ) =
        (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d *
          ((∑ m ∈ Finset.Icc 1 ⌊y / (d : ℝ)⌋₊, h_sqf m * (⌊(y / (d : ℝ)) / (m : ℝ)⌋₊ : ℝ)) -
            (y / (d : ℝ)) * H_sqf1 - ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ)))) +
        (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, if 2 ≤ d then h_pa d * ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ)) else 0) -
        y * H_sqf1 * ∑' d : ℕ, (if ⌊y⌋₊ < d then h_pa d / (d : ℝ) else 0) := by
      have hy_eq : (y : ℝ) = y * H_sqf1 * H_pa1 := by rw [mul_assoc, hH_inv, mul_one]
      have hmid : ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d * ((y / (d : ℝ)) * H_sqf1) =
          y * H_sqf1 * ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      have hsum_eq : ∑ d ∈ Finset.Icc 1 ⌊y⌋₊,
          (h_pa d * ((∑ m ∈ Finset.Icc 1 ⌊y / (d : ℝ)⌋₊, h_sqf m * (⌊(y / (d : ℝ)) / (m : ℝ)⌋₊ : ℝ)) -
            (y / (d : ℝ)) * H_sqf1 - ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ)))) =
          (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d * ∑ m ∈ Finset.Icc 1 ⌊y / (d : ℝ)⌋₊, h_sqf m * (⌊(y / (d : ℝ)) / (m : ℝ)⌋₊ : ℝ)) -
          (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d * ((y / (d : ℝ)) * H_sqf1)) -
          (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d * ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ))) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [htail_split, mul_add] at hy_eq
      rw [hflip, hsum_eq, hmid, h1_term]
      linarith [hy_eq]
    have hE1 : |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d *
        ((∑ m ∈ Finset.Icc 1 ⌊y / (d : ℝ)⌋₊, h_sqf m * (⌊(y / (d : ℝ)) / (m : ℝ)⌋₊ : ℝ)) -
          (y / (d : ℝ)) * H_sqf1 - ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ)))| ≤
        η_sqf * (1 + η_pa) * y ^ ((1:ℝ)/100) := by
      calc _ ≤ ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, |h_pa d| * (η_sqf * (y / (d : ℝ)) ^ ((1:ℝ)/100)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
            rw [abs_mul]; refine mul_le_mul_of_nonneg_left (hsqf_err (y / (d : ℝ)) ?_) (abs_nonneg _)
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            exact (one_le_div (by exact_mod_cast hd1)).mpr
              ((by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le hy0.le))
        _ = η_sqf * y ^ ((1:ℝ)/100) * ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, |h_pa d| / (d : ℝ) ^ ((1:ℝ)/100) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Real.div_rpow hy0.le (Nat.cast_nonneg d)]; ring
        _ ≤ η_sqf * y ^ ((1:ℝ)/100) * (1 + η_pa) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hmem1 : 1 ∈ Finset.Icc 1 ⌊y⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, hfl1⟩
            rw [← Finset.add_sum_erase _ _ hmem1, h_pa1]; simp only [abs_one, Nat.cast_one, Real.one_rpow, div_one]
            have hrest : ∑ d ∈ (Finset.Icc 1 ⌊y⌋₊).erase 1, |h_pa d| / (d : ℝ) ^ ((1:ℝ)/100) ≤ η_pa := by
              refine (Finset.sum_le_sum fun d hd => ?_).trans
                ((hpa_tail_sum.sum_le_tsum _ fun _ _ => by split_ifs <;> positivity).trans hpa_tail)
              have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
              have hd_ge : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_erase.mp hd).2).1
              rw [ite_eq_left (by omega)]
            linarith
        _ = _ := by ring
    have hE2 : |∑ d ∈ Finset.Icc 1 ⌊y⌋₊, if 2 ≤ d then h_pa d * ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ)) else 0| ≤
        η_pa * y ^ ((1:ℝ)/100) := by
      calc _ ≤ ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, (if 2 ≤ d then |h_pa d| / (d : ℝ) ^ ((1:ℝ)/100) else 0) * y ^ ((1:ℝ)/100) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
            by_cases hd2 : 2 ≤ d
            · rw [ite_eq_left hd2, ite_eq_left hd2, abs_mul]
              refine (mul_le_mul_of_nonneg_left (abs_floor_sub_le_rpow (by positivity)) (abs_nonneg _)).trans_eq ?_
              rw [Real.div_rpow hy0.le (Nat.cast_nonneg d)]; ring
            · simp [hd2]
        _ = (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, if 2 ≤ d then |h_pa d| / (d : ℝ) ^ ((1:ℝ)/100) else 0) * y ^ ((1:ℝ)/100) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ η_pa * y ^ ((1:ℝ)/100) := mul_le_mul_of_nonneg_right
            ((hpa_tail_sum.sum_le_tsum _ fun _ _ => by split_ifs <;> positivity).trans hpa_tail) (by positivity)
    have hE3 : |y * H_sqf1 * ∑' d : ℕ, (if ⌊y⌋₊ < d then h_pa d / (d : ℝ) else 0)| ≤
        2 * η_pa * y ^ ((1:ℝ)/100) := by
      have ht_sum : Summable (fun d : ℕ => if ⌊y⌋₊ < d then |h_pa d| / (d : ℝ) else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun d => by
            split_ifs
            · rw [Real.norm_eq_abs, abs_div, show |(d : ℝ)| = d from abs_of_nonneg (Nat.cast_nonneg d)]
            · exact norm_nonneg _)
          hpa_sum_div.norm
      have ht_norm_sum : Summable (fun d : ℕ => ‖if ⌊y⌋₊ < d then h_pa d / (d : ℝ) else 0‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun d => by
            split_ifs
            · rw [Real.norm_eq_abs, abs_div, show |(d : ℝ)| = d from abs_of_nonneg (Nat.cast_nonneg d)]
            · rw [norm_zero]) ht_sum
      have ht_bd : |∑' d : ℕ, (if ⌊y⌋₊ < d then h_pa d / (d : ℝ) else 0)| ≤ y ^ (-(99:ℝ)/100) * η_pa := by
        calc _ ≤ ∑' d : ℕ, ‖if ⌊y⌋₊ < d then h_pa d / (d : ℝ) else 0‖ := norm_tsum_le_tsum_norm ht_norm_sum
          _ ≤ ∑' d : ℕ, y ^ (-(99:ℝ)/100) * (if 2 ≤ d then |h_pa d| / (d : ℝ) ^ ((1:ℝ)/100) else 0) := by
              refine ht_norm_sum.tsum_le_tsum (fun d => ?_) (hpa_tail_sum.mul_left _)
              by_cases hgt : ⌊y⌋₊ < d
              · have hd2 : 2 ≤ d := by omega
                have hdy : y ≤ (d : ℝ) := (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast hgt)
                have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
                rw [ite_eq_left hgt, ite_eq_left hd2, Real.norm_eq_abs, abs_div, show |(d : ℝ)| = d from abs_of_nonneg hdpos.le]
                have hpow : (d : ℝ) = (d : ℝ) ^ ((99:ℝ)/100) * (d : ℝ) ^ ((1:ℝ)/100) := by
                  rw [← Real.rpow_add hdpos]; norm_num
                have hinv : ((d : ℝ) ^ ((99:ℝ)/100))⁻¹ ≤ y ^ (-(99:ℝ)/100) := by
                  rw [show (-(99:ℝ)/100 : ℝ) = -((99:ℝ)/100) by ring, Real.rpow_neg hy0.le]
                  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hy0.le hdy (by norm_num))
                calc |h_pa d| / (d : ℝ) = ((d : ℝ) ^ ((99:ℝ)/100))⁻¹ * (|h_pa d| / (d : ℝ) ^ ((1:ℝ)/100)) := by
                      have h4ne : (d : ℝ) ^ ((99:ℝ)/100) ≠ 0 := (Real.rpow_pos_of_pos hdpos _).ne'
                      have h1ne : (d : ℝ) ^ ((1:ℝ)/100) ≠ 0 := (Real.rpow_pos_of_pos hdpos _).ne'
                      conv_lhs => rw [hpow]
                      field_simp
                  _ ≤ y ^ (-(99:ℝ)/100) * (|h_pa d| / (d : ℝ) ^ ((1:ℝ)/100)) :=
                      mul_le_mul_of_nonneg_right hinv (by positivity)
              · simp [hgt]; split_ifs <;> positivity
          _ = y ^ (-(99:ℝ)/100) * ∑' d : ℕ, (if 2 ≤ d then |h_pa d| / (d : ℝ) ^ ((1:ℝ)/100) else 0) := tsum_mul_left
          _ ≤ y ^ (-(99:ℝ)/100) * η_pa := mul_le_mul_of_nonneg_left hpa_tail (by positivity)
      rw [abs_mul, abs_mul, abs_of_pos hy0]
      have hy_pow : y * y ^ (-(99:ℝ)/100) = y ^ ((1:ℝ)/100) := by
        calc y * y ^ (-(99:ℝ)/100) = y ^ (1 : ℝ) * y ^ (-(99:ℝ)/100) := by rw [Real.rpow_one]
          _ = y ^ ((1:ℝ)/100) := by rw [← Real.rpow_add hy0]; norm_num
      calc y * |H_sqf1| * |∑' d : ℕ, (if ⌊y⌋₊ < d then h_pa d / (d : ℝ) else 0)|
          ≤ y * 2 * (y ^ (-(99:ℝ)/100) * η_pa) := mul_le_mul (mul_le_mul_of_nonneg_left hH_bd hy0.le) ht_bd (abs_nonneg _) (by positivity)
        _ = 2 * η_pa * (y * y ^ (-(99:ℝ)/100)) := by ring
        _ = 2 * η_pa * y ^ ((1:ℝ)/100) := by rw [hy_pow]
    rw [hdecomp]
    have htri := abs_add_le
      ((∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d *
        ((∑ m ∈ Finset.Icc 1 ⌊y / (d : ℝ)⌋₊, h_sqf m * (⌊(y / (d : ℝ)) / (m : ℝ)⌋₊ : ℝ)) -
          (y / (d : ℝ)) * H_sqf1 - ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ)))) +
       (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, if 2 ≤ d then h_pa d * ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ)) else 0))
      (-(y * H_sqf1 * ∑' d : ℕ, (if ⌊y⌋₊ < d then h_pa d / (d : ℝ) else 0)))
    have htri2 := abs_add_le
      (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, h_pa d *
        ((∑ m ∈ Finset.Icc 1 ⌊y / (d : ℝ)⌋₊, h_sqf m * (⌊(y / (d : ℝ)) / (m : ℝ)⌋₊ : ℝ)) -
          (y / (d : ℝ)) * H_sqf1 - ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ))))
      (∑ d ∈ Finset.Icc 1 ⌊y⌋₊, if 2 ≤ d then h_pa d * ((⌊y / (d : ℝ)⌋₊ : ℝ) - y / (d : ℝ)) else 0)
    rw [abs_neg] at htri; rw [sub_eq_add_neg]; linarith

/-- Verified bundle of data produced for block `k`. -/
structure BlockData (k prev_end : ℕ) (B1_prev : ℝ) (avoid : ℕ → Prop) where
  K : ℕ
  δ : ℝ
  ω : BlkIdx K → Bool
  p0_s : Finset ℕ
  m_tail : ℕ → ℕ
  L_blk : ℂ → ℂ
  η_blk : ℝ
  hδ : δ = 1 / ((k : ℝ) + 10)
  hK_exp : Real.exp 20000 ≤ (K : ℝ)
  hgap : 9 * prev_end < ⌊(1 / 8 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5)⌋₊
  hprev_le : max 2 k ≤ 9 * K ^ 2
  hη_nn : 0 ≤ η_blk
  hη_small : η_blk * max 1 B1_prev ≤ (1 / 2 : ℝ) ^ (k + 2)
  hp0_card : p0_s.card ≤ 1
  hp0_props : ∀ p ∈ p0_s, Nat.Prime p ∧ Odd p ∧
    (1 / 8 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ∧ p ≤ K ^ 2 / 20
  hm_props : ∀ j, Even (m_tail j) ∧ 4 ≤ m_tail j ∧ ¬avoid (m_tail j)
  hm0_ge : (1 / 8 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) ≤ (m_tail 0 : ℝ)
  hm_double : ∀ j, 2 * m_tail j ≤ m_tail (j + 1)
  htv_sum : ((k + 1 : ℕ) : ℝ) / 16 * (9 * ((K ^ 2 : ℕ) : ℝ)) ^ ((1:ℝ)/50) ≤
    ∑ p ∈ (Q1Set K).filter (fun p => ∃ p' : ↥(Q1Set K), p'.1 = p ∧ ω (Sum.inr p') = true),
      Real.log (p : ℝ)
  hblk_one : (hSqf (mBlk K) (sgnBlk K) ω *
    hPow2 (((Finset.univ : Finset (↥(QaSet K ×ˢ QbSet K))).filter (fun ab => ω (Sum.inl ab) = true)).image
      (fun ab => ab.1.1 * ab.1.2)) *
    ((p0_s.prod muAF) * hTail m_tail)) 1 = 1
  hblk_zero : ∀ n : ℕ, 2 ≤ n → (n : ℝ) < (1 / 8 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5) →
    (hSqf (mBlk K) (sgnBlk K) ω *
      hPow2 (((Finset.univ : Finset (↥(QaSet K ×ˢ QbSet K))).filter (fun ab => ω (Sum.inl ab) = true)).image
        (fun ab => ab.1.1 * ab.1.2)) *
      ((p0_s.prod muAF) * hTail m_tail)) n = 0
  hblk_L1_sum : Summable (fun n : ℕ =>
    |(hSqf (mBlk K) (sgnBlk K) ω *
      hPow2 (((Finset.univ : Finset (↥(QaSet K ×ˢ QbSet K))).filter (fun ab => ω (Sum.inl ab) = true)).image
        (fun ab => ab.1.1 * ab.1.2)) *
      ((p0_s.prod muAF) * hTail m_tail)) n| / (n : ℝ) ^ ((1:ℝ)/100))
  hblk_L1_one : ∑' n : ℕ,
    |(hSqf (mBlk K) (sgnBlk K) ω *
      hPow2 (((Finset.univ : Finset (↥(QaSet K ×ˢ QbSet K))).filter (fun ab => ω (Sum.inl ab) = true)).image
        (fun ab => ab.1.1 * ab.1.2)) *
      ((p0_s.prod muAF) * hTail m_tail)) n| / (n : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ (k + 2)
  hblk_floor_err : ∀ y : ℝ, 1 ≤ y →
    |(∑ m ∈ Finset.Icc 1 ⌊y⌋₊,
        (hSqf (mBlk K) (sgnBlk K) ω *
          hPow2 (((Finset.univ : Finset (↥(QaSet K ×ˢ QbSet K))).filter (fun ab => ω (Sum.inl ab) = true)).image
            (fun ab => ab.1.1 * ab.1.2)) *
          ((p0_s.prod muAF) * hTail m_tail)) m * (⌊y / (m : ℝ)⌋₊ : ℝ)) - (⌊y⌋₊ : ℝ)| ≤
      η_blk * y ^ ((1:ℝ)/100)
  hblk_LS : ∀ s : ℂ, 1 / 100 < s.re →
    LSeriesSummable (fun n => ((hSqf (mBlk K) (sgnBlk K) ω *
      hPow2 (((Finset.univ : Finset (↥(QaSet K ×ˢ QbSet K))).filter (fun ab => ω (Sum.inl ab) = true)).image
        (fun ab => ab.1.1 * ab.1.2)) *
      ((p0_s.prod muAF) * hTail m_tail)) n : ℂ)) s ∧
    LSeries (fun n => ((hSqf (mBlk K) (sgnBlk K) ω *
      hPow2 (((Finset.univ : Finset (↥(QaSet K ×ˢ QbSet K))).filter (fun ab => ω (Sum.inl ab) = true)).image
        (fun ab => ab.1.1 * ab.1.2)) *
      ((p0_s.prod muAF) * hTail m_tail)) n : ℂ)) s = Complex.exp (L_blk s) ∧
    AnalyticAt ℂ (fun z => Complex.exp (L_blk z)) s
  hblk_L_box : ∀ s : ℂ, 1 / 100 + δ < s.re → s.re < (k : ℝ) + 2 → |s.im| < (k : ℝ) + 2 →
    AnalyticAt ℂ L_blk s ∧ ‖L_blk s‖ ≤ (1 / 2 : ℝ) ^ (k + 2)

end BH04
end
