import Mathlib
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate

/- Source: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields
   and Finitely Generated Subrings, Section 6 (53bd725dcc), equations (32) to (34).
   The finite place branch. The local estimate at a finite place is applied with
   the exponent bound B = max 1 (2 c h(x)). A choice of the auxiliary parameter
   delta removes the second term, the self referential logarithm is absorbed
   by log t <= t - 1, and the resulting explicit constants are compared with
   the majorant of Gyory 2019, Theorem A, by elementary estimates
   (log t <= t / e, (n-1)! e^(n-1) <= n^n). -/

namespace ExFLB

open Real

lemma log_le_div_exp {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / Real.exp 1 by positivity)
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma log_le_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos hx; linarith

lemma le_exp_self (x : ℝ) : x ≤ Real.exp x := by
  have := Real.add_one_le_exp x; linarith

/-- An elementary upper bound for the factorial. -/
lemma factorial_mul_exp_le (n : ℕ) :
    (n.factorial : ℝ) * Real.exp n ≤ ((n : ℝ) + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    -- exp 1 ≤ ((n+2)/(n+1))^(n+2)
    have key : Real.exp 1 * ((n : ℝ) + 1) ^ (n + 2) ≤ ((n : ℝ) + 2) ^ (n + 2) := by
      have hr : (0 : ℝ) < ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
      have hlog : 1 ≤ ((n + 2 : ℕ) : ℝ) * Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
        have h1 := Real.one_sub_inv_le_log_of_pos hr
        rw [inv_div] at h1
        have h2 : 1 - ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) := by
          field_simp; ring
        rw [h2] at h1
        push_cast
        have h3 : ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) = 1 := by field_simp
        nlinarith
      have hpow : Real.exp 1 ≤ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) := by
        rw [← Real.exp_log (pow_pos hr (n + 2)), Real.log_pow]
        exact Real.exp_le_exp.mpr hlog
      rw [div_pow] at hpow
      rwa [le_div_iff₀ (pow_pos hn _)] at hpow
    rw [Nat.factorial_succ]
    push_cast
    have e1 : Real.exp ((n : ℝ) + 1) = Real.exp n * Real.exp 1 := Real.exp_add _ _
    rw [e1]
    calc ((n : ℝ) + 1) * (n.factorial : ℝ) * (Real.exp n * Real.exp 1)
        = ((n : ℝ) + 1) * Real.exp 1 * ((n.factorial : ℝ) * Real.exp n) := by ring
      _ ≤ ((n : ℝ) + 1) * Real.exp 1 * (((n : ℝ) + 1) ^ (n + 1)) := by gcongr
      _ = Real.exp 1 * ((n : ℝ) + 1) ^ (n + 2) := by ring
      _ ≤ ((n : ℝ) + 2) ^ (n + 2) := key
      _ = ((n : ℝ) + 1 + 1) ^ (n + 1 + 1) := by ring

/-- The factorial bound in the shape used for the parameter `a`. -/
lemma factorial_sq_bound (s : ℕ) (hs : 1 ≤ s) :
    (((s - 1).factorial : ℝ)) ^ 2 * Real.exp 1 ^ (2 * s + 2) ≤ (s : ℝ) ^ (2 * s) * Real.exp 1 ^ 4 := by
  have h := factorial_mul_exp_le (s - 1)
  have hc : ((s - 1 : ℕ) : ℝ) + 1 = s := by
    rw [Nat.cast_sub hs]; push_cast; ring
  rw [hc, Nat.sub_add_cancel hs] at h
  have hexp : Real.exp ((s - 1 : ℕ) : ℝ) ^ 2 * Real.exp 1 ^ 4 = Real.exp 1 ^ (2 * s + 2) := by
    rw [← Real.exp_one_pow, ← pow_mul, ← pow_add]
    congr 1
    omega
  have h2 : ((((s - 1).factorial : ℝ)) * Real.exp ((s - 1 : ℕ) : ℝ)) ^ 2 ≤ ((s : ℝ) ^ s) ^ 2 := by
    gcongr
  calc (((s - 1).factorial : ℝ)) ^ 2 * Real.exp 1 ^ (2 * s + 2)
      = ((((s - 1).factorial : ℝ)) * Real.exp ((s - 1 : ℕ) : ℝ)) ^ 2 * Real.exp 1 ^ 4 := by
        rw [← hexp]; ring
    _ ≤ ((s : ℝ) ^ s) ^ 2 * Real.exp 1 ^ 4 := by gcongr
    _ = (s : ℝ) ^ (2 * s) * Real.exp 1 ^ 4 := by rw [← pow_mul, mul_comm s 2]

end ExFLB

namespace ExFLB
open Real

lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

lemma sixteen_le_exp_three : (16 : ℝ) ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (16 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := by gcongr

lemma nat_le_exp (n : ℕ) : (n : ℝ) ≤ Real.exp n := le_exp_self _

lemma pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (n * x) := by
  calc x ^ n ≤ Real.exp x ^ n := by gcongr; exact le_exp_self x
    _ = Real.exp (n * x) := by rw [← Real.exp_nat_mul]

lemma factorial_le_pow' (s : ℕ) (hs : 1 ≤ s) : (((s - 1).factorial : ℝ)) ≤ (s : ℝ) ^ s := by
  have h := factorial_mul_exp_le (s - 1)
  have hc : ((s - 1 : ℕ) : ℝ) + 1 = s := by rw [Nat.cast_sub hs]; push_cast; ring
  rw [hc, Nat.sub_add_cancel hs] at h
  have : (1 : ℝ) ≤ Real.exp ((s - 1 : ℕ) : ℝ) := Real.one_le_exp (by positivity)
  nlinarith [show (0 : ℝ) ≤ ((s - 1).factorial : ℝ) by positivity]

/-- The parameter `a` is at least one and at most `exp (2 s^2)`. -/
lemma a_bounds (s : ℕ) (hs : 2 ≤ s) :
    1 ≤ (((s - 1).factorial : ℝ)) ^ 2 / (2 : ℝ) ^ (s - 2) ∧
    (((s - 1).factorial : ℝ)) ^ 2 / (2 : ℝ) ^ (s - 2) ≤ Real.exp (2 * (s : ℝ) ^ 2) := by
  have hfac : 2 ^ (s - 2) ≤ (s - 1).factorial := by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
    clear hs
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ]
      have : 2 ≤ k + 1 + 1 := by omega
      calc 2 ^ k * 2 ≤ (k + 1).factorial * (k + 1 + 1) := Nat.mul_le_mul ih this
        _ = (k + 1 + 1) * (k + 1).factorial := Nat.mul_comm _ _
  have hf1 : (1 : ℝ) ≤ ((s - 1).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac' : (2 : ℝ) ^ (s - 2) ≤ ((s - 1).factorial : ℝ) := by exact_mod_cast hfac
  have h2 : (0 : ℝ) < 2 ^ (s - 2) := by positivity
  constructor
  · rw [one_le_div h2]; nlinarith
  · have hle : (((s - 1).factorial : ℝ)) ^ 2 / (2 : ℝ) ^ (s - 2) ≤ (((s - 1).factorial : ℝ)) ^ 2 :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have hfs := factorial_le_pow' s (by omega)
    have hs0 : (0 : ℝ) ≤ s := by positivity
    calc _ ≤ (((s - 1).factorial : ℝ)) ^ 2 := hle
      _ ≤ ((s : ℝ) ^ s) ^ 2 := by gcongr
      _ = (s : ℝ) ^ (2 * s) := by rw [← pow_mul, mul_comm]
      _ ≤ Real.exp ((2 * s : ℕ) * (s : ℝ)) := pow_le_exp_mul _ hs0 _
      _ = Real.exp (2 * (s : ℝ) ^ 2) := by push_cast; ring_nf

end ExFLB

namespace ExFLB
open Real

lemma kappa_bound (d s : ℕ) (hd : 1 ≤ d) (hs : 2 ≤ s) :
    (s : ℝ) * ((16 * Real.exp 1 * d) ^ (2 * (s + 1)) * (s : ℝ) * Real.sqrt s *
      Real.log (2 * (s : ℝ) * d) * Real.log (2 * (d : ℝ))) * d *
      (((s - 1).factorial : ℝ)) ^ 2 * (16 ^ 4 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2) ≤
      4 * Real.exp 1 ^ 2 * ((d : ℝ) * (16 * d * s) ^ (2 * (s + 3))) := by
  set E := Real.exp 1 with hE
  have hE0 : 0 < E := Real.exp_pos 1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hd0 : (0 : ℝ) < d := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  set F := (((s - 1).factorial : ℝ)) ^ 2 with hF
  have hF0 : 0 ≤ F := by positivity
  have hf : F * E ^ (2 * s + 2) ≤ (s : ℝ) ^ (2 * s) * E ^ 4 :=
    factorial_sq_bound s (by omega)
  set L1 := Real.log (2 * (s : ℝ) * d)
  set L2 := Real.log (2 * (d : ℝ))
  have hL10 : 0 ≤ L1 := Real.log_nonneg (by nlinarith)
  have hL20 : 0 ≤ L2 := Real.log_nonneg (by nlinarith)
  have hL1 : L1 ≤ 2 * s * d / E := log_le_div_exp (by positivity)
  have hL2 : L2 ≤ 2 * d / E := log_le_div_exp (by positivity)
  have hL : L1 * L2 * E ^ 2 ≤ 4 * s * (d : ℝ) ^ 2 := by
    have h := mul_le_mul hL1 hL2 hL20 (by positivity)
    have e : 2 * (s : ℝ) * d / E * (2 * d / E) * E ^ 2 = 4 * s * (d : ℝ) ^ 2 := by
      field_simp; ring
    calc L1 * L2 * E ^ 2 ≤ 2 * (s : ℝ) * d / E * (2 * d / E) * E ^ 2 := by gcongr
      _ = _ := e
  have hsq : Real.sqrt s ≤ s := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  have hprod : (L1 * L2) * (F * E ^ (2 * s + 2)) * E ^ 2 ≤
      (4 * s * (d : ℝ) ^ 2) * ((s : ℝ) ^ (2 * s) * E ^ 4) := by
    calc (L1 * L2) * (F * E ^ (2 * s + 2)) * E ^ 2 = (L1 * L2 * E ^ 2) * (F * E ^ (2 * s + 2)) := by ring
      _ ≤ (4 * s * (d : ℝ) ^ 2) * ((s : ℝ) ^ (2 * s) * E ^ 4) := by
        apply mul_le_mul hL hf (by positivity) (by positivity)
  have hprod' : (L1 * L2) * (F * E ^ (2 * s + 2)) ≤ 4 * s * (d : ℝ) ^ 2 * (s : ℝ) ^ (2 * s) * E ^ 2 := by
    have hE2 : 0 < E ^ 2 := by positivity
    have : (4 * s * (d : ℝ) ^ 2) * ((s : ℝ) ^ (2 * s) * E ^ 4) =
        (4 * s * (d : ℝ) ^ 2 * (s : ℝ) ^ (2 * s) * E ^ 2) * E ^ 2 := by ring
    rw [this] at hprod
    exact le_of_mul_le_mul_right hprod hE2
  have hG : (0 : ℝ) ≤ 16 ^ (2 * s + 6) * (d : ℝ) ^ (2 * s + 5) * (s : ℝ) ^ 4 := by positivity
  calc (s : ℝ) * ((16 * E * d) ^ (2 * (s + 1)) * (s : ℝ) * Real.sqrt s * L1 * L2) * d * F *
        (16 ^ 4 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2)
      = (16 ^ (2 * s + 6) * (d : ℝ) ^ (2 * s + 5) * (s : ℝ) ^ 4) * Real.sqrt s *
          ((L1 * L2) * (F * E ^ (2 * s + 2))) := by ring
    _ ≤ (16 ^ (2 * s + 6) * (d : ℝ) ^ (2 * s + 5) * (s : ℝ) ^ 4) * s *
          (4 * s * (d : ℝ) ^ 2 * (s : ℝ) ^ (2 * s) * E ^ 2) := by
        gcongr
    _ = 4 * E ^ 2 * ((d : ℝ) * (16 * d * s) ^ (2 * (s + 3))) := by ring

end ExFLB

namespace ExFLB
open Real

noncomputable def Av (d s : ℕ) : ℝ := (16 * Real.exp 1 * d) ^ (2 * (s + 1)) * (s : ℝ) * Real.sqrt s *
  Real.log (2 * (s : ℝ) * d) * Real.log (2 * (d : ℝ))
noncomputable def av (s : ℕ) : ℝ := (((s - 1).factorial : ℝ)) ^ 2 / (2 : ℝ) ^ (s - 2)
noncomputable def cv (d s : ℕ) : ℝ := if d = 1 then av s / Real.log 2 else av s / 2 * (Real.log (3 * (d : ℝ))) ^ 3
noncomputable def M0v (d s : ℕ) : ℝ := 2 * Real.exp (((s : ℝ) + 1) * (6 * s + 5)) * (d : ℝ) ^ (3 * s) * Real.log (2 * (d : ℝ))
noncomputable def kv (d s : ℕ) : ℝ := (s : ℝ) * Av d s * d * av s
noncomputable def Dv (d s : ℕ) : ℝ := (d : ℝ) * (16 * d * s) ^ (2 * (s + 3))

section
variable (d s : ℕ) (hd : 1 ≤ d) (hs : 2 ≤ s)
include hd hs

lemma av_pos : 0 < av s := lt_of_lt_of_le one_pos (a_bounds s hs).1
lemma av_ge : 1 ≤ av s := (a_bounds s hs).1

lemma Av_pos : 0 < Av d s := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  unfold Av
  have h1 : 0 < Real.log (2 * (s : ℝ) * d) := Real.log_pos (by nlinarith)
  have h2 : 0 < Real.log (2 * (d : ℝ)) := Real.log_pos (by nlinarith)
  have h3 : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have h4 : 0 < (16 * Real.exp 1 * d) := by positivity
  positivity

lemma kv_pos : 0 < kv d s := by
  have := Av_pos d s hd hs; have := av_pos d s hd hs
  unfold kv; positivity

lemma cv_bounds : 1 / 2 ≤ cv d s ∧ cv d s ≤ av s * Real.exp (9 * d) := by
  have ha := av_ge d s hd hs
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have h9 : (2 : ℝ) ≤ Real.exp (9 * (d : ℝ)) := by
    have := le_exp_self (9 * (d : ℝ)); linarith
  unfold cv
  split_ifs with h
  · have hlp : 0 < Real.log 2 := by linarith
    constructor
    · rw [le_div_iff₀ hlp]; nlinarith
    · rw [div_le_iff₀ hlp]
      have h1 : 1 ≤ Real.exp (9 * (d : ℝ)) * Real.log 2 := by nlinarith
      nlinarith
  · have hd2 : (2 : ℝ) ≤ d := by
      have : 2 ≤ d := by omega
      exact_mod_cast this
    have hL : 1 ≤ Real.log (3 * (d : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9; linarith
    have hL3 : 1 ≤ Real.log (3 * (d : ℝ)) ^ 3 := one_le_pow₀ hL
    constructor
    · nlinarith
    · have hl : Real.log (3 * (d : ℝ)) ≤ 3 * d := log_le_self (by positivity)
      have hc3 : Real.log (3 * (d : ℝ)) ^ 3 ≤ Real.exp (9 * (d : ℝ)) := by
        calc Real.log (3 * (d : ℝ)) ^ 3 ≤ (3 * (d : ℝ)) ^ 3 := by gcongr
          _ ≤ Real.exp ((3 : ℕ) * (3 * (d : ℝ))) := pow_le_exp_mul _ (by positivity) 3
          _ = Real.exp (9 * (d : ℝ)) := by push_cast; ring_nf
      have ha0 : 0 ≤ av s := by linarith
      calc av s / 2 * Real.log (3 * (d : ℝ)) ^ 3 ≤ av s * Real.log (3 * (d : ℝ)) ^ 3 := by
            nlinarith
        _ ≤ av s * Real.exp (9 * d) := by gcongr

lemma M0v_bound : M0v d s ≤ Real.exp (1 + ((s : ℝ) + 1) * (6 * s + 5) + 3 * s * d + 2 * d) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold M0v
  have h2 := two_le_exp_one
  have hp : (d : ℝ) ^ (3 * s) ≤ Real.exp (3 * s * d) := by
    have := pow_le_exp_mul (d : ℝ) (by positivity) (3 * s); push_cast at this; exact this
  have hl0 : 0 ≤ Real.log (2 * (d : ℝ)) := Real.log_nonneg (by linarith)
  have hl : Real.log (2 * (d : ℝ)) ≤ Real.exp (2 * d) :=
    (log_le_self (by positivity)).trans (le_exp_self _)
  calc 2 * Real.exp (((s : ℝ) + 1) * (6 * s + 5)) * (d : ℝ) ^ (3 * s) * Real.log (2 * (d : ℝ))
      ≤ Real.exp 1 * Real.exp (((s : ℝ) + 1) * (6 * s + 5)) * Real.exp (3 * s * d) * Real.exp (2 * d) := by
        gcongr
    _ = Real.exp (1 + ((s : ℝ) + 1) * (6 * s + 5) + 3 * s * d + 2 * d) := by
        simp only [← Real.exp_add]

lemma kv_bound : kv d s ≤ Real.exp (2 * (s : ℝ) ^ 2 + 11 * s + 8 + 4 * s * d + 5 * d) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h16 := sixteen_le_exp_three
  unfold kv Av
  have hb : 16 * Real.exp 1 * d ≤ Real.exp (4 + d) := by
    rw [show (4 : ℝ) + d = 3 + 1 + d by ring, Real.exp_add, Real.exp_add]
    gcongr; exact le_exp_self _
  have hb' : (16 * Real.exp 1 * d) ^ (2 * (s + 1)) ≤ Real.exp ((2 * s + 2) * (4 + d)) := by
    calc (16 * Real.exp 1 * d) ^ (2 * (s + 1)) ≤ Real.exp (4 + d) ^ (2 * (s + 1)) := by gcongr
      _ = Real.exp ((2 * s + 2) * (4 + d)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hsq : Real.sqrt s ≤ Real.exp s :=
    (by rw [Real.sqrt_le_iff]; constructor <;> nlinarith : Real.sqrt s ≤ s).trans (le_exp_self _)
  have hl1 : Real.log (2 * (s : ℝ) * d) ≤ Real.exp (2 * s * d) :=
    (log_le_self (by positivity)).trans (le_exp_self _)
  have hl2 : Real.log (2 * (d : ℝ)) ≤ Real.exp (2 * d) :=
    (log_le_self (by positivity)).trans (le_exp_self _)
  have hl10 : 0 ≤ Real.log (2 * (s : ℝ) * d) := Real.log_nonneg (by nlinarith)
  have hl20 : 0 ≤ Real.log (2 * (d : ℝ)) := Real.log_nonneg (by nlinarith)
  have ha := (a_bounds s hs).2
  have ha0 := (av_pos d s hd hs).le
  have hs' : (s : ℝ) ≤ Real.exp s := le_exp_self _
  have hd' : (d : ℝ) ≤ Real.exp d := le_exp_self _
  change (s : ℝ) * ((16 * Real.exp 1 * d) ^ (2 * (s + 1)) * (s : ℝ) * Real.sqrt s *
      Real.log (2 * (s : ℝ) * d) * Real.log (2 * (d : ℝ))) * d * av s ≤ _
  calc (s : ℝ) * ((16 * Real.exp 1 * d) ^ (2 * (s + 1)) * (s : ℝ) * Real.sqrt s *
      Real.log (2 * (s : ℝ) * d) * Real.log (2 * (d : ℝ))) * d * av s
      ≤ Real.exp s * (Real.exp ((2 * s + 2) * (4 + d)) * Real.exp s * Real.exp s *
          Real.exp (2 * s * d) * Real.exp (2 * d)) * Real.exp d * Real.exp (2 * (s : ℝ) ^ 2) := by
        unfold av at ha0 ⊢
        gcongr
    _ = Real.exp (2 * (s : ℝ) ^ 2 + 11 * s + 8 + 4 * s * d + 5 * d) := by
        simp only [← Real.exp_add]; congr 1; ring

/-- The constant `beta0`. -/
noncomputable def b0v (d s : ℕ) : ℝ := Real.log (2 * M0v d s * av s) + Real.log (4 * cv d s * kv d s)

lemma M0v_pos : 0 < M0v d s := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold M0v
  have : 0 < Real.log (2 * (d : ℝ)) := Real.log_pos (by linarith)
  positivity

lemma b0v_bound : b0v d s ≤ 12 * (s : ℝ) ^ 2 + 22 * s + 17 + 7 * s * d + 16 * d := by
  have hM := M0v_bound d s hd hs
  have hk := kv_bound d s hd hs
  have hc := cv_bounds d s hd hs
  have ha := (a_bounds s hs).2
  have hM0 := M0v_pos d s hd hs
  have ha0 := av_pos d s hd hs
  have hk0 := kv_pos d s hd hs
  have hc0 : 0 < cv d s := by linarith [hc.1]
  unfold b0v
  rw [← Real.log_mul (by positivity) (by positivity), Real.log_le_iff_le_exp (by positivity)]
  have h2 := two_le_exp_one
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith
  have hcc : cv d s ≤ Real.exp (2 * (s : ℝ) ^ 2) * Real.exp (9 * d) := by
    calc cv d s ≤ av s * Real.exp (9 * d) := hc.2
      _ ≤ Real.exp (2 * (s : ℝ) ^ 2) * Real.exp (9 * d) := by gcongr; exact ha
  unfold av at ha ha0 hcc ⊢
  calc 2 * M0v d s * av s * (4 * cv d s * kv d s)
      ≤ Real.exp 1 * Real.exp (1 + ((s : ℝ) + 1) * (6 * s + 5) + 3 * s * d + 2 * d) *
          Real.exp (2 * (s : ℝ) ^ 2) * (Real.exp 2 * (Real.exp (2 * (s : ℝ) ^ 2) * Real.exp (9 * d)) *
          Real.exp (2 * (s : ℝ) ^ 2 + 11 * s + 8 + 4 * s * d + 5 * d)) := by
        unfold av; gcongr
    _ = Real.exp (12 * (s : ℝ) ^ 2 + 22 * s + 17 + 7 * s * d + 16 * d) := by
        simp only [← Real.exp_add]; congr 1; ring

end
end ExFLB

namespace ExFLB
open Real

lemma core_ineq (d s : ℕ) (hd : 1 ≤ d) (hs : 2 ≤ s) :
    2 * kv d s * (2 * b0v d s + s + 4) ≤ Dv d s ∧ 8 * kv d s ≤ Dv d s := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  set E := Real.exp 1
  have hE := Real.exp_one_lt_d9
  have hE0 : 0 < E := Real.exp_pos 1
  have hE2 : E ^ 2 ≤ 7.4 := by nlinarith
  have hp : (1 : ℝ) ≤ 2 ^ (s - 2) := one_le_pow₀ (by norm_num)
  set W : ℝ := 16 ^ 4 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2 * 2 ^ (s - 2) with hWdef
  have hW0 : 0 < W := by positivity
  have hkW : kv d s * W ≤ 4 * E ^ 2 * Dv d s := by
    have h := kappa_bound d s hd hs
    have e : kv d s * W = (s : ℝ) * ((16 * Real.exp 1 * d) ^ (2 * (s + 1)) * (s : ℝ) * Real.sqrt s *
      Real.log (2 * (s : ℝ) * d) * Real.log (2 * (d : ℝ))) * d *
      (((s - 1).factorial : ℝ)) ^ 2 * (16 ^ 4 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
      unfold kv Av av
      rw [hWdef]
      field_simp
    rw [e]; exact h
  have hb := b0v_bound d s hd hs
  have hk0 := (kv_pos d s hd hs)
  have hD0 : 0 ≤ Dv d s := by unfold Dv; positivity
  set Ψ : ℝ := 12 * (s : ℝ) ^ 2 + 22 * s + 17 + 7 * s * d + 16 * d
  have hpoly : 8 * E ^ 2 * (2 * Ψ + s + 4) ≤ W := by
    have hsd : (2 : ℝ) ≤ s * d := by nlinarith
    have h1 : 8 * E ^ 2 * (2 * Ψ + s + 4) ≤ 8 * 7.4 * (2 * Ψ + s + 4) := by
      have : 0 ≤ 2 * Ψ + s + 4 := by positivity
      nlinarith
    have h2 : 8 * 7.4 * (2 * Ψ + s + 4) ≤ 16 ^ 4 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2 := by
      have hdd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hsq : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hdd2 (sq_nonneg (s : ℝ))]
      have hs1 : (s : ℝ) ≤ (s : ℝ) ^ 2 * (d : ℝ) ^ 2 := by nlinarith
      have hc : (1 : ℝ) ≤ (s : ℝ) ^ 2 * (d : ℝ) ^ 2 := by nlinarith
      have hsd2 : (s : ℝ) * d ≤ (s : ℝ) ^ 2 * (d : ℝ) ^ 2 := by nlinarith
      have hdd : (d : ℝ) ≤ (s : ℝ) ^ 2 * (d : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc 8 * E ^ 2 * (2 * Ψ + s + 4) ≤ 16 ^ 4 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2 := h1.trans h2
      _ = 16 ^ 4 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2 * 1 := by ring
      _ ≤ W := by rw [hWdef]; gcongr
  constructor
  · have hle : 2 * kv d s * (2 * b0v d s + s + 4) ≤ 2 * kv d s * (2 * Ψ + s + 4) := by
      gcongr
    have : 2 * kv d s * (2 * Ψ + s + 4) * W ≤ Dv d s * W := by
      calc 2 * kv d s * (2 * Ψ + s + 4) * W = (kv d s * W) * (2 * (2 * Ψ + s + 4)) := by ring
        _ ≤ (4 * E ^ 2 * Dv d s) * (2 * (2 * Ψ + s + 4)) := by
          gcongr
        _ = Dv d s * (8 * E ^ 2 * (2 * Ψ + s + 4)) := by ring
        _ ≤ Dv d s * W := by gcongr
    exact hle.trans (le_of_mul_le_mul_right this hW0)
  · have hW' : 32 * E ^ 2 ≤ W := by
      have : (0 : ℝ) ≤ Ψ := by positivity
      nlinarith
    have : 8 * kv d s * W ≤ Dv d s * W := by
      calc 8 * kv d s * W = 8 * (kv d s * W) := by ring
        _ ≤ 8 * (4 * E ^ 2 * Dv d s) := by gcongr
        _ = Dv d s * (32 * E ^ 2) := by ring
        _ ≤ Dv d s * W := by gcongr
    exact le_of_mul_le_mul_right this hW0

end ExFLB

namespace ExFLB
open Real

lemma qlog_bound (q p : ℕ) (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q : ℝ) / Real.log q ≤ 2 * p / max 1 (Real.log p) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp' : (q : ℝ) ≤ p := by exact_mod_cast hqp
  have hl2 := Real.log_two_gt_d9
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  have hlq0 : 0 < Real.log q := by linarith
  have hlp : Real.log q ≤ Real.log p := Real.log_le_log (by linarith) hqp'
  rcases le_total (Real.log p) 1 with h | h
  · rw [max_eq_left h, div_one, div_le_iff₀ hlq0]
    nlinarith
  · rw [max_eq_right h, div_le_div_iff₀ hlq0 (by linarith)]
    -- q log p ≤ 2 p log q
    have hp0 : (0 : ℝ) < p := by linarith
    rcases (show q = 2 ∨ 3 ≤ q by omega) with h2 | h3
    · subst h2
      have hle : Real.log p ≤ p / Real.exp 1 := log_le_div_exp hp0
      have he := two_le_exp_one
      have : (p : ℝ) / Real.exp 1 ≤ p / 2 := div_le_div_of_nonneg_left hp0.le (by norm_num) he
      push_cast
      nlinarith
    · have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast h3
      have he := Real.exp_one_lt_d9
      have hmem : Real.exp 1 ≤ (q : ℝ) := by linarith
      have hanti := Real.log_div_self_antitoneOn (show (q : ℝ) ∈ Set.Ici (Real.exp 1) from hmem)
        (show (p : ℝ) ∈ Set.Ici (Real.exp 1) from le_trans hmem hqp') hqp'
      simp only at hanti
      rw [div_le_div_iff₀ hp0 (by linarith)] at hanti
      nlinarith

noncomputable def Jv (d s : ℕ) : ℝ := (2 * (d : ℝ)) ^ (2 * s + 1) * Real.log (2 * (d : ℝ)) * (Real.log (3 * (d : ℝ))) ^ 3
noncomputable def Mv (d s q : ℕ) : ℝ := 2 * Real.exp (((s : ℝ) + 1) * (6 * s + 5)) * (d : ℝ) ^ (3 * s) *
  Real.log (2 * (d : ℝ)) * (q : ℝ) ^ (s + 1)
noncomputable def Gv (d s q : ℕ) : ℝ := Av d s * (d : ℝ) ^ s * (q : ℝ) / Real.log q
noncomputable def Cv (d s p : ℕ) (u : ℝ) : ℝ :=
  (d : ℝ) * (16 * d * s) ^ (2 * (s + 3)) * p * (1 + max 1 (Real.log u) / max 1 (Real.log p)) * u

lemma Jv_ge (d s : ℕ) (hd : 1 ≤ d) : 1 ≤ Jv d s := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold Jv
  have hl2 := Real.log_two_gt_d9
  have h1 : Real.log 2 ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have h3 : 1 ≤ Real.log (3 * (d : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  have h3' : 1 ≤ Real.log (3 * (d : ℝ)) ^ 3 := one_le_pow₀ h3
  have hp : (2 : ℝ) ≤ (2 * (d : ℝ)) ^ (2 * s + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * s + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (2 * (d : ℝ)) ^ (2 * s + 1) := by gcongr; linarith
  have : (1 : ℝ) ≤ (2 * (d : ℝ)) ^ (2 * s + 1) * Real.log (2 * (d : ℝ)) := by nlinarith
  nlinarith

lemma Av_ge (d s : ℕ) (hd : 1 ≤ d) (hs : 2 ≤ s) : 1 ≤ Av d s := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  unfold Av
  have he := two_le_exp_one
  have hb : (1 : ℝ) ≤ 16 * Real.exp 1 * d := by nlinarith
  have hp : (1 : ℝ) ≤ (16 * Real.exp 1 * d) ^ (2 * (s + 1)) := one_le_pow₀ hb
  have hsq : 1 ≤ Real.sqrt s := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hl1 : 1 ≤ Real.log (2 * (s : ℝ) * d) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; nlinarith
  have hl2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have h1 : (2 : ℝ) ≤ (16 * Real.exp 1 * d) ^ (2 * (s + 1)) * (s : ℝ) := by nlinarith
  have h2 : (2 : ℝ) ≤ (16 * Real.exp 1 * d) ^ (2 * (s + 1)) * (s : ℝ) * Real.sqrt s := by nlinarith
  have h3 : (2 : ℝ) ≤ (16 * Real.exp 1 * d) ^ (2 * (s + 1)) * (s : ℝ) * Real.sqrt s *
      Real.log (2 * (s : ℝ) * d) := by nlinarith
  nlinarith

end ExFLB

namespace ExFLB
open Real

lemma Mv_eq (d s q : ℕ) : Mv d s q = M0v d s * (q : ℝ) ^ (s + 1) := by
  unfold Mv M0v; ring

set_option maxHeartbeats 1000000 in
lemma const_step (d s q p : ℕ) (R V : ℝ) (hd : 1 ≤ d) (hs : 2 ≤ s) (hq : 2 ≤ q) (hqp : q ≤ p)
    (hV0 : 0 ≤ V) (hVR : V ≤ av s * R) :
    2 * ((s : ℝ) * Gv d s q * (V / (d : ℝ) ^ (s - 1))) *
      (max 1 (max (Real.log (2 * Mv d s q * (V / (d : ℝ) ^ (s - 1)))) (Real.log (Mv d s q / Jv d s))) +
        max 0 (Real.log (4 * cv d s * ((s : ℝ) * Gv d s q * (V / (d : ℝ) ^ (s - 1)))))) ≤ Cv d s p R := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp' : (q : ℝ) ≤ p := by exact_mod_cast hqp
  have hl2 := Real.log_two_gt_d9
  have hlq0 : 0 < Real.log q := Real.log_pos (by linarith)
  have hlq2 : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  have ha1 := av_ge d s hd hs
  have ha0 : 0 < av s := by linarith
  have hA1 := Av_ge d s hd hs
  have hdpow : (1 : ℝ) ≤ (d : ℝ) ^ (s - 1) := one_le_pow₀ hd1
  set P := V / (d : ℝ) ^ (s - 1) with hPdef
  set K0 := (s : ℝ) * Gv d s q * P with hK0def
  set ρ := (q : ℝ) / Real.log q with hρ
  have hρ1 : 1 ≤ ρ := by
    rw [hρ, le_div_iff₀ hlq0, one_mul]; exact log_le_self (by linarith)
  have hK0eq : K0 = (s : ℝ) * Av d s * d * ρ * V := by
    rw [hK0def, hPdef, hρ]; unfold Gv
    have : (d : ℝ) ^ s = (d : ℝ) ^ (s - 1) * d := by
      rw [← pow_succ]; congr 1; omega
    rw [this]; field_simp
  have hkv : kv d s = (s : ℝ) * Av d s * d * av s := rfl
  -- nonnegativity of the right side
  have hR0 : 0 ≤ R := by
    by_contra h; rw [not_le] at h; nlinarith
  set ℓ := max 1 (Real.log R) with hℓ
  set lam := max 1 (Real.log p) with hlam
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hCv : Cv d s p R = Dv d s * p * (1 + ℓ / lam) * R := by unfold Cv Dv; ring
  rcases hV0.eq_or_lt with hV | hVpos
  · -- V = 0
    have : K0 = 0 := by rw [hK0eq, ← hV]; ring
    rw [this, mul_zero, zero_mul, hCv]
    unfold Dv; positivity
  have hRpos : 0 < R := by nlinarith
  have hP0 : 0 < P := by positivity
  have hK0pos : 0 < K0 := by rw [hK0eq]; positivity
  set X := kv d s * ρ * R with hX
  have hK0X : K0 ≤ X := by
    rw [hK0eq, hX, hkv]
    have : (s : ℝ) * Av d s * d * ρ * V ≤ (s : ℝ) * Av d s * d * ρ * (av s * R) := by gcongr
    linarith
  -- positivity facts on the constants
  have hJ1 := Jv_ge d s hd
  have hM0 := M0v_pos d s hd hs
  have hM0ge : 1 ≤ M0v d s := by
    unfold M0v
    have h1 : 1 ≤ Real.exp (((s : ℝ) + 1) * (6 * s + 5)) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ (d : ℝ) ^ (3 * s) := one_le_pow₀ hd1
    have h3 : Real.log 2 ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    have h4 : 1 ≤ 2 * Real.log (2 * (d : ℝ)) := by linarith
    calc (1 : ℝ) ≤ Real.exp (((s : ℝ) + 1) * (6 * s + 5)) * (d : ℝ) ^ (3 * s) * (2 * Real.log (2 * (d : ℝ))) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h4
      _ = _ := by ring
  have hqpow : (1 : ℝ) ≤ (q : ℝ) ^ (s + 1) := one_le_pow₀ (by linarith)
  have hMv0 : 0 < Mv d s q := by rw [Mv_eq]; positivity
  have hc := cv_bounds d s hd hs
  have hk0 := kv_pos d s hd hs
  have hk1 : 1 ≤ kv d s := by
    rw [hkv]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hA1) hd1) ha1
  set Y := 4 * cv d s * kv d s * ρ with hY
  have hY1 : 1 ≤ Y := by
    rw [hY]
    have : (1 : ℝ) ≤ 4 * cv d s := by linarith [hc.1]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hk1) hρ1
  have hMa1 : 1 ≤ 2 * Mv d s q * av s := by
    -- M0 is at least two times log 2 > 1
    rw [Mv_eq]
    have h2 : (1 : ℝ) ≤ 2 * M0v d s := by linarith [hM0ge]
    calc (1 : ℝ) ≤ (2 * M0v d s) * (q : ℝ) ^ (s + 1) * av s :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hqpow) ha1
      _ = 2 * (M0v d s * (q : ℝ) ^ (s + 1)) * av s := by ring
  have hlogMa : 0 ≤ Real.log (2 * Mv d s q * av s) := Real.log_nonneg hMa1
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlogR : Real.log R ≤ ℓ := le_max_right _ _
  -- the bracket
  have hLam : max 1 (max (Real.log (2 * Mv d s q * P)) (Real.log (Mv d s q / Jv d s))) ≤
      Real.log (2 * Mv d s q * av s) + ℓ := by
    apply max_le (by linarith)
    apply max_le
    · have hPle : P ≤ av s * R := by
        rw [hPdef]; exact (div_le_self hV0 hdpow).trans hVR
      have : Real.log (2 * Mv d s q * P) ≤ Real.log (2 * Mv d s q * av s * R) := by
        apply Real.log_le_log (by positivity)
        have : 2 * Mv d s q * P ≤ 2 * Mv d s q * (av s * R) := by gcongr
        linarith
      rw [Real.log_mul (by positivity) hRpos.ne'] at this
      linarith
    · have : Real.log (Mv d s q / Jv d s) ≤ Real.log (2 * Mv d s q * av s) := by
        apply Real.log_le_log (by positivity)
        have h1 : Mv d s q / Jv d s ≤ Mv d s q := div_le_self hMv0.le hJ1
        nlinarith
      linarith
  have hplus : max 0 (Real.log (4 * cv d s * K0)) ≤ Real.log Y + ℓ := by
    apply max_le (by linarith)
    have hc0 : 0 < cv d s := by linarith [hc.1]
    have : Real.log (4 * cv d s * K0) ≤ Real.log (Y * R) := by
      apply Real.log_le_log (by positivity)
      rw [hY]
      have : 4 * cv d s * K0 ≤ 4 * cv d s * X := by gcongr
      rw [hX] at this; linarith
    rw [Real.log_mul (by positivity) hRpos.ne'] at this
    linarith
  set β := Real.log (2 * Mv d s q * av s) + Real.log Y with hβ
  have hbr0 : 0 ≤ max 1 (max (Real.log (2 * Mv d s q * P)) (Real.log (Mv d s q / Jv d s))) +
      max 0 (Real.log (4 * cv d s * K0)) := by
    have := le_max_left 1 (max (Real.log (2 * Mv d s q * P)) (Real.log (Mv d s q / Jv d s)))
    have := le_max_left 0 (Real.log (4 * cv d s * K0))
    linarith
  have step1 : 2 * K0 * (max 1 (max (Real.log (2 * Mv d s q * P)) (Real.log (Mv d s q / Jv d s))) +
      max 0 (Real.log (4 * cv d s * K0))) ≤ 2 * X * (β + 2 * ℓ) := by
    calc _ ≤ 2 * X * (max 1 (max (Real.log (2 * Mv d s q * P)) (Real.log (Mv d s q / Jv d s))) +
          max 0 (Real.log (4 * cv d s * K0))) := by gcongr
      _ ≤ 2 * X * (β + 2 * ℓ) := by
        have : 0 ≤ X := by positivity
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
  -- expand beta
  have hβeq : β = b0v d s + ((s : ℝ) + 2) * Real.log q - Real.log (Real.log q) := by
    have hc0 : 0 < cv d s := by linarith [hc.1]
    have e1 : 2 * Mv d s q * av s = (2 * M0v d s * av s) * (q : ℝ) ^ (s + 1) := by rw [Mv_eq]; ring
    have e2 : Y = (4 * cv d s * kv d s) * ((q : ℝ) * (Real.log q)⁻¹) := by rw [hY, hρ]; ring
    have l1 : Real.log ((2 * M0v d s * av s) * (q : ℝ) ^ (s + 1)) =
        Real.log (2 * M0v d s * av s) + ((s : ℝ) + 1) * Real.log q := by
      rw [Real.log_mul (x := 2 * M0v d s * av s) (y := (q : ℝ) ^ (s + 1)) (by positivity) (by positivity),
        Real.log_pow]
      push_cast; ring
    have l2 : Real.log ((4 * cv d s * kv d s) * ((q : ℝ) * (Real.log q)⁻¹)) =
        Real.log (4 * cv d s * kv d s) + Real.log q - Real.log (Real.log q) := by
      rw [Real.log_mul (x := 4 * cv d s * kv d s) (y := (q : ℝ) * (Real.log q)⁻¹) (by positivity) (by positivity),
        Real.log_mul (x := (q : ℝ)) (y := (Real.log q)⁻¹) (by positivity) (by positivity), Real.log_inv]
      ring
    rw [hβ, e1, e2, l1, l2]; unfold b0v; ring
  have hll : -1 ≤ Real.log (Real.log q) := by
    have : Real.exp (-1) ≤ Real.log q := by
      have h := two_le_exp_one
      have : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
      rw [this]
      calc (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := by gcongr
        _ ≤ Real.log q := by linarith
    have := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp] at this
  have hb0 : 0 ≤ b0v d s := by
    unfold b0v
    have h1 : 1 ≤ 2 * M0v d s * av s := one_le_mul_of_one_le_of_one_le (by linarith [hM0ge]) ha1
    have h2 : 1 ≤ 4 * cv d s * kv d s := one_le_mul_of_one_le_of_one_le (by linarith [hc.1]) hk1
    have := Real.log_nonneg h1; have := Real.log_nonneg h2; linarith
  have hqb := qlog_bound q p hq hqp
  have hρp : ρ ≤ 2 * p := by
    have : 2 * (p : ℝ) / lam ≤ 2 * p := div_le_self (by positivity) hlam1
    linarith
  have hcore := core_ineq d s hd hs
  -- final comparison
  have key : ρ * β ≤ 2 * p * (b0v d s + 1) + ((s : ℝ) + 2) * p := by
    rw [hβeq]
    have e : ρ * (b0v d s + ((s : ℝ) + 2) * Real.log q - Real.log (Real.log q)) =
        ρ * (b0v d s - Real.log (Real.log q)) + ((s : ℝ) + 2) * q := by
      rw [hρ]; field_simp; ring
    rw [e]
    have h1 : ρ * (b0v d s - Real.log (Real.log q)) ≤ ρ * (b0v d s + 1) := by gcongr; linarith
    have h2 : ρ * (b0v d s + 1) ≤ 2 * p * (b0v d s + 1) := by gcongr
    have h3 : ((s : ℝ) + 2) * q ≤ ((s : ℝ) + 2) * p := by gcongr
    linarith
  have key2 : ρ * ℓ ≤ 2 * p * ℓ / lam := by
    calc ρ * ℓ ≤ 2 * p / lam * ℓ := by gcongr
      _ = 2 * p * ℓ / lam := by ring
  calc 2 * K0 * (max 1 (max (Real.log (2 * Mv d s q * P)) (Real.log (Mv d s q / Jv d s))) +
        max 0 (Real.log (4 * cv d s * K0)))
      ≤ 2 * X * (β + 2 * ℓ) := step1
    _ = 2 * kv d s * R * (ρ * β) + 4 * kv d s * R * (ρ * ℓ) := by rw [hX]; ring
    _ ≤ 2 * kv d s * R * (2 * p * (b0v d s + 1) + ((s : ℝ) + 2) * p) +
          4 * kv d s * R * (2 * p * ℓ / lam) := by gcongr
    _ = (p * R) * (2 * kv d s * (2 * b0v d s + s + 4)) + (p * R * (ℓ / lam)) * (8 * kv d s) := by ring
    _ ≤ (p * R) * Dv d s + (p * R * (ℓ / lam)) * Dv d s := by
        gcongr
        · exact hcore.1
        · exact hcore.2
    _ = Cv d s p R := by rw [hCv]; ring

end ExFLB

namespace ExFLB

open Real

/-- Logarithm of a maximum with one. -/
lemma log_max_one_nonneg (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

/-- The choice of the auxiliary parameter and the removal of the self referential
logarithm. -/
lemma delta_step (s G P M J c H : ℝ) (hs : 0 < s) (hG : 0 < G) (hP : 0 ≤ P) (hM : 0 < M)
    (hJ : 0 < J) (hc : 0 ≤ c) (hH : 0 < H)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      H ≤ s * G * max (P * max 1 (Real.log (M * P / δ))) (δ * max 1 (2 * c * H) / J)) :
    H ≤ 2 * (s * G * P) * (max 1 (max (Real.log (2 * M * P)) (Real.log (M / J))) +
      max 0 (Real.log (4 * c * (s * G * P)))) := by
  set B := max 1 (2 * c * H) with hBdef
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
  have hsG : 0 < s * G := mul_pos hs hG
  rcases hP.eq_or_lt with hP0 | hPpos
  · -- P = 0 is impossible
    exfalso
    subst hP0
    set δ := min (1/2) (J * H / (2 * (s * G) * B)) with hδ
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδle : δ ≤ 1/2 := min_le_left _ _
    have h1 := h δ hδpos hδle
    have hδ2 : δ ≤ J * H / (2 * (s * G) * B) := min_le_right _ _
    have hnn : 0 ≤ δ * B / J := by positivity
    rw [zero_mul, max_eq_right hnn] at h1
    have h2 : s * G * (δ * B / J) ≤ H / 2 := by
      have : δ * B ≤ J * H / (2 * (s * G)) := by
        calc δ * B ≤ J * H / (2 * (s * G) * B) * B := by gcongr
          _ = J * H / (2 * (s * G)) := by field_simp
      calc s * G * (δ * B / J) = (s * G) * (δ * B) / J := by ring
        _ ≤ (s * G) * (J * H / (2 * (s * G))) / J := by gcongr
        _ = H / 2 := by field_simp
    linarith
  · set K0 := s * G * P with hK0
    have hK0pos : 0 < K0 := mul_pos hsG hPpos
    set Lam := max 1 (max (Real.log (2 * M * P)) (Real.log (M / J))) with hLam
    have hLam1 : 1 ≤ Lam := le_max_left _ _
    -- the main estimate H ≤ K0 (Lam + log B)
    set δ := min (1/2) (J * P / B) with hδ
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδle : δ ≤ 1/2 := min_le_left _ _
    have h1 := h δ hδpos hδle
    have hδ2 : δ ≤ J * P / B := min_le_right _ _
    have hsmall : δ * B / J ≤ P := by
      rw [div_le_iff₀ hJ]
      calc δ * B ≤ J * P / B * B := by gcongr
        _ = P * J := by field_simp
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
    have hlogδ : Real.log (M * P / δ) ≤ Lam + Real.log B := by
      rcases le_total (1/2 : ℝ) (J * P / B) with hc1 | hc1
      · have : δ = 1/2 := min_eq_left hc1
        rw [this]
        have : M * P / (1/2) = 2 * M * P := by ring
        rw [this]
        have : Real.log (2 * M * P) ≤ Lam :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      · have : δ = J * P / B := min_eq_right hc1
        rw [this]
        have hMPB : M * P / (J * P / B) = M / J * B := by
          field_simp
        rw [hMPB, Real.log_mul (by positivity) (by positivity)]
        have : Real.log (M / J) ≤ Lam :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
    have hmain : H ≤ K0 * (Lam + Real.log B) := by
      have hmax : max (P * max 1 (Real.log (M * P / δ))) (δ * B / J) ≤
          P * (Lam + Real.log B) := by
        apply max_le
        · apply mul_le_mul_of_nonneg_left _ hP
          exact max_le (by linarith) hlogδ
        · calc δ * B / J ≤ P := hsmall
            _ = P * 1 := (mul_one P).symm
            _ ≤ P * (Lam + Real.log B) := by
              apply mul_le_mul_of_nonneg_left _ hP; linarith
      calc H ≤ s * G * max (P * max 1 (Real.log (M * P / δ))) (δ * B / J) := h1
        _ ≤ s * G * (P * (Lam + Real.log B)) := by gcongr
        _ = K0 * (Lam + Real.log B) := by rw [hK0]; ring
    -- remove the self reference
    have hlogB2 : Real.log B ≤ max 0 (Real.log (4 * c * K0)) + H / (2 * K0) := by
      rcases le_total (2 * c * H) 1 with hcH | hcH
      · have : B = 1 := max_eq_left hcH
        rw [this, Real.log_one]
        have : 0 ≤ H / (2 * K0) := by positivity
        have : 0 ≤ max 0 (Real.log (4 * c * K0)) := le_max_left _ _
        linarith
      · have hB : B = 2 * c * H := max_eq_right hcH
        have hcpos : 0 < c := by
          rcases hc.eq_or_lt with h0 | h0
          · rw [← h0] at hcH; linarith
          · exact h0
        rw [hB]
        have hsplit : 2 * c * H = (4 * c * K0) * (H / (2 * K0)) := by
          field_simp; ring
        rw [hsplit, Real.log_mul (by positivity) (by positivity)]
        have ht := Real.log_le_sub_one_of_pos (show 0 < H / (2 * K0) by positivity)
        have := le_max_right 0 (Real.log (4 * c * K0))
        linarith
    have : H ≤ K0 * Lam + K0 * max 0 (Real.log (4 * c * K0)) + H / 2 := by
      have e : K0 * (H / (2 * K0)) = H / 2 := by field_simp
      calc H ≤ K0 * (Lam + Real.log B) := hmain
        _ ≤ K0 * (Lam + (max 0 (Real.log (4 * c * K0)) + H / (2 * K0))) := by gcongr
        _ = K0 * Lam + K0 * max 0 (Real.log (4 * c * K0)) + K0 * (H / (2 * K0)) := by ring
        _ = K0 * Lam + K0 * max 0 (Real.log (4 * c * K0)) + H / 2 := by rw [e]
    linarith

end ExFLB

theorem Conjectures.CenterManuscripts.UnitExplicitPlaceHeight.LogBound.main : (by
  classical
  exact let N := fun {K : Type} [Field K] [NumberField K] (v : NumberField.FinitePlace K) => Ideal.absNorm v.maximalIdeal.asIdeal; let R := fun {K : Type} [Field K] [NumberField K] (T : Finset (NumberField.FinitePlace K)) => let G := Subgroup.closure {c : ClassGroup (NumberField.RingOfIntegers K) | ∃ v ∈ T, ∃ I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)), I.val = v.maximalIdeal.asIdeal ∧ ClassGroup.mk0 I = c}; (Nat.card G : ℝ) * NumberField.Units.regulator K * ∏ v ∈ T, Real.log (N v : ℝ); let C := fun (d s p : ℕ) (u : ℝ) => (d : ℝ)*(16*d*s)^(2*(s+3))*p*(1+max 1 (Real.log u)/max 1 (Real.log p))*u; ∀ (K : Type) [Field K] [NumberField K], ∀ T : Finset (NumberField.FinitePlace K), let s := Nat.card (NumberField.InfinitePlace K) + T.card; let p := max 1 (T.sup (fun v => N v)); let d := Module.finrank ℚ K; let U := fun z : K => z ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v ∉ T → v z = 1; let a := ((s-1).factorial : ℝ)^2 / (2:ℝ)^(s-2); let c := if d = 1 then a / Real.log 2 else a / 2 * (Real.log (3*(d:ℝ)))^3; let E := fun y : K => ∃ (u : Fin (s-1) → K) (b : Fin (s-1) → ℤ) (z : K), (∀ i, U (u i)) ∧ (∀ t : Fin (s-1) → ℤ, (∏ i, (u i)^(t i)) = 1 → t = 0) ∧ (∏ i, Height.logHeight₁ (u i)) ≤ a * R T ∧ (∃ k : ℕ, 0 < k ∧ z^k = 1) ∧ y = z * ∏ i, (u i)^(b i) ∧ ∀ i, |(b i : ℝ)| ≤ 2*c*Height.logHeight₁ y; ∀ x y : K, x+y = 1 → U x → U y → Height.logHeight₁ y ≤ Height.logHeight₁ x → 0 < Height.logHeight₁ x → 2 ≤ s → E y → (∃ v ∈ T, Height.logHeight₁ x ≤ -(s : ℝ) * Real.log (v x)) → Height.logHeight₁ x ≤ C d s p (R T)) := by
  classical
  intro N R C K _ _ T s p d U a c E x y hxy hUx hUy hle hpos hs hE hplace
  obtain ⟨v, hvT, hvx⟩ := hplace
  obtain ⟨u, b, z, hU, hind, hV, hz, hyz, hb⟩ := hE
  set H := Height.logHeight₁ x with hH
  have hd : 1 ≤ d := Module.finrank_pos
  set q := N v with hqdef
  have hq : 2 ≤ q := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hqp : q ≤ p := le_trans (Finset.le_sup (f := fun v => N v) hvT) (le_max_right _ _)
  have ha := ExFLB.av_pos d s hd hs
  have hc0 : 0 ≤ c := by
    have := (ExFLB.cv_bounds d s hd hs).1
    change (1 : ℝ) / 2 ≤ c at this
    linarith
  set B := max 1 (2 * c * H) with hBdef
  have hB1 : 1 ≤ B := le_max_left _ _
  have hbB : ∀ i, |(b i : ℝ)| ≤ B := by
    intro i
    calc |(b i : ℝ)| ≤ 2 * c * Height.logHeight₁ y := hb i
      _ ≤ 2 * c * H := by gcongr
      _ ≤ B := le_max_right _ _
  have hx1 : 1 - (z * ∏ i, (u i) ^ (b i)) = x := by rw [← hyz]; linear_combination -hxy
  have hne : 1 - (z * ∏ i, (u i) ^ (b i)) ≠ 0 := by rw [hx1]; exact hUx.1
  have hyu := Conjectures.CenterManuscripts.UnitFiniteProductEstimate K v s hs u b z
    (fun i => (hU i).1) hind hz B hB1 hbB hne
  set V := ∏ i, Height.logHeight₁ (u i) with hVdef
  have hV0 : 0 ≤ V := Finset.prod_nonneg (fun i _ => Height.zero_le_logHeight₁ _)
  have hs0 : (0 : ℝ) < s := by have : (2 : ℝ) ≤ s := by exact_mod_cast hs
                               linarith
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hGpos : 0 < ExFLB.Gv d s q := by
    have := ExFLB.Av_pos d s hd hs
    unfold ExFLB.Gv
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hMpos : 0 < ExFLB.Mv d s q := by
    rw [ExFLB.Mv_eq]
    have := ExFLB.M0v_pos d s hd hs
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hJpos : 0 < ExFLB.Jv d s := lt_of_lt_of_le one_pos (ExFLB.Jv_ge d s hd)
  have hmain := ExFLB.delta_step (s : ℝ) (ExFLB.Gv d s q) (V / (d : ℝ) ^ (s - 1)) (ExFLB.Mv d s q)
    (ExFLB.Jv d s) c H hs0 hGpos (by positivity) hMpos hJpos hc0 hpos (by
      intro δ hδ hδ2
      have h1 := hyu δ hδ hδ2
      rw [hx1] at h1
      have h2 : H ≤ (s : ℝ) * (-Real.log (v x)) := by
        rw [hH]; linarith [hvx]
      have h3 : -Real.log (v x) ≤ ExFLB.Gv d s q * max ((V / (d : ℝ) ^ (s - 1)) *
          max 1 (Real.log (ExFLB.Mv d s q * (V / (d : ℝ) ^ (s - 1)) / δ))) (δ * B / ExFLB.Jv d s) := h1
      calc H ≤ (s : ℝ) * (-Real.log (v x)) := h2
        _ ≤ (s : ℝ) * (ExFLB.Gv d s q * max ((V / (d : ℝ) ^ (s - 1)) *
          max 1 (Real.log (ExFLB.Mv d s q * (V / (d : ℝ) ^ (s - 1)) / δ))) (δ * B / ExFLB.Jv d s)) := mul_le_mul_of_nonneg_left h3 hs0.le
        _ = _ := (mul_assoc _ _ _).symm)
  have hc := ExFLB.const_step d s q p (R T) V hd hs hq hqp hV0 hV
  exact hmain.trans hc
