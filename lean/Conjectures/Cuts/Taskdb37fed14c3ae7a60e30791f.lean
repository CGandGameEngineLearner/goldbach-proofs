import Mathlib
import Main
import Conjectures.Cuts.Cut424b3cee2c70eb500b1209bb
import Conjectures.Cuts.Task6a8e353356cd9be8910d6a57
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-
Two-sided Mertens tail estimate on the far range x > exp 100.

Assembly. The desk's decomposition Conjectures.Cuts.Cut424b3cee2c70eb500b1209bb reduces the
frozen statement to its two cut children:
  child 1 (L-goldbach-cut-200a38c59daebc5a6b312766): for every t > exp 100,
    |theta t - t| <= (1/1000000) t / log t;
  child 2 (L-goldbach-cut-6a8e353356cd9be8910d6a57, merged): the theta -> strict-cutoff
    reciprocal-sum transfer, imported here.
Child 1 is proved below, copied (adapted, namespace renamed) from the fleet proof
/home/Saladday/goldbach-swarm/proofs/L-goldbach-cut-200a38c59daebc5a6b312766/w161-1796038828.lean
(worker w161): the Riemann hypothesis is available from the pinned GRH package, so the
Schoenfeld bound of Conjectures.Goldbach.RhSchoenfeldPsi gives
|psi x - x| <= sqrt x (log x)^2 / (8 pi) for x >= 73.2, and
Conjectures.Goldbach.ExplicitPsiSubTheta turns it into
|theta x - x| <= sqrt x ((log x)^2 / (8 pi) + log 4 + 2 log x).
For log x >= 100 the bracket is at most (log x)^2, and the elementary estimate
(log x)^3 <= exp (log x / 2) / 1000000 finishes, since exp (log x / 2) = sqrt x.

The theta transfer and the bracket estimate are adapted from the sibling proof of
L-goldbach-cut-6e4dfbb5f5cfbf680e9716bf (worker w163).
-/

namespace Conjectures.Cuts.Taskdb37fed14c3ae7a60e30791f_aux

open Finset Real

theorem rhHalfPlane : ∀ s : ℂ, (1/2:ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hz
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      simp
    rw [hre] at hs
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := riemannHypothesis s hz htriv hs1
  linarith

theorem psi_bound (hRH : ∀ s : ℂ, (1/2:ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (x : ℝ) (hx : (73.2:ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤ Real.sqrt x * (Real.log x)^2 / (8 * Real.pi) := by
  have h := Conjectures.Goldbach.RhSchoenfeldPsi hRH x hx
  rwa [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev] at h

theorem theta_bound (hRH : ∀ s : ℂ, (1/2:ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (t : ℝ) (ht : (73.2:ℝ) ≤ t) :
    |Chebyshev.theta t - t| ≤
      Real.sqrt t * (Real.log t)^2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
        2 * Real.sqrt t * Real.log t := by
  have h2 : (2:ℝ) ≤ t := by linarith
  have hψ := psi_bound hRH t ht
  have hdiff := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound h2)
  have h := abs_sub_le (Chebyshev.theta t) (Chebyshev.psi t) t
  rw [abs_of_nonpos (by linarith [hdiff.1] : Chebyshev.theta t - Chebyshev.psi t ≤ 0)] at h
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hrpow : t ^ (1 / 3 : ℝ) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hstep : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 2 * Real.sqrt t * Real.log t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by norm_num)) hlog
  calc |Chebyshev.theta t - t|
      ≤ (Chebyshev.psi t - Chebyshev.theta t) + |Chebyshev.psi t - t| := by linarith only [h]
    _ ≤ (Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t) +
          Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := add_le_add hdiff.2 hψ
    _ ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
          2 * Real.sqrt t * Real.log t := by linarith only [hstep]

theorem log_budget {L : ℝ} (hL : 100 ≤ L) :
    L ^ 2 / (8 * Real.pi) + Real.log 4 + 2 * L ≤ L ^ 2 := by
  have hpi : (8:ℝ) * Real.pi ≥ 24 := by linarith [Real.pi_gt_three]
  have h1 : L ^ 2 / (8 * Real.pi) ≤ L ^ 2 / 24 :=
    div_le_div_of_nonneg_left (sq_nonneg L) (by norm_num : (0:ℝ) < 24) hpi
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have h2 : L ^ 2 ≥ 100 * L := by nlinarith
  nlinarith

theorem env_theta (hRH : ∀ s : ℂ, (1/2:ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (h100 : 100 ≤ Real.log t) :
    |Chebyshev.theta t - t| ≤ Real.sqrt t * (Real.log t)^2 := by
  have hexp : Real.exp 100 ≤ t := (Real.le_log_iff_exp_le ht0).mp h100
  have ht : (73.2:ℝ) ≤ t := by linarith [Real.add_one_le_exp (100:ℝ)]
  have h := theta_bound hRH t ht
  have hb := log_budget h100
  have hring : Real.sqrt t * ((Real.log t)^2 / (8 * Real.pi) + Real.log 4 + 2 * Real.log t) =
      Real.sqrt t * (Real.log t)^2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
        2 * Real.sqrt t * Real.log t := by ring
  calc |Chebyshev.theta t - t|
      ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
          2 * Real.sqrt t * Real.log t := h
    _ = Real.sqrt t * ((Real.log t)^2 / (8 * Real.pi) + Real.log 4 + 2 * Real.log t) := hring.symm
    _ ≤ Real.sqrt t * (Real.log t)^2 := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg t)

theorem exp_fifty_ge : (10:ℝ)^12 ≤ Real.exp 50 := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2:ℝ)^50 ≤ (Real.exp 1)^50 := pow_le_pow_left₀ (by positivity) h2 50
  have hexp : (Real.exp 1)^50 = Real.exp 50 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hnum : (10:ℝ)^12 ≤ (2:ℝ)^50 := by norm_num
  linarith

theorem log_cube_le {L : ℝ} (hL : (100:ℝ) ≤ L) :
    L ^ 3 ≤ (1 / 1000000 : ℝ) * Real.exp (L / 2) := by
  have hs : (0:ℝ) ≤ L - 100 := by linarith
  have h1 : (1:ℝ) + (L - 100) / 6 ≤ Real.exp ((L - 100) / 6) := by
    have h := Real.add_one_le_exp ((L - 100) / 6)
    linarith
  have h2 : (1 + (L - 100) / 6) ^ 3 ≤ (Real.exp ((L - 100) / 6)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (Real.exp ((L - 100) / 6)) ^ 3 = Real.exp ((L - 100) / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : L ≤ 100 * (1 + (L - 100) / 6) := by linarith
  have h5 : L ^ 3 ≤ (100:ℝ) ^ 3 * (1 + (L - 100) / 6) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity) h4 3
    linarith [h]
  have h6 : (100:ℝ) ^ 3 ≤ (1 / 1000000 : ℝ) * Real.exp 50 := by
    have h := exp_fifty_ge
    have h' : (100:ℝ) ^ 3 = (10:ℝ) ^ 6 := by norm_num
    have h'' : (1 / 1000000 : ℝ) * (10:ℝ) ^ 12 = (10:ℝ) ^ 6 := by norm_num
    linarith
  have harg : (50:ℝ) + (L - 100) / 2 = L / 2 := by ring
  calc L ^ 3 ≤ (100:ℝ) ^ 3 * (1 + (L - 100) / 6) ^ 3 := h5
    _ ≤ (100:ℝ) ^ 3 * Real.exp ((L - 100) / 2) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity)
    _ ≤ ((1 / 1000000 : ℝ) * Real.exp 50) * Real.exp ((L - 100) / 2) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = (1 / 1000000 : ℝ) * (Real.exp 50 * Real.exp ((L - 100) / 2)) := by ring
    _ = (1 / 1000000 : ℝ) * Real.exp (L / 2) := by
        rw [← Real.exp_add, harg]

theorem child1 (x : ℝ) (hx : Real.exp (100 : ℝ) < x) :
    |Chebyshev.theta x - x| ≤ (1 / 1000000 : ℝ) * x / Real.log x := by
  have hx0 : 0 < x := (Real.exp_pos 100).trans hx
  have hL : (100:ℝ) < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx
  have hpos : 0 < Real.log x := by linarith
  have henv : |Chebyshev.theta x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 :=
    env_theta rhHalfPlane hx0 hL.le
  have hcube : (Real.log x) ^ 3 ≤ (1 / 1000000 : ℝ) * Real.exp (Real.log x / 2) :=
    log_cube_le hL.le
  have hhalf : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.exp_half, Real.exp_log hx0]
  rw [hhalf] at hcube
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hmul : Real.sqrt x * (Real.log x) ^ 3 ≤ (1 / 1000000 : ℝ) * x := by
    have h := mul_le_mul_of_nonneg_left hcube (Real.sqrt_nonneg x)
    have h' : Real.sqrt x * ((1 / 1000000 : ℝ) * Real.sqrt x) = (1 / 1000000 : ℝ) * x := by
      calc Real.sqrt x * ((1 / 1000000 : ℝ) * Real.sqrt x)
          = (1 / 1000000 : ℝ) * (Real.sqrt x * Real.sqrt x) := by ring
        _ = (1 / 1000000 : ℝ) * x := by rw [hsq]
    linarith
  calc |Chebyshev.theta x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 := henv
    _ ≤ (1 / 1000000 : ℝ) * x / Real.log x := by
        rw [le_div_iff₀ hpos]
        have hring : Real.sqrt x * (Real.log x) ^ 2 * Real.log x =
            Real.sqrt x * (Real.log x) ^ 3 := by ring
        linarith

end Conjectures.Cuts.Taskdb37fed14c3ae7a60e30791f_aux

theorem Conjectures.Cuts.Taskdb37fed14c3ae7a60e30791f :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ∧ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1 := by
  exact Conjectures.Cuts.Cut424b3cee2c70eb500b1209bb
    (fun t ht => Conjectures.Cuts.Taskdb37fed14c3ae7a60e30791f_aux.child1 t ht)
    Conjectures.Cuts.Task6a8e353356cd9be8910d6a57
