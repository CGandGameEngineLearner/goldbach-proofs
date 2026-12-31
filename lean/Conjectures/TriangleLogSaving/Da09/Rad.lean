import Conjectures.TriangleLogSaving.Da09.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

theorem rad {K : ℕ} {h : ℝ} (hk : 1 ≤ K) (hh : 0 < h) (hs : h*K ≤ 1/100000) :
    ∃ r : ℝ, 1+160*h ≤ r ∧ r ≤ 2*(1-200*h) ∧ r^K = (1+200*h)*2^(K-1) := by
  have hr : h ≤ 1/100000 := by
    have ht : (1:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith
  have hlt : 1+160*h ≤ 2*(1-200*h) := by linarith
  have hf : Continuous fun x : ℝ => x^K := by fun_prop
  suffices hs : (1+200*h)*2^(K-1) ∈ (fun x : ℝ => x^K) '' Set.Icc (1+160*h) (2*(1-200*h)) by
    obtain ⟨x,hx,he⟩ := hs
    exact ⟨x,hx.1,hx.2,he⟩
  apply intermediate_value_Icc hlt hf.continuousOn
  constructor
  · conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
  · rw [mul_pow]
    have ha : 1+200*h ≤ 2*(1-200*h)^K := by
      have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ -(200*h) by linarith) K
      rw [← sub_eq_add_neg] at ht
      linarith
    calc
      _ ≤ 2*(1-200*h)^K*2^(K-1) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by
        have hb : (2:ℝ)^K = 2^(K-1)*2 := by nth_rw 1 [← Nat.sub_add_cancel hk]; rw [pow_succ]
        rw [hb]
        ring
end Lad
