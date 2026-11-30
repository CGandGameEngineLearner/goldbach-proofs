import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction

namespace ButheAnchor

theorem hyperbola {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ Ioc 0 N, ∑ v ∈ n.divisorsAntidiagonal, f v.1 v.2) =
    ∑ d ∈ Ioc 0 N, ∑ k ∈ Ioc 0 (N/d), f d k := by
  rw [sum_sigma' (f := fun n (v : ℕ × ℕ) => f v.1 v.2), sum_sigma' (f := fun d k => f d k)]
  refine sum_bij' (fun x _ => ⟨x.2.1,x.2.2⟩) (fun y _ => ⟨y.1*y.2,(y.1,y.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d, k⟩ hm
    simp only [mem_sigma,mem_Ioc,Nat.mem_divisorsAntidiagonal] at hm ⊢
    obtain ⟨⟨hn, hnN⟩,e,_⟩ := hm
    change d*k=n at e
    subst n
    have hd : 0 < d := Nat.pos_of_mul_pos_right hn
    have hk : 0 < k := Nat.pos_of_mul_pos_left hn
    exact ⟨⟨hd,(Nat.le_mul_of_pos_right d hk).trans hnN⟩,
      hk,(Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hnN)⟩
  · rintro ⟨d,k⟩ hm
    simp only [mem_sigma,mem_Ioc,Nat.mem_divisorsAntidiagonal] at hm ⊢
    obtain ⟨⟨hd,_⟩,hk,hle⟩ := hm
    have hpos := Nat.mul_pos hd hk
    have hb := (Nat.le_div_iff_mul_le hd).mp hle
    exact ⟨⟨hpos,by simpa [Nat.mul_comm] using hb⟩, trivial,hpos.ne'⟩
  · rintro ⟨n,d,k⟩ hm
    have e := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hm).2).1
    change d*k=n at e
    subst n
    rfl
  · intros; rfl
  · intros; rfl

/-- Absolute anchor identity. Constants or offsets for psi are not inputs. -/
theorem psi_via_factorials (N : ℕ) :
    Chebyshev.psi N = ∑ d ∈ Ioc 0 N, (μ d : ℝ) * Real.log (N/d).factorial := by
  simp only [Chebyshev.psi,Nat.floor_natCast]
  rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply,
    ArithmeticFunction.intCoe_apply]
  rw [hyperbola N (fun d k => (μ d:ℝ) * Real.log k)]
  apply sum_congr rfl
  intro d hd
  rw [← mul_sum, Real.sum_log_eq_log_factorial]

/-- The Stirling remainder with its absolute constant eliminated. -/
noncomputable def remainder (n : ℕ) : ℝ :=
  Real.log n.factorial - ((n:ℝ)+1/2)*Real.log n + n

private theorem remainder_eq {n : ℕ} (hn : 0 < n) :
    remainder n = Real.log (Stirling.stirlingSeq n) + Real.log 2 / 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [remainder,Stirling.log_stirlingSeq_formula,Real.log_mul (by norm_num) hn'.ne',
    Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

theorem stirlingWindow {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    remainder k - 1/(12*(k:ℝ)) ≤ remainder n ∧ remainder n ≤ remainder k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkn
  let f (i : ℕ) := Real.log (Stirling.stirlingSeq (r+i+1))
  let g (i : ℕ) : ℝ := 1/(12*((r:ℝ)+i+1))
  have ht (i : ℕ) (_ : i ∈ range m) : f i - f (i+1) ≤ g i - g (i+1) := by
    have h := Stirling.log_stirlingSeq_sdiff_le (r+i+1)
    dsimp [f,g]
    rw [show r+(i+1)+1 = (r+i+1)+1 by omega]
    apply h.trans_eq
    push_cast
    field_simp
    ring
  have hs := sum_le_sum ht
  rw [sum_range_sub',sum_range_sub'] at hs
  have hg : 0 ≤ g m := by dsimp [g]; positivity
  have ha := Stirling.log_stirlingSeq'_antitone (show r ≤ r+m by omega)
  simp only [Function.comp_apply] at ha
  have hn : 0 < r+1+m := by omega
  rw [remainder_eq (by omega : 0 < r+1), remainder_eq hn]
  simp only [f,g,Nat.cast_zero,add_zero] at hs hg
  rw [show r+1+m=r+m+1 by omega]
  push_cast
  constructor <;> linarith

end ButheAnchor
