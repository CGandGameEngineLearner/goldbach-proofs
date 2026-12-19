module

public import EHP.RealBetaIntegral
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

def natBetaIntegral (r s : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, x^r*(1-x)^s

theorem natBetaIntegral_eq_beta (r s : ℕ) :
    natBetaIntegral r s=realBetaIntegral ((r:ℝ)+1) ((s:ℝ)+1) := by
  simp only [natBetaIntegral,realBetaIntegral,add_sub_cancel_right,Real.rpow_natCast]

theorem natBetaIntegral_pos (r s : ℕ) : 0<natBetaIntegral r s := by
  rw [natBetaIntegral_eq_beta]
  exact realBetaIntegral_pos _ _ (by positivity) (by positivity)

theorem natBetaIntegral_eq_factorial (r s : ℕ) :
    natBetaIntegral r s=(r.factorial:ℝ)*s.factorial/(r+s+1).factorial := by
  rw [natBetaIntegral_eq_beta,realBetaIntegral_eq_gamma _ _ (by positivity) (by positivity),
    Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial]
  have he : (r:ℝ)+1+((s:ℝ)+1)=((r+s+1:ℕ):ℝ)+1 := by push_cast; ring
  rw [he,Real.Gamma_nat_eq_factorial]

theorem natBetaIntegral_succ_left (r s : ℕ) :
    natBetaIntegral (r+1) s=((r:ℝ)+1)/((r:ℝ)+s+2)*natBetaIntegral r s := by
  simp only [natBetaIntegral_eq_beta,Nat.cast_add,Nat.cast_one]
  rw [realBetaIntegral_add_one_left ((r:ℝ)+1) ((s:ℝ)+1) (by positivity) (by positivity)]
  congr 2
  ring

theorem natBetaIntegral_raw_moment (m q j : ℕ) (hj : j≤m) :
    natBetaIntegral (m-j) q/natBetaIntegral m q=
      ((m+q+1).choose j:ℝ)/(m.choose j:ℝ) := by
  have hN : j≤m+q+1 := by omega
  rw [natBetaIntegral_eq_factorial,natBetaIntegral_eq_factorial,
    Nat.cast_choose ℝ hN,Nat.cast_choose ℝ hj]
  have he : m+q+1-j=m-j+q+1 := by omega
  rw [he]
  have hmf : (m.factorial:ℝ)≠0 := by positivity
  have hqf : (q.factorial:ℝ)≠0 := by positivity
  have hjf : (j.factorial:ℝ)≠0 := by positivity
  have hlf : ((m-j).factorial:ℝ)≠0 := by positivity
  have hnf : ((m+q+1).factorial:ℝ)≠0 := by positivity
  have hsf : ((m-j+q+1).factorial:ℝ)≠0 := by positivity
  field_simp

end EHP
