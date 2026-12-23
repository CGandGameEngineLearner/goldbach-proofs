import Conjectures.PaperProblems.PrimitiveLDistinctGain.MeanSquare
import Conjectures.PaperProblems.PrimitiveLDistinctGain.OneSidedZeroCount

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter
open scoped Topology Classical
open Conjectures.PaperProblems.PrimitiveLDistinctGain.Kernel
open Conjectures.PaperProblems.PrimitiveLDistinctGain.QuarticMellin
open Conjectures.PaperProblems.PrimitiveLDistinctGain.OneSidedZeroCount

noncomputable section
namespace MBR.Close

def eligible (d : ℝ) := 0 < d ∧ d ≤ 1/1000 ∧
  ∀ u : ℝ, |u| ≤ d → 99/100 * rHat 0 ≤ rHat u

theorem exists_scale : ∃ d : ℝ, eligible d := by
  have hc : Continuous rHat := by unfold rHat Q; fun_prop
  have ht : ∀ᶠ u in 𝓝 (0:ℝ), 99/100 * rHat 0 ≤ rHat u :=
    (hc.continuousAt (x:=0)).eventually (eventually_ge_nhds (by linarith [rHat_zero_pos]))
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min (δ/2) (1/1000), by positivity,min_le_right _ _,fun u hu => hh ?_⟩
  rw [Real.dist_eq,sub_zero]
  linarith [hu.trans (min_le_left _ _)]

theorem shift_sq {x y : ℝ} (h : |x-y| ≤ 1/1000) : 1+y^2 ≤ (101/100)*(1+x^2) := by
  have hh : (y-x)^2 ≤ (1/1000:ℝ)^2 := by
    rw [←sq_abs,abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg (10*(y-x)-x/10)]

theorem shift_psi {x y : ℝ} (h : |x-y| ≤ 1/1000) :
    97/100 * psi x ≤ psi y := by
  have h1 := shift_sq h
  have h2 : 4+y^2 ≤ (101/100)*(4+x^2) := by linarith
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [psi,psi,←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [show 0 ≤ (1+x^2)*(4+x^2) by positivity]

theorem charge_kernel {T d : ℝ} (hT : 1 ≤ Real.log T) (hd : eligible d)
    {x y : ℝ} (h : |x-y| ≤ d / Real.log T) (s : ℝ) :
    9/10 * psi (s-x) * rHat 0 ≤
      psi (s-y) * rHat ((x-y)*Real.log T/(2*π)) := by
  have hp : 0 < Real.log T := by linarith
  have h1 : |(s-x)-(s-y)| ≤ 1/1000 := by
    rw [show (s-x)-(s-y) = y-x by ring,abs_sub_comm]
    exact h.trans ((div_le_self hd.1.le hT).trans hd.2.1)
  have he : |(x-y)*Real.log T/(2*π)| ≤ d := by
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by positivity : 0 < 2*π)]
    exact (div_le_self (by positivity) (by linarith [pi_gt_three])).trans ((le_div_iff₀ hp).mp h)
  have h2 := hd.2.2 _ he
  have h3 := shift_psi h1
  have h4 := rHat_zero_pos
  have h5 := psi_pos (s-x)
  apply le_trans _ (mul_le_mul h3 h2 (by positivity) (psi_nonneg _))
  nlinarith

variable {q : ℕ} [NeZero q]

def crowded (χ : DirichletCharacter ℂ q) (T d : ℝ) (z : ℂ) :=
  ∃ v ∈ ZFinset χ T, z ≠ v ∧ 0 < analyticOrderNatAt χ.LFunction v ∧
    |z.im-v.im| ≤ d / Real.log T

def charge (χ : DirichletCharacter ℂ q) (T d : ℝ) (z : ℂ) :=
  (analyticOrderNatAt χ.LFunction z : ℝ)^2 +
    if crowded χ T d z then (9/10:ℝ) * analyticOrderNatAt χ.LFunction z else 0

def isolated (χ : DirichletCharacter ℂ q) (T d : ℝ) :=
  (ZFinset χ T).filter fun z => 0 < analyticOrderNatAt χ.LFunction z ∧ ¬crowded χ T d z

theorem charge_nn (χ : DirichletCharacter ℂ q) (T d : ℝ) (z : ℂ) :
    0 ≤ charge χ T d z := by
  unfold charge
  split <;> positivity

theorem isolated_pair {χ : DirichletCharacter ℂ q} {T d : ℝ} {z w : ℂ}
    (hz : z ∈ isolated χ T d) (hw : w ∈ isolated χ T d) (hne : z ≠ w) :
    d / Real.log T < |z.im-w.im| := by
  obtain ⟨hw1,hw2,_⟩ := Finset.mem_filter.mp hw
  exact lt_of_not_ge fun h => (Finset.mem_filter.mp hz).2.2 ⟨w,hw1,hne,hw2,h⟩

theorem count_ineq (χ : DirichletCharacter ℂ q) (T d : ℝ) :
    (19/10:ℝ) * (∑ z ∈ ZFinset χ T, (analyticOrderNatAt χ.LFunction z:ℝ)) ≤
      (∑ z ∈ ZFinset χ T, charge χ T d z) + 9/10 * (isolated χ T d).card := by
  have he : (9/10:ℝ) * (isolated χ T d).card =
      ∑ z ∈ ZFinset χ T, if 0 < analyticOrderNatAt χ.LFunction z ∧ ¬crowded χ T d z
        then (9/10:ℝ) else 0 := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [he,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  unfold charge
  by_cases h : analyticOrderNatAt χ.LFunction z = 0
  · simp [h]
  have h1 : (1:ℝ) ≤ analyticOrderNatAt χ.LFunction z :=
    by exact_mod_cast (show 1 ≤ analyticOrderNatAt χ.LFunction z by omega)
  have h2 := Nat.pos_of_ne_zero h
  split_ifs <;> first | tauto | nlinarith

end MBR.Close
end
