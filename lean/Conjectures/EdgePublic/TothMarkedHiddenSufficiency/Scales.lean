import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup5

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

theorem scales {d : ℕ} (hd : 3 ≤ d) (β : ℝ) {W : ℕ → ℝ} (hp : ∀ l, 0 ≤ W l)
    (hW : Tendsto W atTop (𝓝 0)) :
    ∃ a K R : ℕ → ℕ, Tendsto a atTop atTop ∧ (∀ᶠ l in atTop, a l ≤ a_loc l) ∧
      (∀ᶠ l in atTop, 8 ≤ R l) ∧ (∀ᶠ l in atTop, 1 + (a l+1) * K l < R l) ∧
      Tendsto (fun l => ((2 * R l + 1 : ℕ) : ℝ) ^ d *
        Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ K l) atTop (𝓝 0) ∧
      Tendsto (fun l => ((4*R l+1:ℕ):ℝ)^d * W l) atTop (𝓝 0) := by
  let r (j : ℕ) := 2*(j+d)^2
  let P (l j : ℕ) := ((4*r j+1:ℕ):ℝ)^d * W l ≤ 1 / ((j+d:ℕ):ℝ)
  let a (l : ℕ) := Nat.findGreatest (P l) (a_loc l)
  let K (l : ℕ) := a l + d
  let R (l : ℕ) := r (a l)
  have hq (j) : ∀ᶠ l in atTop, j ≤ a_loc l ∧ P l j := by
    have ht := hW.const_mul (((4*r j+1:ℕ):ℝ)^d)
    rw [mul_zero] at ht
    filter_upwards [aInf.eventually (eventually_ge_atTop j),
      ht.eventually (gt_mem_nhds (by have : 0 < j+d := by omega
                                     positivity : (0:ℝ) < 1 / ((j+d:ℕ):ℝ)))]
      with l h₁ h₂ using ⟨h₁,h₂.le⟩
  have ha : Tendsto a atTop atTop := tendsto_atTop.mpr fun j =>
    (hq j).mono fun l h => Nat.le_findGreatest h.1 h.2
  have hk : Tendsto K atTop atTop := tendsto_atTop_mono (fun l => Nat.le_add_right _ _) ha
  have hkp (l) : 3 ≤ K l := hd.trans (Nat.le_add_left _ _)
  refine ⟨a,K,R,ha,Eventually.of_forall fun l => Nat.findGreatest_le _,
    Eventually.of_forall (fun l => ?_),Eventually.of_forall (fun l => ?_),?_,?_⟩
  · change 8 ≤ 2*(K l)^2
    nlinarith [hkp l]
  · change 1 + (a l+1)*K l < 2*(K l)^2
    have h : a l + 1 ≤ K l := by unfold K; omega
    nlinarith [hkp l]
  · have ht := ((tendsto_pow_const_div_const_pow_of_one_lt (2*d)
      (by norm_num : (1:ℝ)<2)).comp hk).const_mul (5^d * Real.exp (2 * (d:ℝ) * β))
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => by positivity)
    intro l
    have he : ((2 * R l + 1 : ℕ) : ℝ) ≤ 5 * (K l:ℝ)^2 := by
      exact_mod_cast (show 2*(2*(K l)^2)+1 ≤ 5*(K l)^2 by nlinarith [hkp l])
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) he d) (Real.exp_pos _).le) (by positivity)).trans_eq ?_
    simp only [Function.comp_apply, mul_pow, pow_mul]
    ring
  · have ht := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hk)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun l => mul_nonneg (by positivity) (hp l))
    exact (hq 0).mono fun l h => Nat.findGreatest_spec h.1 h.2

end
end Hide801
