import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.EAbsent
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup5

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}

open Hide801
variable {β M P c : ℝ}

lemma missSmall {d : ℕ} (hd : 3 ≤ d) (hβ : 0 ≤ β)
    (hc : 0 < c) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a K R : ℕ → ℕ} (ha : ∀ᶠ l in atTop, a l ≤ a_loc l)
    (hfit : ∀ᶠ l in atTop, 1 + (a l+1)*K l < R l)
    (hball : Tendsto (fun l => hopLoss d (R l) (K l) β) atTop (𝓝 0))
    {W : ℕ → ℝ} (hw : Tendsto (fun l => ((4*R l+1:ℕ):ℝ)^d * W l) atTop (𝓝 0))
    (hW : ∀ l, 0 ≤ W l) {D : ∀ l, E d l → ℝ} (hD : ∀ l, Prob (D l))
    (hDW : ∀ l e, D l e ≤ W l) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ l in atTop,
      avg d l β (fun σ => (1-effProb (a l) (D l) σ)^n) ≤ ε := by
  obtain ⟨l₀,hl₀⟩ := sp.exists
  have hc1 : c ≤ 1 := hl₀.hlam_lo.trans hl₀.hlam_hi
  have hc' : 0 ≤ 1-c/2 := by linarith
  have ha' := tendsto_pow_atTop_nhds_zero_of_lt_one hc' (show 1-c/2 < 1 by linarith)
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ha'.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
  have hk : Tendsto (fun l => (k_param d l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (kInf hd)
  have h₁ := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hk).add (hball.const_mul 2)
  rw [mul_zero,zero_add] at h₁
  have ht : Tendsto (fun l => thin d n (R l) (W l)) atTop (𝓝 0) := by
    simpa only [thin,mul_left_comm ((d:ℕ):ℝ),mul_zero] using
      (((hw.const_mul (d:ℝ)).const_mul (n:ℝ)).const_mul (n:ℝ))
  have h₂ := ((hball.const_mul (n:ℝ)).const_mul 2).add ht
  rw [mul_zero,mul_zero,zero_add] at h₂
  refine ⟨n,hn,?_⟩
  filter_upwards [ha,sp,hfit,h₁.eventually (gt_mem_nhds (show 0 < c/2 by positivity)),
    h₂.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with l h1 h2 h3 h4 h5
  let y := lambda_ball d l (by omega) (R l) (a l) β
  have hl : c/2 ≤ y := by
    exact le_trans (by linarith only [h4]) (lam_floor h2 hβ h1 h3)
  have hpl : (1-y)^n ≤ (1-c/2)^n :=
    pow_le_pow_left₀ (sub_nonneg.mpr (lambda_ball_bounds _ _ _ hβ).2)
      (sub_le_sub_left hl _) n
  refine (absent (hd:=hd) hβ h3 (hD l) (hW l) (hDW l) n).trans ?_
  rw [add_assoc]
  exact (add_le_add (hpl.trans hn'.le) h5.le).trans_eq (add_halves ε)

end
end Mask847
