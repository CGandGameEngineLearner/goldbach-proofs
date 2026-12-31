import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Near
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Scales
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepApprox

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l n i j : ℕ} {β : ℝ}

variable {M P c : ℝ}

def diff (d l : ℕ) (β : ℝ) (D : E d l → ℝ) (n : ℕ) (f : (ℕ → ℝ) → ℝ) :=
  avg d l β (fun σ => (walk D n f σ - walk (flat d l) n f σ)^2)

lemma diff_zero (hd : 3 ≤ d) (hβ : 0 ≤ β)
    (h : Mark783.HitSmall d β) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {D : ∀ l, E d l → ℝ} (hp : ∀ l, Prob (D l))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hD : ∀ l e, D l e ≤ b l)
    (n : ℕ) {f : (ℕ → ℝ) → ℝ} (hf : bl f) :
    Tendsto (fun l => diff d l β (D l) n f) atTop (𝓝 0) := by
  let W (l) := max (b l) (1 / (V d l:ℝ))
  have hW (l) : 0 ≤ W l := le_trans (by positivity) (le_max_right _ _)
  have hw (l e) : D l e ≤ W l := (hD _ _).trans (le_max_left _ _)
  have hv (l e) : flat d l e ≤ W l := by
    apply le_trans _ (le_max_right _ _)
    unfold flat
    rw [card_E,Nat.cast_mul]
    apply one_div_le_one_div_of_le (Mark783.volP d l)
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast show 1 ≤ d by omega)
  have ht : Tendsto W atTop (𝓝 0) := by
    simpa only [W,max_self] using hb.max ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (Mark783.volInf hd))
  obtain ⟨a,K,R,ha,ha',hR,hfit,hball,hz⟩ := scales hd β hW ht
  obtain ⟨B,hB,hs⟩ := sep_approx hd hβ h sp ha ha' hR hfit hball n f hf
  have hthin : Tendsto (fun l => thin d (n+n) (R l) (W l)) atTop (𝓝 0) := by
    simpa only [thin, mul_assoc, mul_left_comm, mul_comm, mul_zero, zero_mul] using
      ((hz.const_mul (d:ℝ)).const_mul ((n+n:ℕ):ℝ)).const_mul ((n+n:ℕ):ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he1 : 0 < ε / 16 := by positivity
  filter_upwards [hs (ε/16) he1,hthin.eventually (gt_mem_nhds he1)] with l hl hq
  have hnn : 0 ≤ diff d l β (D l) n f := avg_nonneg _ _ hβ fun σ => sq_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnn]
  refine lt_of_le_of_lt (walk_sq (n:=n) (R:=R l) hβ (hW l) (hp l)
    (flat_prob hd l) (hw l) (hv l) (hB l) he1.le hf.1 hl) ?_
  linarith only [hq,he]

end
end Hide801
