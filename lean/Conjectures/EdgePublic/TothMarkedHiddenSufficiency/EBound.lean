import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.EMiss
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RBase
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PPhysH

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

lemma halfBound {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c)
    (hβ : 0 ≤ β) {D : E d l → ℝ} (hD : Prob D) {n h : ℕ} (hn : 0 < n)
    (hh : 0 < h) (hp : 1 ≤ p) (hp' : p ≤ k_param d l)
    {F : Perm (X d l) → ℝ} (hf : ∀ σ, |F σ| ≤ 2) (a : ℕ) :
    halfCut β a D h F ≤ rnorm d l p β F + 16*p/((h:ℝ)*(1/(4*n))) +
       8*avg d l β (fun σ => (1-effProb a D σ)^n) := by
  let k := k_param d l
  let r := r_param d l
  let G := fun (z : X d l) (t : BoxInj d l r k) (σ : Perm (X d l)) (π : Perm (Fin k)) =>
    F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) π)
  have hk : 2 ≤ k := le_trans (by decide : 2 ≤ 16) sp.hk_ge16
  let cost := 16*p/((h:ℝ)*(1/(4*n)))
  let miss := fun σ => (1-effProb a D σ)^n
  have hpt (z : X d l) (t : BoxInj d l r k) :
      avg d l β (fun σ => eng ((move (effProb a D σ/2))^[h] (G z t σ))) ≤
      avg d l β (fun σ => eng (H_m k p (G z t σ))) + cost + 8*avg d l β miss := by
    have hb (σ) := scalar_bound (eff_bounds a hD σ).1 (eff_bounds a hD σ).2 hk hp hp'
      (F:=G z t σ) (fun π => hf _) hn hh
    have hz := avg_mono d l β hβ _ _ hb
    rw [avg_add,avg_add,avg_const,avg_mul_const] at hz
    exact hz
  have hu := boxCutAvg_mono hpt
  rw [boxCutAvg_add,boxCutAvg_add,boxCutAvg_const sp.hr_le sp.hkr,
    boxCutAvg_const sp.hr_le sp.hkr] at hu
  exact hu

lemma halfSmall {d : ℕ} (hd : 3 ≤ d) (hβ : 0 ≤ β) (hc : 0 < c)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a K R : ℕ → ℕ} (ha : ∀ᶠ l in atTop, a l ≤ a_loc l)
    (hfit : ∀ᶠ l in atTop, 1 + (a l+1)*K l < R l)
    (hball : Tendsto (fun l => hopLoss d (R l) (K l) β) atTop (𝓝 0))
    {W : ℕ → ℝ} (hw : Tendsto (fun l => ((4*R l+1:ℕ):ℝ)^d * W l) atTop (𝓝 0))
    (hW : ∀ l, 0 ≤ W l) {D : ∀ l, E d l → ℝ} (hD : ∀ l, Prob (D l))
    (hDW : ∀ l e, D l e ≤ W l)
    {F : ∀ l, Perm (X d l) → ℝ} (hf : ∀ l σ, |F l σ| ≤ 2)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ p : ℕ, 1 ≤ p ∧ ∀ᶠ l in atTop, rnorm d l p β (F l) ≤ ε)
    (hi : ∀ h : ℕ, Tendsto (fun l => avg d l β (fun σ => (halfPhys (D l) h (F l) σ)^2) -
      halfCut β (a l) (D l) h (F l)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, ∀ᶠ l in atTop,
      avg d l β (fun σ => (halfPhys (D l) h (F l) σ)^2) ≤ ε := by
  intro ε hε
  obtain ⟨p,hp,rp⟩ := hs (ε/4) (by positivity)
  obtain ⟨n,hn,ms⟩ := missSmall hd hβ hc sp ha hfit hball hw hW hD hDW
    (ε:=ε/32) (by positivity)
  have hq : Tendsto (fun h : ℕ => 16*p/((h:ℝ)*(1/(4*n)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  obtain ⟨h,hh,hcst⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hq.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  refine ⟨h,?_⟩
  filter_upwards [sp,rp,ms,(kInf hd).eventually (eventually_ge_atTop p),
    (hi h).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with l hl hr hm hp' hq'
  have hb := halfBound hl hβ (hD l) hn hh hp hp' (hf l) (a l)
  linarith only [hb,hr,hm,hq',hcst]

end
end Mask847
