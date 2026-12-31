import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RPairBounds

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}

open History726 Hide801
variable {h a R K n : ℕ}

variable {i j : ℕ} {β M P c : ℝ}

variable {F : Perm (X d l) → ℝ} {root : Fin r → X d l} {ε C : ℝ} {e : Fin h → E d l}

lemma rpair_finite {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hβ : 0 ≤ β)
    (hf : ∀ σ, |F σ| ≤ 2) {hij : i+j=h} (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hp : RPoint root F hij a R ε C)
    (hR : 8 ≤ R) (hsep : PairSep d l R h e) (hfar : RFar root R e)
    (hfit : 1 + (a+1)*K < R) (ha : a ≤ a_loc l)
    (hn : ⌊(V d l:ℝ) / scale (k_param d l)⌋₊ ≤ n) :
    |rJ β F hij e - rH β F a e| ≤
      12 / Real.sqrt (k_param d l:ℝ) +
      (8 * (((h+r:ℕ):ℝ) * hopLoss d R K β) +
      ((ε + C*(P / Real.sqrt (k_param d l:ℝ) + (a:ℝ)/V d l + 1/k_param d l)) +
      4 * total h (r+sepN h) (k_param d l) 0 2 P 0
        (avg d l β (med (Fin.append root (sepRoot e)) a n)))) := by
  let k := k_param d l
  let p := r_param d l
  let A := Fin.append root (sepRoot e)
  let U (z : X d l) (t : BoxInj d l p k) (σ : Perm (X d l)) :=
    unifK k (fun π => rProd F hij e (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) π))
  let B (z : X d l) (t : BoxInj d l p k) (σ : Perm (X d l)) := rCut F z t σ (countEff a e σ)
  let W (z : X d l) (t : BoxInj d l p k) (σ : Perm (X d l)) :=
    cost A a n h 0 2 (eta_L d l β) β σ (shiftedCut t z) (shiftedCut_injective t z)
  let S (z : X d l) (t : BoxInj d l p k) (σ : Perm (X d l)) :=
    size σ (shiftedCut t z) (shiftedCut_injective t z)
  have hpt (z : X d l) (t : BoxInj d l p k) :
      |avg d l β (U z t) - avg d l β (B z t)| ≤
        8 * (((h+r:ℕ):ℝ) * hopLoss d R K β) +
        ((ε + C*(avg d l β (S z t) + (a:ℝ)/V d l + 1/k)) + 4 * avg d l β (W z t)) := by
    have hu (σ) : |U z t σ| ≤ 4 := runif_bd (fun _ => rprod_bd hf hij e _)
    have hb (σ) : |B z t σ| ≤ 4 := rcut_bd hf _ _ _ _
    have hs (σ) : 0 ≤ ε + C*(S z t σ + (a:ℝ)/V d l + 1/k) := by unfold S size; positivity
    let Z (σ : Perm (X d l)) := ε + C*(S z t σ + (a:ℝ)/V d l + 1/k) + 4*W z t σ
    have hw (σ) : 0 ≤ W z t σ := sep_cost_nn σ _ _
    have ht : ∀ n w, HopClear R K (extE hd root e) n w →
        |U z t (net d l n w) - B z t (net d l n w)| ≤ Z (net d l n w) := by
      intro b w hc
      let σ := net d l b w
      by_cases hsafe : Safe A a σ (shiftedCut t z)
      · obtain ⟨hg,hs',hg'⟩ := guards hsep hfar hfit hc hsafe
        have hh : HopClear R K e b w := by
          intro i x hx
          exact hc (Fin.castAdd r i) x (by simpa [extE] using hx)
        have hk := sp.hk_ge16
        have hf' := hp (by omega) hR hsep hg hg' hs'
        dsimp only at hf'
        rw [← countEff_ball hfit hh] at hf'
        exact le_add_of_le_of_nonneg hf' (mul_nonneg (by norm_num) (hw _))
      · have hz : 2 ≤ W z t σ := sep_fail (shiftedCut_injective t z) ha hn hsafe
        refine (abs_sub _ _).trans ((add_le_add (hu σ) (hb σ)).trans ?_)
        change (4:ℝ)+4 ≤ Z σ
        unfold Z
        linarith only [hs σ,hz]
    have hh := rseq hβ (extE hd root e) hu hb (Z:=Z)
      (fun σ => add_nonneg (hs σ) (mul_nonneg (by norm_num) (hw σ))) ht
    simpa only [Z,avg_add,avg_mul_const,avg_const] using hh
  refine (abs_sub_le _ (recon β (rProd F hij e)) _).trans
    (add_le_add (rrecon sp (rprod_bd hf hij e)) ?_)
  change |boxCutAvg d l p k (fun z t => avg d l β (U z t)) -
    boxCutAvg d l p k (fun z t => avg d l β (B z t))| ≤ _
  rw [← boxCutAvg_sub]
  refine (boxCutAvg_abs_le _).trans ((boxCutAvg_mono hpt).trans ?_)
  have hw := cost_bound (root:=A) (m:=h) (s:=a) (n:=n) (ε:=0) (η:=eta_L d l β)
    sp (by norm_num : (0:ℝ) ≤ 2)
  simp only [sub_self,abs_zero] at hw
  simp only [p,k,boxCutAvg_add,boxCutAvg_smul,boxCutAvg_const sp.hr_le sp.hkr]
  exact add_le_add le_rfl (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add sp.hsqrt_wsq le_rfl) le_rfl) hC))
    (mul_le_mul_of_nonneg_left hw (by norm_num)))

end
end Mask847
