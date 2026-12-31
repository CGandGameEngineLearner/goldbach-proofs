import Conjectures.EdgePublic.TothConditionalHistoryPath.Reconnection
import Conjectures.EdgePublic.TothConditionalHistoryPath.InitialDistance
namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section

theorem initialBound {d l : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hCp : 0 < C_p) :
    let r := r_param d l
    let k := k_param d l
    let u := eta_L d l a
    boxCutAvg d l r k (fun z t => avg d l a (fun σ => unifK k (fun τ =>
      distK k u (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))
        (segPerm σ (shiftedCut t z) (shiftedCut_injective t z) * τ)))) ≤
      (20 * C_p + 20) / Real.sqrt (k : ℝ) := by
  intro r k u
  have hk16 : 16 ≤ k := spec.hk_ge16
  have hk : 1 ≤ k := by omega
  have hu : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 1/4).trans spec.heta_lo
  let s := Real.sqrt (k:ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hb : avg d l a (topK k) ≤ 11/s + u :=
    (topAvg k _ ha0).trans (add_le_add (budgetTop hd spec.hk_ge16 spec.hsqrt_k_le) le_rfl)
  have hq : |coupled (d := d) (l := l) r k a (fun σ _ => topK k σ) - avg d l a (topK k)| ≤ 3/s := by
    rw [coupled_project]
    exact spec.hQ25 (topK k) (topBound k)
  have htop : coupled (d := d) (l := l) r k a (fun σ _ => topK k σ) - u ≤ 14/s := by
    rw [div_eq_mul_inv] at hb hq ⊢
    linarith only [hb,(abs_le.mp hq).2]
  have hm : boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
      |cutMass σ (shiftedCut t z) (shiftedCut_injective t z) - u|)) ≤ C_p/s := spec.hmass
  have hw : boxCutAvg d l r k (fun z t => avg d l a (fun σ =>
      Real.sqrt (∑ i, (segWeight σ (shiftedCut t z) (shiftedCut_injective t z) i)^2))) ≤
      C_p/s := spec.hsqrt_wsq
  refine (boxCutAvg_mono (fun z t => avg_mono d l a ha0 _ _
    (fun σ => initialDistance hk u hu σ (shiftedCut t z) (shiftedCut_injective t z)))).trans ?_
  simp only [avg_add, avg_sub, avg_mul_const, avg_const, boxCutAvg_add,
    boxCutAvg_sub, boxCutAvg_smul]
  rw [boxCutAvg_const (r := r) (k := k) spec.hr_le spec.hkr u]
  have hpos : 0 ≤ C_p * s⁻¹ := by positivity
  have hp : 0 < s⁻¹ := by positivity
  unfold coupled at htop
  simp only [div_eq_mul_inv] at hm hw htop ⊢
  linarith only [hm,hw,htop,hpos,hp]

end
end Path765
