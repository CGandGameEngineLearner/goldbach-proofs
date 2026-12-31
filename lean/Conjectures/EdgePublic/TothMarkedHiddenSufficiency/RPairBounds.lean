import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RPair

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

variable {F : Perm (X d l) → ℝ}
lemma rprod_bd (hf : ∀ σ, |F σ| ≤ 2) (hij : i+j=h) (e : Fin h → E d l) (σ : Perm (X d l)) :
    |rProd F hij e σ| ≤ 4 := by
  unfold rProd
  rw [abs_mul]
  exact (mul_le_mul (hf _) (hf _) (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma runif_bd {f : Perm (Fin k) → ℝ} (hf : ∀ π, |f π| ≤ 4) : |unifK k f| ≤ 4 := by
  apply abs_le.mpr
  exact ⟨(unifK_const k (-4)).symm.le.trans (unifK_mono fun π => (abs_le.mp (hf π)).1),
    (unifK_mono fun π => (abs_le.mp (hf π)).2).trans (unifK_const k 4).le⟩

lemma rcut_bd (hf : ∀ σ, |F σ| ≤ 2) (z : X d l) (t : BoxInj d l p k) (σ : Perm (X d l))
    (N : ℕ) : |rCut F z t σ N| ≤ 4 := by
  let G := fun π => F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) π)
  apply runif_bd
  intro π
  rw [abs_mul]
  exact (mul_le_mul (hf _) (K_op_iter_abs_le k G (by norm_num : (0:ℝ) ≤ 2)
    (fun _ => hf _) N π) (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma ravg_bd (hβ : 0 ≤ β) (hf : ∀ σ, |F σ| ≤ 4) : |avg d l β F| ≤ 4 :=
  (avg_abs_le d l hβ _).trans ((avg_mono d l β hβ _ (fun _ => (4:ℝ)) hf).trans_eq
    (avg_const _ _ _ _))

lemma rh_bd {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hβ : 0 ≤ β)
    (hf : ∀ σ, |F σ| ≤ 2) (e : Fin h → E d l) (a : ℕ) : |rH β F a e| ≤ 4 := by
  exact (boxCutAvg_abs_le _).trans ((boxCutAvg_mono
    (fun z t => ravg_bd hβ (fun σ => rcut_bd hf z t σ (countEff a e σ)))).trans_eq
      (boxCutAvg_const sp.hr_le sp.hkr _))

lemma rjh_bd {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hβ : 0 ≤ β)
    (hf : ∀ σ, |F σ| ≤ 2) (hij : i+j=h) (e : Fin h → E d l) (a : ℕ) :
    |rJ β F hij e - rH β F a e| ≤ 8 :=
  (abs_sub _ _).trans ((add_le_add (ravg_bd hβ (rprod_bd hf hij e)) (rh_bd sp hβ hf e a)).trans
    (by norm_num))

lemma rrecon {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hf : ∀ σ, |F σ| ≤ 4) :
    |avg d l β F - recon β F| ≤ 12 / Real.sqrt (k_param d l:ℝ) := by
  have ht : |recon β (fun σ => 4⁻¹ * F σ) - avg d l β (fun σ => 4⁻¹ * F σ)| ≤
      3 / Real.sqrt (k_param d l:ℝ) := by
    rw [recon_eq]
    exact sp.hQ25 (fun σ => 4⁻¹ * F σ) fun σ => by
      rw [abs_mul, abs_of_pos (by norm_num : 0 < (4:ℝ)⁻¹)]; linarith [hf σ]
  have he : recon β (fun σ => 4⁻¹ * F σ) = 4⁻¹ * recon β F := by
    unfold recon
    simp only [unifK_smul,avg_mul_const,boxCutAvg_smul]
  rw [he,avg_mul_const,← mul_sub,abs_mul,abs_of_pos (by norm_num : 0 < (4:ℝ)⁻¹),
    div_eq_mul_inv] at ht
  rw [abs_sub_comm,div_eq_mul_inv]
  linarith only [ht]

lemma rseq {G Z : Perm (X d l) → ℝ} (hβ : 0 ≤ β) (e : Fin h → E d l)
    (hf : ∀ σ, |F σ| ≤ 4) (hg : ∀ σ, |G σ| ≤ 4) (hz : ∀ σ, 0 ≤ Z σ)
    (hp : ∀ n w, HopClear R K e n w → |F (net d l n w)-G (net d l n w)| ≤ Z (net d l n w)) :
    |avg d l β F - avg d l β G| ≤ 8 * ((h:ℝ) * hopLoss d R K β) + avg d l β Z := by
  have hq := sep_seq (R:=R) (K:=K) hβ e (fun σ => 4⁻¹ * F σ)
    (fun n w => 4⁻¹ * G (net d l n w)) (fun σ => 4⁻¹ * Z σ)
    (fun σ => by rw [abs_mul,abs_of_pos (by norm_num : 0 < (4:ℝ)⁻¹)]; linarith [hf σ])
    (fun n w => by rw [abs_mul,abs_of_pos (by norm_num : 0 < (4:ℝ)⁻¹)]; linarith [hg (net d l n w)])
    (fun σ => mul_nonneg (by norm_num) (hz σ))
    (fun n w hc => by
      rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : 0 < (4:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hp n w hc) (by norm_num))
  rw [← avg_eq_seqAvg d l β (fun σ => 4⁻¹ * G σ),avg_mul_const,avg_mul_const,avg_mul_const,
      ← mul_sub,abs_mul,abs_of_pos (by norm_num : 0 < (4:ℝ)⁻¹)] at hq
  linarith only [hq]

end
end Mask847
