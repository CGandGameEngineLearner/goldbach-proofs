import Conjectures.EdgePublic.TothConditionalHistoryPath.Reconnection
import Conjectures.EdgePublic.TothConditionalHistoryPath.Rates
import Conjectures.EdgePublic.TothConditionalHistoryPath.RawPath
import Conjectures.EdgePublic.TothConditionalHistoryPath.KBound
import Conjectures.EdgePublic.TothConditionalHistoryPath.InitialRank
import Conjectures.EdgePublic.TothConditionalHistoryPath.Poisson

namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section

def ActualRate : Prop := ∀ {d l : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hCp : 0 < C_p) (hc : 0 < c_lam_lo)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F)
    (n : ℕ) (hn : (n : ℝ) ≤ Real.sqrt (k_param d l : ℝ) / 8),
    let r := r_param d l
    let k := k_param d l
    let u := eta_L d l a
    let q := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
    boxCutAvg d l r k (fun z t => avg d l a (fun σ => unifK k (fun τ =>
      (actual d l F n (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ) -
        finitePath k u q F n (segPerm σ (shiftedCut t z) (shiftedCut_injective t z) * τ)) ^ 2))) ≤
      (200 * C_p + 200) * (1 + (n:ℝ)) / Real.sqrt (k : ℝ)

def KernelRate : Prop := ∀ {k : ℕ} (hk : 16 ≤ k)
    (η lam u q : ℝ) (hη : 1/8 ≤ η) (hη' : η ≤ 1)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1) (hu : 1/4 ≤ u) (hu' : u ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F)
    (n : ℕ) (hn : (n : ℝ) ≤ Real.sqrt (k : ℝ) / 8)
    (x : ℕ → ℝ) (hx : RefreshPath.State x) (π : Equiv.Perm (Fin k)),
    |ideal η lam F n x - finitePath k u q F n π| ≤
      200 * (1 + (n:ℝ)) *
        (distK k u x π + |η - u| + |lam - q| + 1 / Real.sqrt (k : ℝ))

def InitialRate : Prop := ∀ {d l : ℕ} (hd : 3 ≤ d) {a M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hCp : 0 < C_p),
    let r := r_param d l
    let k := k_param d l
    let u := eta_L d l a
    boxCutAvg d l r k (fun z t => avg d l a (fun σ => unifK k (fun τ =>
      distK k u (ranks d l (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) τ))
        (segPerm σ (shiftedCut t z) (shiftedCut_injective t z) * τ)))) ≤
      (20 * C_p + 20) / Real.sqrt (k : ℝ)


def diff (d l : ℕ) (η lam : ℝ) (F : List (ℕ → ℝ) → ℝ) (n : ℕ)
    (σ : Equiv.Perm (X d l)) := actual d l F n σ - ideal η lam F n (ranks d l σ)

lemma diff_bound {d l : ℕ} (hd : 3 ≤ d) {η lam : ℝ} (he : 0 ≤ η) (he' : η ≤ 1)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1) {F : List (ℕ → ℝ) → ℝ} (hf : observable F)
    (n : ℕ) (σ : Equiv.Perm (X d l)) : |diff d l η lam F n σ| ≤ 2 := by
  unfold diff
  exact (abs_sub _ _).trans ((add_le_add (actual_bound hd F hf n σ)
    (ideal_bound η lam he he' hl hl' F hf n _ (rank_state σ))).trans (by norm_num))

set_option maxHeartbeats 1400000 in
lemma compare_step (hA : ActualRate) (hB : KernelRate) (hI : InitialRate)
    {d l : ℕ} (hd : 3 ≤ d) {a M P c B : ℝ} (ha : 0 ≤ a)
    (sp : WindowParamsSpec d l hd a M P c) (hP : 0 < P) (hc : 0 < c) (hBP : 0 < B)
    {η lam : ℝ} (he : 0 ≤ η) (he' : η ≤ 1) (hl : 0 ≤ lam) (hl' : lam ≤ 1)
    {F : List (ℕ → ℝ) → ℝ} (hf : observable F) (n : ℕ)
    (hb : |η-eta_L d l a| + |lam-lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a| ≤
      B * Z_fn (V d l : ℝ) ^ (-chi_exp d))
    (h4 : avg d l a (fun σ => (diff d l η lam F n σ)^2) ≤ 4) :
    avg d l a (fun σ => (diff d l η lam F n σ)^2) ≤
      pathCost P B * Z_fn (V d l : ℝ) ^ (-chi_exp d) * (1 + (n:ℝ)) := by
  let k := k_param d l
  let u := eta_L d l a
  let q := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
  have hk : 16 ≤ k := sp.hk_ge16
  have hq : 0 ≤ q := hc.le.trans sp.hlam_lo
  have hq' : q ≤ 1 := sp.hlam_hi
  have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine rate_bound hs hP hBP (Real.rpow_pos_of_pos (Z_fn_pos (Nat.cast_nonneg _)) _)
    (Nat.cast_nonneg _) sp.heta_lo sp.hinv_sqrt_k hb h4 ?_
  intro hη hn
  refine reconnectLoss sp ha (actual d l F n)
    (fun σ => ideal η lam F n (ranks d l σ)) (finitePath k u q F n)
    (fun σ τ => distK k u (ranks d l σ) τ)
    (actual_bound hd F hf n)
    (fun σ => ideal_bound η lam he he' hl hl' F hf n _ (rank_state σ))
    (finite_bound (by omega : 1 ≤ k) u q hq hq' F hf n) (by positivity)
    ?_ (hA hd ha sp hP hc F hf n hn) (hI hd ha sp hP)
  intro σ τ
  have H := hB hk η lam u q hη he' hl hl' sp.heta_lo sp.heta_hi hq hq' F hf n hn
    _ (rank_state σ) τ
  simpa only [add_assoc] using H

lemma scaled_path (hA : ActualRate) (hB : KernelRate) (hI : InitialRate) {d l : ℕ}
    (hd : 3 ≤ d) {a M P c B C : ℝ} (ha : 0 ≤ a)
    (hP : 0 < P) (hc : 0 < c) (hBP : 0 < B)
    {η lam : ℝ} (he : 0 ≤ η) (he' : η ≤ 1) (hl : 0 ≤ lam) (hl' : lam ≤ 1)
    {F : List (ℕ → ℝ) → ℝ} (hf : observable F) {T : ℝ} (hT : 0 ≤ T)
    (hC : pathCost P B ≤ C)
    (hsmall : 4 ≤ C * Z_fn (V d l : ℝ) ^ (-chi_exp d) ∨
     WindowParamsSpec d l hd a M P c ∧
      |η-eta_L d l a| + |lam-lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a| ≤
        B * Z_fn (V d l : ℝ) ^ (-chi_exp d)) :
    avg d l a (fun σ =>
      (Real.exp (-T) * ∑' n : ℕ, T^n / (n.factorial:ℝ) * diff d l η lam F n σ)^2)
      ≤ C * (1+T) * Z_fn (V d l : ℝ) ^ (-chi_exp d) := by
  have hpos := Real.rpow_pos_of_pos (Z_fn_pos (Nat.cast_nonneg (α := ℝ) (V d l))) (-chi_exp d)
  have hD := diff_bound (l := l) hd he he' hl hl' hf
  rw [mul_right_comm C]
  refine poisson_path ha hT _ hD _ ?_
  intro n
  have h4 : avg d l a (fun σ => diff d l η lam F n σ ^ 2) ≤ 4 := by
    apply avg_le_const _ _ _ _ ha
    intro σ
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hD n σ) 2).trans (by norm_num)
  rcases hsmall with s | ⟨sp,hb⟩
  · apply h4.trans
    exact s.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 4).trans s)
      (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  exact (compare_step hA hB hI hd ha sp hP hc hBP he he' hl hl' hf n hb h4).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hpos.le) (by positivity))

end
end Path765
