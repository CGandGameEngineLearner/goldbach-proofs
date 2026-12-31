import Mathlib
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistFixedPair
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistCutMoment
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistBase

/-
Adapted from WindowCouplingQ31.lean by overmanou, Goldbach Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d7fe2572877fd86179f6aa395225273a0256fbf7/lean/Conjectures/EdgePublic/TothEarlyWindowSharpCovariance
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Changes: Use disjoint proposal words for the two products in the conditional
second moment. Combining their lengths gives Poisson parameter 2u.
-/
namespace History726

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SegmentSwapRanks
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
noncomputable section

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance

lemma double_moment {d l : ℕ} (hd : 3 ≤ d) {a t M C_p c_lam_lo : ℝ}
    (ha0 : 0 ≤ a) (hat : a ≤ t) (spec : WindowParamsSpec d l hd a M C_p c_lam_lo)
    (hCp : 0 ≤ C_p) (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let k := k_param d l
    let lam := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
    let η := eta_L d l a
    let u := (d : ℝ) * (V d l : ℝ) * (t - a)
    let F_K := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
    |moment d l a t g -
     unifK k (fun π => F_K π * P_t k (lam * (u+u)) F_K π)| ≤
      (24 * C_p + 27) * (1 + u) / Real.sqrt (k : ℝ) := by
  intro k lam η u F_K
  set r := r_param d l
  have hd1 : 1 ≤ d := by omega
  have hk1 : 1 ≤ k := by have := spec.hk_ge16; omega
  have hV_pos : 0 < V d l := V_pos d l
  have hta : 0 ≤ t - a := by linarith
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
  let F_real (σ : Equiv.Perm (X d l)) : ℝ :=
    (avg d l (t - a) (fun ρ => g (ranks d l (ρ * σ)))) ^ 2
  have hF_bd : ∀ σ, |F_real σ| ≤ 1 := fun σ => by
    dsimp only [F_real]; rw [sq, abs_mul]
    have h2 : |avg d l (t - a) (fun ρ => g (ranks d l (ρ * σ)))| ≤ 1 :=
      (avg_abs_le d l hta _).trans
        ((avg_mono d l (t - a) hta _ (fun _ => 1) fun _ => hg.1 _).trans_eq (avg_const d l (t - a) 1))
    calc |avg d l (t - a) _| * |avg d l (t - a) _| ≤ 1 * 1 := mul_le_mul h2 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hq25 := spec.hQ25 F_real hF_bd
  let A_2 (i j : ℕ) : ℝ :=
    boxCutAvg d l r k (fun z t_c => edgeAvg d l (i+j) (fun e => avg d l a (fun σ =>
      unifK k (fun τ =>
        g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l i (e ∘ Fin.castAdd j))) *
        g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l j (e ∘ Fin.natAdd i)))))))
  let Φ_K (m : ℕ) : ℝ := unifK k (fun π => F_K π * ((K_op k)^[m] F_K π))
  let B_2 (h : ℕ) : ℝ := ∑ m ∈ Finset.range (h + 1),
    (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ_K m
  have hA2_bd : ∀ i j, |A_2 i j| ≤ 1 := fun i j => by
    dsimp only [A_2]
    refine (boxCutAvg_abs_le _).trans ((boxCutAvg_mono fun z t_c => ?_).trans_eq (boxCutAvg_const spec.hr_le spec.hkr 1))
    refine edgeAvg_le_of_bound hd1 fun e => ?_
    refine (avg_abs_le d l ha0 _).trans ((avg_mono d l a ha0 _ (fun _ => 1) fun σ => ?_).trans_eq (avg_const d l a 1))
    refine (abs_unifK_le _).trans ((unifK_mono fun τ => ?_).trans_eq (unifK_const k 1))
    rw [abs_mul]
    exact (mul_le_mul (hg.1 _) (hg.1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hΦ_bd : ∀ m, |Φ_K m| ≤ 1 := fun m => by
    dsimp only [Φ_K]
    refine (abs_unifK_le _).trans ((unifK_mono fun π => ?_).trans_eq (unifK_const k 1))
    rw [abs_mul]
    exact (mul_le_mul (hg.1 _) (K_op_iter_abs_le k F_K zero_le_one (fun τ => hg.1 _) m π)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hB2_bd : ∀ h, |B_2 h| ≤ 1 := fun h => by
    dsimp only [B_2]
    have hlam0 : 0 ≤ lam := (lambda_ball_bounds hd1 (R_ball_param l) (a_loc l) ha0).1
    have hlam1 : 0 ≤ 1 - lam := by linarith [spec.hlam_hi]
    calc |∑ m ∈ Finset.range (h + 1), _|
        ≤ ∑ m ∈ Finset.range (h + 1), |(Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * Φ_K m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (h + 1), (Nat.choose h m : ℝ) * lam ^ m * (1 - lam) ^ (h - m) * 1 := by
          apply Finset.sum_le_sum; intro m _
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hΦ_bd m) (by positivity)
      _ = (lam + (1 - lam)) ^ h := by
          simp_rw [mul_one]; rw [add_pow]; apply Finset.sum_congr rfl; intro m _; ring
      _ = 1 := by simp
  have hEbox_eq := cut_moment (l := l) (r := r) (k := k) hd1 ha0 hat g hg
  -- Express `E_K_2` as the Poisson(`u+u`) series of `B_2 h` via `poisson_binom_thinning`:
  have hEK_eq : unifK k (fun π => F_K π * P_t k (lam * (u+u)) F_K π) =
      Real.exp (-(u+u)) * ∑' h : ℕ, ((u+u) ^ h / (h.factorial : ℝ)) * B_2 h := by
    have hlam0 : 0 ≤ lam := (lambda_ball_bounds hd1 (R_ball_param l) (a_loc l) ha0).1
    rw [poisson_binom_thinning (add_nonneg hu0 hu0) hlam0 spec.hlam_hi zero_le_one Φ_K hΦ_bd]
    unfold unifK P_t
    have hsum_π : ∀ π : Equiv.Perm (Fin k),
        Summable (fun m : ℕ => F_K π * (((lam * (u+u)) ^ m / (m.factorial : ℝ)) * ((K_op k)^[m] F_K π))) := fun π =>
      (P_t_summable k (lam * (u+u)) F_K π).mul_left (F_K π)
    have hpull : ∀ π : Equiv.Perm (Fin k),
        F_K π * (Real.exp (-(lam * (u+u))) * ∑' m : ℕ, ((lam * (u+u)) ^ m / (m.factorial : ℝ)) * ((K_op k)^[m] F_K π)) =
        Real.exp (-(lam * (u+u))) * ∑' m : ℕ, F_K π * (((lam * (u+u)) ^ m / (m.factorial : ℝ)) * ((K_op k)^[m] F_K π)) := fun π => by
      rw [← mul_assoc, mul_comm (F_K π) (Real.exp (-(lam * (u+u)))), mul_assoc, ← tsum_mul_left]
    simp_rw [hpull]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (k.factorial : ℝ)) (Real.exp (-(lam * (u+u)))), mul_assoc]
    congr 1
    rw [← Summable.tsum_finsetSum (fun π _ => hsum_π π), ← tsum_mul_left]
    apply tsum_congr; intro m
    dsimp only [Φ_K]; unfold unifK
    have hre : ∀ π : Equiv.Perm (Fin k),
        F_K π * (((lam * (u+u)) ^ m / (m.factorial : ℝ)) * ((K_op k)^[m] F_K π)) =
        ((lam * (u+u)) ^ m / (m.factorial : ℝ)) * (F_K π * ((K_op k)^[m] F_K π)) := fun _ => by ring
    simp_rw [hre, ← Finset.mul_sum]; ring

  let A := (12 * C_p + 12) / Real.sqrt (k : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hpair (i j : ℕ) : |A_2 i j - B_2 (i+j)| ≤ A * (1 + ((i+j : ℕ) : ℝ)) := by
    dsimp only [A]
    rw [div_mul_eq_mul_div]
    by_cases hh : ((i+j : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) / 4
    · exact fixed_pair (show i+j=i+j from rfl) hd ha0 spec hh g hg
    · refine (abs_sub _ _).trans ((add_le_add (hA2_bd i j) (hB2_bd _)).trans ?_)
      apply (le_div_iff₀ hsqrtk_pos).2
      nlinarith [Nat.cast_nonneg (α := ℝ) (i+j)]
  have hseries := pair_poisson u hu0 A_2 B_2 A hA hA2_bd hB2_bd hpair
  have hseriesEq : (∑' n : ℕ, po (u+u) n * B_2 n) =
      Real.exp (-(u+u)) * ∑' h : ℕ, ((u+u) ^ h / (h.factorial : ℝ)) * B_2 h := by
    rw [← tsum_mul_left]
    exact tsum_congr fun _ => mul_assoc _ _ _
  rw [hseriesEq, ← hEK_eq] at hseries
  rw [hEbox_eq] at hq25
  have h0 : |(∑' i : ℕ, po u i * ∑' j : ℕ, po u j * A_2 i j) - moment d l a t g| ≤
      3 / Real.sqrt (k : ℝ) := hq25
  rw [abs_sub_comm] at h0
  refine (abs_sub_le _ _ _).trans ((add_le_add h0 hseries).trans ?_)
  unfold A
  rw [div_mul_eq_mul_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hsqrtk_pos.le
  nlinarith

end
end History726
