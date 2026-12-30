import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseCapacity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAvg
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceQ5
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyFejer
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGeom
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancySource

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyDirichlet

open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseCapacity
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceQ5
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyFejer
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGeom
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancySource

/-!
# Section 15.8 Part C1: Untruncated Quiet-Slice Dirichlet Energy, Coarse-Box Riesz Sum, and Moments

Pure Mathlib (finite sums only):
1. Weighted Cauchy-Schwarz, subadditivity of `sqrt`, Bernoulli inequality.
2. Affine rescaling of `physTrajBwd` into `PhysTrajBwd.sum_quietSlices_holeDirichlet_le`,
   `abs_resolvent_v_le`, and `dirichlet_avg_le_Q21`.
3. Coarse-box Riesz summation `sum_riesz_coarseBox_le`, `triple_moment_bound`,
   `exitBlock_mem_coarseBox`, and `card_exitBlock_fiber_le`.
-/

section ElementaryInequalities

lemma weighted_cs_le {ι : Type*} (s : Finset ι) {w a b : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, w i * a i * b i ≤
      Real.sqrt (∑ i ∈ s, w i * (a i) ^ 2) * Real.sqrt (∑ i ∈ s, w i * (b i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * a i) (fun i => Real.sqrt (w i) * b i)
  have hL : ∑ i ∈ s, (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i) = ∑ i ∈ s, w i * a i * b i := by
    apply Finset.sum_congr rfl; intro i hi
    calc (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * a i * b i := by ring
      _ = w i * a i * b i := by rw [Real.mul_self_sqrt (hw i hi)]
  have hR1 : ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * (a i) ^ 2 := by
    apply Finset.sum_congr rfl; intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hR2 : ∑ i ∈ s, (Real.sqrt (w i) * b i) ^ 2 = ∑ i ∈ s, w i * (b i) ^ 2 := by
    apply Finset.sum_congr rfl; intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hL, hR1, hR2] at hcs
  have hsum_nn : 0 ≤ ∑ i ∈ s, w i * a i * b i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hw i hi) (ha i hi)) (hb i hi)
  have hA_nn : 0 ≤ ∑ i ∈ s, w i * (a i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_mul hA_nn]
  exact Real.sqrt_le_sqrt hcs

lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hnn : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  exact Real.sqrt_le_sqrt hsq

private lemma bernoulli_sub_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1mx : 0 ≤ 1 - x := by linarith
    have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    calc 1 - ((k : ℝ) + 1) * x
        ≤ (1 - (k : ℝ) * x) * (1 - x) := by nlinarith
      _ ≤ (1 - x) ^ k * (1 - x) := mul_le_mul_of_nonneg_right ih h1mx
      _ = (1 - x) ^ (k + 1) := by rw [pow_succ]

lemma momentConst_nonneg_of_pos {C c γ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hγ : 0 < γ) (j : ℕ) :
    0 ≤ momentConst C c γ j :=
  momentConst_nonneg hC c γ j

end ElementaryInequalities

section UntruncatedDirichlet

private lemma swapStepOp_affine {α : Type*} [DecidableEq α] (u v : α) (δ c1 c2 : ℝ)
    (Y : α → ℝ) (x : α) :
    swapStepOp u v δ (fun z => c1 * Y z + c2) x = c1 * swapStepOp u v δ Y x + c2 := by
  unfold swapStepOp
  by_cases h1 : x = u
  · rw [if_pos h1, if_pos h1]; ring
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : x = v
    · rw [if_pos h2, if_pos h2]; ring
    · rw [if_neg h2, if_neg h2]

private lemma trajStep_affine {α : Type*} [DecidableEq α] {K : ℕ}
    (edges : Fin K → α × α) (δ : Fin K → ℝ) (R : Fin K → Equiv.Perm α)
    (c1 c2 : ℝ) (Y₀ : α → ℝ) (k : ℕ) (hk : k ≤ K) (x : α) :
    trajStep edges δ R (fun z => c1 * Y₀ z + c2) k hk x =
      c1 * trajStep edges δ R Y₀ k hk x + c2 := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih =>
    dsimp only [trajStep]
    have hfun : trajStep edges δ R (fun z => c1 * Y₀ z + c2) m (Nat.le_of_succ_le hk) =
        fun z => c1 * trajStep edges δ R Y₀ m (Nat.le_of_succ_le hk) z + c2 :=
      funext fun z => ih (Nat.le_of_succ_le hk) z
    rw [hfun, swapStepOp_affine]

private lemma physTrajBwd_affine {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p c1 c2 : ℝ) (v : H0 ex → ℝ)
    (m : ℕ) {y : X d l} (hy : y ∈ expHoles ex m) :
    physTrajBwd ex hval p (fun z => c1 * v z + c2) m y =
      c1 * physTrajBwd ex hval p v m y + c2 := by
  rw [physTrajBwd_eq_trajStep ex hval p _ m y hy,
      physTrajBwd_eq_trajStep ex hval p v m y hy]
  exact trajStep_affine (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) c1 c2
    (fun z => v (gFinal ex hval z)) (kAfter ex m) (kAfter_le ex m) _

private lemma swapStepOp_range {α : Type*} [DecidableEq α] (u v : α) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {Y : α → ℝ} (hY : ∀ z, 0 ≤ Y z ∧ Y z ≤ 1) (x : α) :
    0 ≤ swapStepOp u v δ Y x ∧ swapStepOp u v δ Y x ≤ 1 := by
  unfold swapStepOp
  by_cases h1 : x = u
  · rw [if_pos h1]
    have hu := hY u; have hv := hY v
    constructor <;> nlinarith
  · rw [if_neg h1]
    by_cases h2 : x = v
    · rw [if_pos h2]
      have hu := hY u; have hv := hY v
      constructor <;> nlinarith
    · rw [if_neg h2]; exact hY x

private lemma trajStep_range {α : Type*} [DecidableEq α] {K : ℕ}
    (edges : Fin K → α × α) (δ : Fin K → ℝ) (hδ : ∀ s, 0 ≤ δ s ∧ δ s ≤ 1)
    (R : Fin K → Equiv.Perm α) {Y₀ : α → ℝ} (hY : ∀ z, 0 ≤ Y₀ z ∧ Y₀ z ≤ 1)
    (k : ℕ) (hk : k ≤ K) (x : α) :
    0 ≤ trajStep edges δ R Y₀ k hk x ∧ trajStep edges δ R Y₀ k hk x ≤ 1 := by
  induction k generalizing x with
  | zero => exact hY x
  | succ m ih =>
    dsimp only [trajStep]
    exact swapStepOp_range _ _ (hδ ⟨m, hk⟩).1 (hδ ⟨m, hk⟩).2
      (fun z => ih (Nat.le_of_succ_le hk) z) (R ⟨m, hk⟩ x)

/-- Untruncated quiet-slice static Dirichlet energy bound for any bounded `v` (`|v z| ≤ M`). -/
theorem sum_quietSlices_holeDirichlet_untrunc_le {d l N : ℕ} {T : Finset (X d l)}
    (ex : Exposure d l N) (hval : isValidExposure d l N T ex) {p M : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 < M)
    (v : H0 ex → ℝ) (hv : ∀ z : H0 ex, |v z| ≤ M) :
    ∑ u ∈ quietSlices ex,
      p * holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p v (u.val * K_edge d l)) ≤
    2 * (∑ r : Fin (K_hh ex), p *
      (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).1 -
       trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2) +
    128 * M ^ 2 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by
  let c1 : ℝ := 1 / (2 * M)
  let c2 : ℝ := 1 / 2
  let v' : H0 ex → ℝ := fun z => c1 * v z + c2
  have hv' : ∀ z : H0 ex, 0 ≤ v' z ∧ v' z ≤ 1 := by
    intro z
    have hzb := abs_le.mp (hv z)
    dsimp only [v', c1, c2]
    have h1 : -1 / 2 ≤ 1 / (2 * M) * v z := by
      have hdiv := div_le_div_of_nonneg_right hzb.1 (show (0 : ℝ) ≤ 2 * M by linarith)
      have heq : -M / (2 * M) = -1 / 2 := by field_simp [hM.ne']
      rw [heq] at hdiv; rw [one_div_mul_eq_div]; exact hdiv
    have h2 : 1 / (2 * M) * v z ≤ 1 / 2 := by
      have hdiv := div_le_div_of_nonneg_right hzb.2 (show (0 : ℝ) ≤ 2 * M by linarith)
      have heq : M / (2 * M) = 1 / 2 := by field_simp [hM.ne']
      rw [heq] at hdiv; rw [one_div_mul_eq_div]; exact hdiv
    constructor <;> linarith
  have hq := PhysTrajBwd.sum_quietSlices_holeDirichlet_le ex hval hp0 hp1 v' hv' (h := 1)
  have htr_le1 : ∀ (k : ℕ) (hk : k ≤ K_hh ex) (x : H0 ex),
      trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v' (gFinal ex hval z)) k hk x ≤ 1 :=
    fun k hk x => (trajStep_range _ _ (fun _ => ⟨hp0, hp1⟩) _ (fun z => hv' (gFinal ex hval z)) k hk x).2
  have hL_rew : (∑ u ∈ quietSlices ex,
        p * holeDirichlet ex (u.val * K_edge d l)
          (fun y => min (physTrajBwd ex hval p v' (u.val * K_edge d l) y) 1)) =
      c1 ^ 2 * ∑ u ∈ quietSlices ex,
        p * holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p v (u.val * K_edge d l)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    have hhd : holeDirichlet ex (u.val * K_edge d l)
          (fun y => min (physTrajBwd ex hval p v' (u.val * K_edge d l) y) 1) =
        c1 ^ 2 * holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p v (u.val * K_edge d l)) := by
      unfold holeDirichlet; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _
      by_cases he : (edgePair d l e).1 ∈ expHoles ex (u.val * K_edge d l) ∧
          (edgePair d l e).2 ∈ expHoles ex (u.val * K_edge d l)
      · rw [if_pos he, if_pos he]; dsimp only
        have hm1 : min (physTrajBwd ex hval p v' (u.val * K_edge d l) (edgePair d l e).1) 1 =
            physTrajBwd ex hval p v' (u.val * K_edge d l) (edgePair d l e).1 := by
          apply min_eq_left; rw [physTrajBwd_eq_trajStep ex hval p v' _ _ he.1]; exact htr_le1 _ _ _
        have hm2 : min (physTrajBwd ex hval p v' (u.val * K_edge d l) (edgePair d l e).2) 1 =
            physTrajBwd ex hval p v' (u.val * K_edge d l) (edgePair d l e).2 := by
          apply min_eq_left; rw [physTrajBwd_eq_trajStep ex hval p v' _ _ he.2]; exact htr_le1 _ _ _
        rw [hm1, hm2, physTrajBwd_affine ex hval p c1 c2 v _ he.1,
            physTrajBwd_affine ex hval p c1 c2 v _ he.2]
        ring
      · rw [if_neg he, if_neg he, mul_zero]
    rw [hhd]; ring
  have hR_rew : (∑ r : Fin (K_hh ex), p *
        (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v' (gFinal ex hval z))
            r.val r.isLt.le (hhEdgeRev ex hval r).1) 1 -
         min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v' (gFinal ex hval z))
            r.val r.isLt.le (hhEdgeRev ex hval r).2) 1) ^ 2) =
      c1 ^ 2 * ∑ r : Fin (K_hh ex), p *
        (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
            r.val r.isLt.le (hhEdgeRev ex hval r).1 -
         trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun z => v (gFinal ex hval z))
            r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [min_eq_left (htr_le1 r.val r.isLt.le _), min_eq_left (htr_le1 r.val r.isLt.le _)]
    have h1 := trajStep_affine (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) c1 c2
      (fun z => v (gFinal ex hval z)) r.val r.isLt.le (hhEdgeRev ex hval r).1
    have h2 := trajStep_affine (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) c1 c2
      (fun z => v (gFinal ex hval z)) r.val r.isLt.le (hhEdgeRev ex hval r).2
    change p * (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
        (fun z => c1 * v (gFinal ex hval z) + c2) r.val r.isLt.le (hhEdgeRev ex hval r).1 -
      trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
        (fun z => c1 * v (gFinal ex hval z) + c2) r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 = _
    rw [h1, h2]; ring
  rw [hL_rew, hR_rew] at hq
  have hmul := mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 4 * M ^ 2 by positivity)
  have hcancel : (4 * M ^ 2) * c1 ^ 2 = 1 := by dsimp only [c1]; field_simp [hM.ne']; ring
  calc ∑ u ∈ quietSlices ex,
        p * holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p v (u.val * K_edge d l))
      = (4 * M ^ 2) * (c1 ^ 2 * ∑ u ∈ quietSlices ex,
          p * holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p v (u.val * K_edge d l))) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (4 * M ^ 2) * (2 * (c1 ^ 2 * ∑ r : Fin (K_hh ex), p * _) +
          32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3) := hmul
    _ = 2 * ((4 * M ^ 2 * c1 ^ 2) * ∑ r : Fin (K_hh ex), p * _) +
          128 * M ^ 2 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 := by ring
    _ = _ := by rw [hcancel, one_mul]

open Classical in
lemma abs_F_src_le {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N)
    {β θ : ℝ} (hθ : 1 / 2 ≤ θ) (hr1 : 1 ≤ r) (hr_hi : r ≤ l + 3)
    (z : X d l) (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) :
    |F_src b r hN β θ z u cfg i| ≤ 4 / (r : ℝ) ^ d := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hrd_le_V : (r : ℝ) ^ d ≤ (V d l : ℝ) := by unfold V; exact_mod_cast Nat.pow_le_pow_left hr_hi d
  unfold F_src; dsimp only
  by_cases hok : normOk b r hN β θ z u cfg
  · rw [if_pos hok]
    have hB_card : ((box d l z r).card : ℝ) = (r : ℝ) ^ d := by rw [card_box d l z r hr_hi, Nat.cast_pow]
    have hJB_ge : (r : ℝ) ^ d / 4 ≤ ((qualSet b r hN β u cfg ∩ box d l z r).card : ℝ) := by
      have h1 := hok.2.1; rw [hB_card, le_div_iff₀ (pow_pos hr_pos d)] at h1; nlinarith [pow_pos hr_pos d]
    have hJ_ge : (r : ℝ) ^ d / 4 ≤ ((qualSet b r hN β u cfg).card : ℝ) := by
      have h1 := hok.2.2; rw [le_div_iff₀ hV_pos] at h1; nlinarith [pow_pos hr_pos d]
    have ha_nn : 0 ≤ if i ∈ qualSet b r hN β u cfg ∩ box d l z r then 1 / ((qualSet b r hN β u cfg ∩ box d l z r).card : ℝ) else 0 := by
      split_ifs <;> positivity
    have hb_nn : 0 ≤ if i ∈ qualSet b r hN β u cfg then 1 / ((qualSet b r hN β u cfg).card : ℝ) else 0 := by
      split_ifs <;> positivity
    have ha_le : (if i ∈ qualSet b r hN β u cfg ∩ box d l z r then 1 / ((qualSet b r hN β u cfg ∩ box d l z r).card : ℝ) else 0) ≤ 4 / (r : ℝ) ^ d := by
      split_ifs
      · rw [div_le_div_iff₀ (by linarith [pow_pos hr_pos d]) (pow_pos hr_pos d)]; linarith
      · positivity
    have hb_le : (if i ∈ qualSet b r hN β u cfg then 1 / ((qualSet b r hN β u cfg).card : ℝ) else 0) ≤ 4 / (r : ℝ) ^ d := by
      split_ifs
      · rw [div_le_div_iff₀ (by linarith [pow_pos hr_pos d]) (pow_pos hr_pos d)]; linarith
      · positivity
    rw [abs_le]; constructor <;> linarith
  · rw [if_neg hok, abs_zero]; positivity

open Classical in
lemma abs_f_src_le {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N)
    {β p q θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ : 1 / 2 ≤ θ) (hr1 : 1 ≤ r) (hr_hi : r ≤ l + 3)
    (z : X d l) (ex : Exposure d l N) (i : X d l) :
    |f_src b r hN β p q θ z ex i| ≤ 4 / (r : ℝ) ^ d := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw_nn := jointWeight_nonneg d l N hp0 hp1 hq0 hq1
  unfold f_src
  by_cases h0 : expProb d l N p q ∅ ex = 0
  · rw [if_pos h0, abs_zero]; positivity
  · rw [if_neg h0]
    have hep_pos : 0 < expProb d l N p q ∅ ex :=
      lt_of_le_of_ne (Finset.sum_nonneg fun cfg _ => by split_ifs; exact hw_nn cfg; exact le_rfl) (Ne.symm h0)
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hep_pos)]
    have hsum_le : |∑ cfg : SwitchCfg d l N × SoftCfg d l,
          if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
            jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, F_src b r hN β θ z u cfg i)
          else 0| ≤ expProb d l N p q ∅ ex * (4 / (r : ℝ) ^ d) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      unfold expProb; rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro cfg _
      by_cases hcfg : extractExposure d l N ∅ cfg.1 cfg.2 = ex
      · rw [if_pos hcfg, if_pos hcfg, abs_mul, abs_of_nonneg (hw_nn cfg)]
        apply mul_le_mul_of_nonneg_left _ (hw_nn cfg)
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
        have havg : |∑ u : Fin N, F_src b r hN β θ z u cfg i| ≤ (N : ℝ) * (4 / (r : ℝ) ^ d) := by
          calc |∑ u : Fin N, F_src b r hN β θ z u cfg i|
              ≤ ∑ u : Fin N, |F_src b r hN β θ z u cfg i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u : Fin N, (4 / (r : ℝ) ^ d) := Finset.sum_le_sum fun u _ =>
                abs_F_src_le b r hN hθ hr1 hr_hi z u cfg i
            _ = (N : ℝ) * (4 / (r : ℝ) ^ d) := by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (1 / (N : ℝ)) * |∑ u : Fin N, F_src b r hN β θ z u cfg i|
            ≤ (1 / (N : ℝ)) * ((N : ℝ) * (4 / (r : ℝ) ^ d)) := mul_le_mul_of_nonneg_left havg (by positivity)
          _ = 4 / (r : ℝ) ^ d := by field_simp [hNpos.ne']
      · rw [if_neg hcfg, if_neg hcfg, abs_zero, zero_mul]
    calc (1 / expProb d l N p q ∅ ex) * |∑ cfg : SwitchCfg d l N × SoftCfg d l, _|
        ≤ (1 / expProb d l N p q ∅ ex) * (expProb d l N p q ∅ ex * (4 / (r : ℝ) ^ d)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4 / (r : ℝ) ^ d := by field_simp [hep_pos.ne']

/-- Pointwise `L∞` bound on the resolvent solution `v = (1 - (1 - q) P₀)⁻¹ f` from `discrete_Q19`. -/
lemma abs_resolvent_v_le {d l N : ℕ} (ex : Exposure d l N)
    (hval : isValidExposure d l N ∅ ex) {p q B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hB : 0 ≤ B)
    (f : H0 ex → ℝ) (hf : ∀ x : H0 ex, |f x| ≤ B) :
    let v : H0 ex → ℝ := (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ f
    0 ≤ dotProduct f v ∧
    ∀ x : H0 ex, |v x| ≤ Real.sqrt (V d l : ℝ) * B / q := by
  intro v
  have hq19 := discrete_Q19 ex hval hp0 hp1 hq0 hq1 f
  dsimp only at hq19
  have hnn2 : 0 ≤ ((1 - q) / 2) * ∑ x : H0 ex, (v x - (expKernel ex hval p *ᵥ v) x) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnn3 : 0 ≤ (1 - q) * ∑ r : Fin (K_hh ex), p * (1 - p) *
      (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
          r.val r.isLt.le (hhEdgeRev ex hval r).1 -
       trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
          r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _))
  have hq_l2 : q * ∑ x : H0 ex, (v x) ^ 2 ≤ dotProduct f v := by linarith
  have hdot_nn : 0 ≤ dotProduct f v :=
    le_trans (mul_nonneg hq0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hq_l2
  have hf_l2 : ∑ x : H0 ex, (f x) ^ 2 ≤ (V d l : ℝ) * B ^ 2 := by
    calc ∑ x : H0 ex, (f x) ^ 2
        ≤ ∑ _x : H0 ex, B ^ 2 := Finset.sum_le_sum fun x _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
      _ = ((Fintype.card (H0 ex) : ℕ) : ℝ) * B ^ 2 := by rw [Finset.sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (V d l : ℝ) * B ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
          have hcard : Fintype.card (H0 ex) ≤ V d l := by
            rw [Fintype.card_coe, ← card_X d l]; exact card_le_univ _
          exact_mod_cast hcard
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (H0 ex)) f v
  have hdot_sq : (dotProduct f v) ^ 2 ≤ ((V d l : ℝ) * B ^ 2) * ∑ x : H0 ex, (v x) ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right hf_l2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hv_l2 : ∑ x : H0 ex, (v x) ^ 2 ≤ (V d l : ℝ) * B ^ 2 / q ^ 2 := by
    by_cases hv0 : ∑ x : H0 ex, (v x) ^ 2 = 0
    · rw [hv0]; positivity
    · have hv_pos : 0 < ∑ x : H0 ex, (v x) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0)
      have hq2 : q ^ 2 * (∑ x : H0 ex, (v x) ^ 2) ^ 2 ≤ ((V d l : ℝ) * B ^ 2) * ∑ x : H0 ex, (v x) ^ 2 := by
        have hsq := pow_le_pow_left₀ (mul_nonneg hq0.le hv_pos.le) hq_l2 2
        rw [mul_pow] at hsq; exact hsq.trans hdot_sq
      have hcancel : q ^ 2 * ∑ x : H0 ex, (v x) ^ 2 ≤ (V d l : ℝ) * B ^ 2 := by
        apply le_of_mul_le_mul_right _ hv_pos
        linarith [show q ^ 2 * (∑ x : H0 ex, (v x) ^ 2) ^ 2 =
          (q ^ 2 * ∑ x : H0 ex, (v x) ^ 2) * ∑ x : H0 ex, (v x) ^ 2 by ring]
      exact (le_div_iff₀' (pow_pos hq0 2)).mpr hcancel
  refine ⟨hdot_nn, fun x => ?_⟩
  have hx_sq : (v x) ^ 2 ≤ (V d l : ℝ) * B ^ 2 / q ^ 2 :=
    (Finset.single_le_sum (f := fun y : H0 ex => (v y) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans hv_l2
  have hrhs_eq : Real.sqrt ((V d l : ℝ) * B ^ 2 / q ^ 2) = Real.sqrt (V d l : ℝ) * B / q := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB, Real.sqrt_sq hq0.le]
  rw [← Real.sqrt_sq_eq_abs, ← hrhs_eq]
  exact Real.sqrt_le_sqrt hx_sq

/-- Minimum slice count `N_Q21 d l β r` covering `N_Q16`, `p ≤ 1/2`, and the `O(1/N^2)`
discretization error in the untruncated quiet-slice Dirichlet bound. -/
noncomputable def N_Q21 (d l : ℕ) (β : ℝ) (r : ℕ) : ℕ :=
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let M_v : ℝ := Real.sqrt (V d l : ℝ) * (4 / (r : ℝ) ^ d) / q
  max (N_Q16 d l β r)
    (max (Nat.ceil (2 * β) + 1)
      (Nat.ceil (Real.sqrt (128 * M_v ^ 2 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 * (r : ℝ) ^ ((d : ℝ) - 2))) + 1))

private lemma per_exposure_dirichlet_le {d l N : ℕ} (ex : Exposure d l N)
    (hval : isValidExposure d l N ∅ ex) {β q M_v : ℝ} (r : ℕ)
    (hN1 : 1 ≤ N) (hβ16 : 16 ≤ β) (h2βN : 2 * β ≤ (N : ℝ))
    (hq0 : 0 < q) (hq12 : q ≤ 1 / 2) (hMv : 0 < M_v) (hr_pos : (0 : ℝ) < (r : ℝ))
    (hNerr : 128 * M_v ^ 2 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 / (N : ℝ) ^ 2 ≤ (r : ℝ) ^ (2 - (d : ℝ)))
    (f : H0 ex → ℝ) (hf_bound : ∀ x : H0 ex, |((1 - (1 - q) • expKernel ex hval (β / (N : ℝ)))⁻¹ *ᵥ f) x| ≤ M_v) :
    let p : ℝ := β / (N : ℝ)
    let v : H0 ex → ℝ := (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ f
    (1 / (N : ℝ)) * ∑ u ∈ quietSlices ex,
      holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p v (u.val * K_edge d l)) ≤
    dotProduct f v + (r : ℝ) ^ (2 - (d : ℝ)) := by
  intro p v
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hβ_pos : 0 < β := by linarith
  have hp0 : 0 ≤ p := div_nonneg hβ_pos.le hNpos.le
  have hp12 : p ≤ 1 / 2 := by dsimp only [p]; rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
  have huntrunc := sum_quietSlices_holeDirichlet_untrunc_le ex hval hp0 (by linarith) hMv v hf_bound
  have hq19 := discrete_Q19 ex hval hp0 (by linarith) hq0 (by linarith) f
  dsimp only at hq19
  have hnn1 : 0 ≤ q * ∑ x : H0 ex, (v x) ^ 2 := mul_nonneg hq0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnn2 : 0 ≤ ((1 - q) / 2) * ∑ x : H0 ex, (v x - (expKernel ex hval p *ᵥ v) x) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hS_hh_le : (∑ s : Fin (K_hh ex), p *
        (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
            s.val s.isLt.le (hhEdgeRev ex hval s).1 -
         trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
            s.val s.isLt.le (hhEdgeRev ex hval s).2) ^ 2) ≤ 4 * dotProduct f v := by
    have hfac : (1 / 4 : ℝ) * (∑ s : Fin (K_hh ex), p *
          (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
              s.val s.isLt.le (hhEdgeRev ex hval s).1 -
           trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
              s.val s.isLt.le (hhEdgeRev ex hval s).2) ^ 2) ≤
        (1 - q) * ∑ s : Fin (K_hh ex), p * (1 - p) *
          (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
              s.val s.isLt.le (hhEdgeRev ex hval s).1 -
           trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
              s.val s.isLt.le (hhEdgeRev ex hval s).2) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro s _
      have hsq := sq_nonneg (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun y => v (gFinal ex hval y)) s.val s.isLt.le (hhEdgeRev ex hval s).1 -
        trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun y => v (gFinal ex hval y)) s.val s.isLt.le (hhEdgeRev ex hval s).2)
      have h14 : (1 / 4 : ℝ) ≤ (1 - q) * (1 - p) := by nlinarith
      have hqp : (1 / 4 : ℝ) * p ≤ (1 - q) * (p * (1 - p)) := by nlinarith
      calc (1 / 4 : ℝ) * (p * _) = ((1 / 4 : ℝ) * p) * _ := by ring
        _ ≤ ((1 - q) * (p * (1 - p))) * _ := mul_le_mul_of_nonneg_right hqp hsq
        _ = _ := by ring
    linarith
  have hdot_nn : 0 ≤ dotProduct f v := by
    have hnn3 : 0 ≤ (1 - q) * ∑ s : Fin (K_hh ex), p * (1 - p) *
        (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
            s.val s.isLt.le (hhEdgeRev ex hval s).1 -
         trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
            s.val s.isLt.le (hhEdgeRev ex hval s).2) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _))
    linarith
  have hdiv_β : (1 / (N : ℝ)) * ∑ u ∈ quietSlices ex,
        holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p v (u.val * K_edge d l)) =
      (1 / β) * ∑ u ∈ quietSlices ex,
        p * holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p v (u.val * K_edge d l)) := by
    rw [← Finset.mul_sum]; dsimp only [p]; field_simp [hβ_pos.ne', hNpos.ne']
  rw [hdiv_β]
  calc (1 / β) * ∑ u ∈ quietSlices ex, p * holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p v (u.val * K_edge d l))
      ≤ (1 / β) * (2 * (4 * dotProduct f v) +
          128 * M_v ^ 2 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3) :=
        mul_le_mul_of_nonneg_left (huntrunc.trans (add_le_add (mul_le_mul_of_nonneg_left hS_hh_le zero_le_two) le_rfl)) (by positivity)
    _ = (8 / β) * dotProduct f v + 128 * M_v ^ 2 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 / (N : ℝ) ^ 2 := by
        dsimp only [p]; field_simp [hβ_pos.ne', hNpos.ne']; ring
    _ ≤ 1 * dotProduct f v + (r : ℝ) ^ (2 - (d : ℝ)) := by
        apply add_le_add _ hNerr
        exact mul_le_mul_of_nonneg_right ((div_le_one hβ_pos).mpr (by linarith)) hdot_nn
    _ = _ := by rw [one_mul]

open Classical in
/-- Quiet-slice average fine hole Dirichlet energy bounded by `E_energy + r^(2 - d)`. -/
theorem dirichlet_avg_le_Q21 {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hr_hi : r ≤ l + 3)
    (hN : N_Q21 d l β r ≤ N) (z : X d l) :
    let b := b0_coarse d β
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    let θ : ℝ := 1 - bL d l N p q
    have hN1 : 1 ≤ N := by
      have : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
      have : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) this
      have := b0_coarse_ge_4 d β; omega
    haveI : NeZero ((l + 3) / b) := ⟨by
      have h1 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
      have := b0_coarse_ge_4 d β
      have := (Nat.le_div_iff_mul_le (by omega : 1 ≤ b)).mpr h1; omega⟩
    let v_of (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex) : H0 ex → ℝ :=
      (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)
    let w_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : X d l → ℝ :=
      physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
        p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l)
    let E_energy : ℝ := ∑ ex : Exposure d l N,
      if hval : isValidExposure d l N ∅ ex then
        expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
      else 0
    (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        (if u ∈ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2)
         then fineHoleDirichlet d l (B_empty u cfg) (w_u u cfg) else 0) ≤
    E_energy + (r : ℝ) ^ (2 - (d : ℝ)) := by
  dsimp only
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  let θ : ℝ := 1 - bL d l N p q
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hβ_boot : β₀_boot d ≤ β := le_trans (β₀_boot_le_β₀_Q5 d) hβ
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hL_boot : L₀_boot d β ≤ l + 3 := le_trans (le_max_left _ _) hL
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have hN_Q16 : N_Q16 d l β r ≤ N := le_trans (le_max_left _ _) hN
  have hN_Q5 : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN_Q16
  have hN_boot : N₀_boot d l β ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_Q5
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_Q5
  have hN1 : 1 ≤ N := by omega
  haveI : NeZero ((l + 3) / b) := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  obtain ⟨_, _, hr16, _, hq0, hq14, hq_lo, _, _⟩ := r_Q16_basic_bounds hd hβ hr_lo hr_hi
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2β_le_N : 2 * β ≤ (N : ℝ) := by
    have h1 : Nat.ceil (2 * β) + 1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_trans (Nat.le_succ _) h1))
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr (by linarith)
  have hw_nn := jointWeight_nonneg d l N hp0 hp1 hq0.le (by linarith)
  have hbL_le : bL d l N p q ≤ 1 / 2 := (bL_le_half_of_q_ge hd hβ_boot hL_boot hN_boot hq_lo (by linarith)).2
  have hθ_ge : 1 / 2 ≤ θ := by dsimp only [θ]; linarith
  let M_v : ℝ := Real.sqrt (V d l : ℝ) * (4 / (r : ℝ) ^ d) / q
  have hMv_pos : 0 < M_v := by dsimp only [M_v]; positivity
  have hNerr_le : 128 * M_v ^ 2 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 / (N : ℝ) ^ 2 ≤ (r : ℝ) ^ (2 - (d : ℝ)) := by
    set A : ℝ := 128 * M_v ^ 2 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2 * (r : ℝ) ^ ((d : ℝ) - 2)
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    have hN_ge : Real.sqrt A ≤ (N : ℝ) := by
      have h1 : Nat.ceil (Real.sqrt A) + 1 ≤ N :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
      exact (Nat.le_ceil (Real.sqrt A)).trans (by exact_mod_cast (le_trans (Nat.le_succ _) h1))
    have hA_le : A ≤ (N : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg A) hN_ge 2
      rwa [Real.sq_sqrt hA_nn] at hsq
    rw [div_le_iff₀ (pow_pos hNpos 2)]
    have hr_inv : (r : ℝ) ^ ((d : ℝ) - 2) * (r : ℝ) ^ (2 - (d : ℝ)) = 1 := by
      rw [← Real.rpow_add hr_pos, show ((d : ℝ) - 2) + (2 - (d : ℝ)) = 0 by ring, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg hr_pos.le (2 - (d : ℝ)))
    calc 128 * M_v ^ 2 * (d : ℝ) ^ 3 * (V d l : ℝ) * β ^ 2
        = A * (r : ℝ) ^ (2 - (d : ℝ)) := by
            dsimp only [A]; rw [mul_assoc _ ((r : ℝ) ^ ((d : ℝ) - 2)), hr_inv, mul_one]
      _ ≤ (N : ℝ) ^ 2 * (r : ℝ) ^ (2 - (d : ℝ)) := hmul
      _ = (r : ℝ) ^ (2 - (d : ℝ)) * (N : ℝ) ^ 2 := by ring
  let v_of (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex) : H0 ex → ℝ :=
    (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)
  have hper_ex : ∀ (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex),
      (1 / (N : ℝ)) * ∑ u ∈ quietSlices ex,
        holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p (v_of ex hval) (u.val * K_edge d l)) ≤
      dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval) + (r : ℝ) ^ (2 - (d : ℝ)) :=
    fun ex hval => per_exposure_dirichlet_le ex hval r hN1 hβ16 h2β_le_N hq0 (by linarith) hMv_pos hr_pos hNerr_le
      (fun j => f_src b r hN1 β p q θ z ex j.1)
      (abs_resolvent_v_le ex hval hp0 hp1 hq0 (by linarith) (by positivity) _
        (fun j => abs_f_src_le b r hN1 hp0 hp1 hq0.le (by linarith) hθ_ge (by omega) hr_hi z ex j.1)).2
  have hrew_lhs : (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          (if u ∈ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2)
           then fineHoleDirichlet d l (B_empty u cfg)
             (physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
               p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l))
           else 0) =
      ∑ ex : Exposure d l N,
        if hval : isValidExposure d l N ∅ ex then
          expProb d l N p q ∅ ex *
            ((1 / (N : ℝ)) * ∑ u ∈ quietSlices ex,
              holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p (v_of ex hval) (u.val * K_edge d l)))
        else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hper_cfg : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
        (1 / (N : ℝ)) * ∑ u : Fin N, jointWeight d l N p q cfg *
          (if u ∈ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2)
           then fineHoleDirichlet d l (B_empty u cfg)
             (physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
               p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l))
           else 0) =
        jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u ∈ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2),
          holeDirichlet (extractExposure d l N ∅ cfg.1 cfg.2) (u.val * K_edge d l)
            (physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
              p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l))) := by
      intro cfg
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (N : ℝ)), mul_assoc]
      congr 2; rw [← Finset.sum_filter]
      have hfq : univ.filter (fun u : Fin N => u ∈ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2)) =
          quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) := by ext u; simp
      rw [hfq]
      apply Finset.sum_congr rfl; intro u _
      exact (holeDirichlet_eq_fineHoleDirichlet (extractExposure d l N ∅ cfg.1 cfg.2) (u.val * K_edge d l) _).symm
    simp_rw [hper_cfg]
    have hgroup : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u ∈ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2),
          holeDirichlet (extractExposure d l N ∅ cfg.1 cfg.2) (u.val * K_edge d l)
            (physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
              p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l))) =
        ∑ ex : Exposure d l N,
          if hval : isValidExposure d l N ∅ ex then
            (if extractExposure d l N ∅ cfg.1 cfg.2 = ex then jointWeight d l N p q cfg else 0) *
              ((1 / (N : ℝ)) * ∑ u ∈ quietSlices ex,
                holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p (v_of ex hval) (u.val * K_edge d l)))
          else 0 := by
      intro cfg; symm
      rw [Finset.sum_eq_single (extractExposure d l N ∅ cfg.1 cfg.2)]
      · rw [dif_pos (extractExposure_valid d l N ∅ cfg.1 cfg.2), if_pos rfl]
      · intro ex _ hne
        by_cases hv : isValidExposure d l N ∅ ex
        · rw [dif_pos hv, if_neg (Ne.symm hne), zero_mul]
        · rw [dif_neg hv]
      · intro hnot; exact absurd (mem_univ _) hnot
    simp_rw [hgroup]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ex _
    by_cases hv : isValidExposure d l N ∅ ex
    · simp only [hv, ↓reduceDIte, expProb, Finset.sum_mul]
    · simp only [hv, ↓reduceDIte, Finset.sum_const_zero]
  rw [hrew_lhs]
  have hsum_expProb : (∑ ex : Exposure d l N,
      if isValidExposure d l N ∅ ex then expProb d l N p q ∅ ex else 0) = 1 := by
    have hrew : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg = ∑ ex : Exposure d l N,
          if isValidExposure d l N ∅ ex then
            (if extractExposure d l N ∅ cfg.1 cfg.2 = ex then jointWeight d l N p q cfg else 0)
          else 0 := by
      intro cfg; symm
      rw [Finset.sum_eq_single (extractExposure d l N ∅ cfg.1 cfg.2)]
      · rw [if_pos (extractExposure_valid d l N ∅ cfg.1 cfg.2), if_pos rfl]
      · intro ex _ hne
        by_cases hv : isValidExposure d l N ∅ ex
        · rw [if_pos hv, if_neg (Ne.symm hne)]
        · rw [if_neg hv]
      · intro hnot; exact absurd (mem_univ _) hnot
    calc (∑ ex : Exposure d l N, if isValidExposure d l N ∅ ex then expProb d l N p q ∅ ex else 0)
        = ∑ ex : Exposure d l N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            if isValidExposure d l N ∅ ex then
              (if extractExposure d l N ∅ cfg.1 cfg.2 = ex then jointWeight d l N p q cfg else 0)
            else 0 := by
          apply Finset.sum_congr rfl; intro ex _
          by_cases hv : isValidExposure d l N ∅ ex
          · simp only [hv, ↓reduceIte, expProb]
          · simp only [hv, ↓reduceIte, Finset.sum_const_zero]
      _ = ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro cfg _; exact (hrew cfg).symm
      _ = 1 := sum_jointWeight_eq_one d l N p q
  calc ∑ ex : Exposure d l N,
        (if hval : isValidExposure d l N ∅ ex then
          expProb d l N p q ∅ ex *
            ((1 / (N : ℝ)) * ∑ u ∈ quietSlices ex,
              holeDirichlet ex (u.val * K_edge d l) (physTrajBwd ex hval p (v_of ex hval) (u.val * K_edge d l)))
        else 0)
      ≤ ∑ ex : Exposure d l N,
        ((if hval : isValidExposure d l N ∅ ex then
            expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
          else 0) +
         (if isValidExposure d l N ∅ ex then expProb d l N p q ∅ ex else 0) * (r : ℝ) ^ (2 - (d : ℝ))) := by
        apply Finset.sum_le_sum; intro ex _
        by_cases hval : isValidExposure d l N ∅ ex
        · rw [dif_pos hval, dif_pos hval, if_pos hval, ← mul_add]
          have hep_nn : 0 ≤ expProb d l N p q ∅ ex :=
            Finset.sum_nonneg fun cfg _ => by
              by_cases hcfg : extractExposure d l N ∅ cfg.1 cfg.2 = ex
              · rw [if_pos hcfg]; exact hw_nn cfg
              · rw [if_neg hcfg]
          exact mul_le_mul_of_nonneg_left (hper_ex ex hval) hep_nn
        · rw [dif_neg hval, dif_neg hval, if_neg hval, zero_mul, add_zero]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_expProb, one_mul]

end UntruncatedDirichlet

section CoarseBoxRieszAndMoments

/-- Any two points in `coarseBox d m z_Q s_Q` (`s_Q ≤ m`) have torus distance `≤ s_Q`. -/
private lemma torusDist_le_of_mem_coarseBox_pair {d m : ℕ} [NeZero m]
    {z_Q z₁ z₂ : TPt d m} {s_Q : ℕ} (hsm : s_Q ≤ m)
    (h1 : z₁ ∈ coarseBox d m z_Q s_Q) (h2 : z₂ ∈ coarseBox d m z_Q s_Q) :
    torusDist d m z₁ z₂ ≤ s_Q := by
  unfold torusDist; rw [Finset.sup_le_iff]; intro j _
  have hv1 : (z₁ j - z_Q j).val < s_Q := (mem_filter.mp h1).2 j
  have hv2 : (z₂ j - z_Q j).val < s_Q := (mem_filter.mp h2).2 j
  have hsub : z₁ j - z₂ j = (z₁ j - z_Q j) - (z₂ j - z_Q j) := by ring
  rw [hsub]
  set a := (z₁ j - z_Q j).val
  set b := (z₂ j - z_Q j).val
  have ha_eq : (z₁ j - z_Q j) = (a : ZMod m) := (ZMod.natCast_zmod_val _).symm
  have hb_eq : (z₂ j - z_Q j) = (b : ZMod m) := (ZMod.natCast_zmod_val _).symm
  rw [ha_eq, hb_eq]
  rcases le_total b a with hba | hab
  · have hcast : ((a : ZMod m) - (b : ZMod m)) = ((a - b : ℕ) : ZMod m) := by rw [Nat.cast_sub hba]
    rw [hcast]
    exact (zmodDist_natCast_le m (a - b)).trans (by omega)
  · have hcast : ((a : ZMod m) - (b : ZMod m)) = -((b - a : ℕ) : ZMod m) := by
      rw [Nat.cast_sub hab]; ring
    rw [hcast, zmodDist_neg]
    exact (zmodDist_natCast_le m (b - a)).trans (by omega)

/-- Elementary discrete derivative bound for `(1 + j)^(2 - d)` via Bernoulli's inequality. -/
private lemma diff_rpow_two_sub_d_le {d : ℕ} (hd : 3 ≤ d) (j : ℕ) :
    (1 + (j : ℝ)) ^ (2 - (d : ℝ)) - (1 + ((j + 1 : ℕ) : ℝ)) ^ (2 - (d : ℝ)) ≤
      (d : ℝ) * (1 + (j : ℝ)) ^ (1 - (d : ℝ)) := by
  set n : ℕ := d - 2
  have ha_pos : (0 : ℝ) < 1 + (j : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < 2 + (j : ℝ) := by positivity
  have hcast : (1 + ((j + 1 : ℕ) : ℝ)) = 2 + (j : ℝ) := by push_cast; ring
  rw [hcast]
  have hexp_n : (2 : ℝ) - (d : ℝ) = -(n : ℝ) := by
    dsimp only [n]; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
  have hexp_n1 : (1 : ℝ) - (d : ℝ) = -((n + 1 : ℕ) : ℝ) := by
    dsimp only [n]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring
  rw [hexp_n, hexp_n1, Real.rpow_neg ha_pos.le, Real.rpow_neg hb_pos.le, Real.rpow_neg ha_pos.le,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  have hbern := bernoulli_sub_le_pow (x := 1 / (2 + (j : ℝ))) (by positivity)
    ((div_le_one hb_pos).mpr (by linarith)) n
  have h1mx : (1 - 1 / (2 + (j : ℝ))) ^ n = (1 + (j : ℝ)) ^ n / (2 + (j : ℝ)) ^ n := by
    rw [show 1 - 1 / (2 + (j : ℝ)) = (1 + (j : ℝ)) / (2 + (j : ℝ)) by field_simp [hb_pos.ne']; ring, div_pow]
  rw [h1mx] at hbern
  have hmul := mul_le_mul_of_nonneg_left hbern (inv_nonneg.mpr (pow_pos ha_pos n).le)
  have hleft : ((1 + (j : ℝ)) ^ n)⁻¹ * ((1 + (j : ℝ)) ^ n / (2 + (j : ℝ)) ^ n) = ((2 + (j : ℝ)) ^ n)⁻¹ := by
    field_simp [(pow_pos ha_pos n).ne', (pow_pos hb_pos n).ne']
  rw [hleft] at hmul
  have hdiff : ((1 + (j : ℝ)) ^ n)⁻¹ - ((2 + (j : ℝ)) ^ n)⁻¹ ≤
      ((1 + (j : ℝ)) ^ n)⁻¹ * ((n : ℝ) * (1 / (2 + (j : ℝ)))) := by linarith
  refine hdiff.trans ?_
  have hn_le_d : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show n ≤ d by omega)
  have hdiv : 1 / (2 + (j : ℝ)) ≤ 1 / (1 + (j : ℝ)) :=
    one_div_le_one_div_of_le ha_pos (by linarith)
  calc ((1 + (j : ℝ)) ^ n)⁻¹ * ((n : ℝ) * (1 / (2 + (j : ℝ))))
      ≤ ((1 + (j : ℝ)) ^ n)⁻¹ * ((d : ℝ) * (1 / (1 + (j : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hn_le_d hdiv (by positivity) (Nat.cast_nonneg d)) (by positivity)
    _ = (d : ℝ) * ((1 + (j : ℝ)) ^ (n + 1))⁻¹ := by
        rw [pow_succ]; field_simp [ha_pos.ne']

/-- Coarse-box Riesz double sum bound via Abel summation:
`∑ z₁ ∈ Q, ∑ z₂ ∈ Q, (1 + torusDist z₁ z₂)^(2 - d) ≤ (4 + d) * 3^d * s_Q^(d + 2)`. -/
theorem sum_riesz_coarseBox_le {d m : ℕ} (hd : 3 ≤ d) [NeZero m]
    (z_Q : TPt d m) {s_Q : ℕ} (hs1 : 1 ≤ s_Q) (hsm : s_Q ≤ m) :
    let Q := coarseBox d m z_Q s_Q
    ∑ z₁ ∈ Q, ∑ z₂ ∈ Q, (1 + (torusDist d m z₁ z₂ : ℝ)) ^ (2 - (d : ℝ)) ≤
      (4 + (d : ℝ)) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ (d + 2) := by
  intro Q
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let f (k : ℕ) : ℝ := (1 + (k : ℝ)) ^ (2 - (d : ℝ))
  have hf_decr : ∀ j : ℕ, 0 ≤ f j - f (j + 1) := fun j => by
    rw [sub_nonneg]; dsimp only [f]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  have habel : ∀ k ≤ s_Q, f k = f s_Q + ∑ j ∈ range s_Q, if k ≤ j then f j - f (j + 1) else 0 := by
    intro k hk
    have hind : ∀ n : ℕ, k ≤ n → f k = f n + ∑ j ∈ range n, if k ≤ j then f j - f (j + 1) else 0 := by
      intro n; induction n with
      | zero =>
        intro h
        have hk0 : k = 0 := by omega
        rw [hk0]
        simp
      | succ n' ih =>
        intro hk'
        rw [Finset.sum_range_succ]
        rcases eq_or_lt_of_le hk' with rfl | hlt
        · rw [if_neg (by omega)]
          have hz : ∑ j ∈ range n', (if n' + 1 ≤ j then f j - f (j + 1) else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => if_neg (by have := mem_range.mp hj; omega)
          rw [hz, add_zero, add_zero]
        · have hk_le : k ≤ n' := by omega
          rw [if_pos hk_le]; linarith [ih hk_le]
    exact hind s_Q hk
  have hper_z1 : ∀ z₁ ∈ Q, ∑ z₂ ∈ Q, f (torusDist d m z₁ z₂) ≤ (4 + (d : ℝ)) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ 2 := by
    intro z₁ hz₁
    have hrew : ∑ z₂ ∈ Q, f (torusDist d m z₁ z₂) =
        (Q.card : ℝ) * f s_Q + ∑ j ∈ range s_Q,
          ((Q.filter (fun z₂ => torusDist d m z₁ z₂ ≤ j)).card : ℝ) * (f j - f (j + 1)) := by
      have h1 : ∀ z₂ ∈ Q, f (torusDist d m z₁ z₂) =
          f s_Q + ∑ j ∈ range s_Q, if torusDist d m z₁ z₂ ≤ j then f j - f (j + 1) else 0 := fun z₂ hz₂ =>
        habel _ (torusDist_le_of_mem_coarseBox_pair hsm hz₁ hz₂)
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
      congr 1; apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    have hcard_ball : ∀ j : ℕ, ((Q.filter (fun z₂ => torusDist d m z₁ z₂ ≤ j)).card : ℝ) ≤
        (3 : ℝ) ^ d * (1 + (j : ℝ)) ^ d := by
      intro j
      have hsub : Q.filter (fun z₂ => torusDist d m z₁ z₂ ≤ j) ⊆
          univ.filter (fun z₂ : TPt d m => torusDist d m z₂ z₁ ≤ j) := fun z₂ hz₂ =>
        mem_filter.mpr ⟨mem_univ _, by rw [torusDist_comm]; exact (mem_filter.mp hz₂).2⟩
      have hnat : (Q.filter (fun z₂ => torusDist d m z₁ z₂ ≤ j)).card ≤ (3 * (1 + j)) ^ d :=
        ((card_le_card hsub).trans (card_torusBall_le d m z₁ j)).trans (Nat.pow_le_pow_left (by omega) d)
      have hcast : ((Q.filter (fun z₂ => torusDist d m z₁ z₂ ≤ j)).card : ℝ) ≤ ((3 * (1 + j)) ^ d : ℕ) := by
        exact_mod_cast hnat
      push_cast at hcast; rwa [mul_pow] at hcast
    have hbd_term : (Q.card : ℝ) * f s_Q ≤ 4 * (3 : ℝ) ^ d * (s_Q : ℝ) ^ 2 := by
      have hQ_sub : Q ⊆ Q.filter (fun z₂ => torusDist d m z₁ z₂ ≤ s_Q) := fun z₂ hz₂ =>
        mem_filter.mpr ⟨hz₂, torusDist_le_of_mem_coarseBox_pair hsm hz₁ hz₂⟩
      have hQ_le : (Q.card : ℝ) ≤ (3 : ℝ) ^ d * (1 + (s_Q : ℝ)) ^ d :=
        le_trans (by exact_mod_cast card_le_card hQ_sub) (hcard_ball s_Q)
      have h1s : 1 + (s_Q : ℝ) ≤ 2 * (s_Q : ℝ) := by
        have : (1 : ℝ) ≤ (s_Q : ℝ) := by exact_mod_cast hs1
        linarith
      calc (Q.card : ℝ) * f s_Q
          ≤ ((3 : ℝ) ^ d * (1 + (s_Q : ℝ)) ^ d) * (1 + (s_Q : ℝ)) ^ (2 - (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hQ_le (Real.rpow_nonneg (by positivity) _)
        _ = (3 : ℝ) ^ d * (1 + (s_Q : ℝ)) ^ 2 := by
            rw [mul_assoc, ← Real.rpow_natCast (1 + (s_Q : ℝ)) d, ← Real.rpow_add (by positivity),
                show (d : ℝ) + (2 - (d : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ (3 : ℝ) ^ d * (2 * (s_Q : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1s 2) (by positivity)
        _ = 4 * (3 : ℝ) ^ d * (s_Q : ℝ) ^ 2 := by ring
    have hsum_term : ∑ j ∈ range s_Q,
          ((Q.filter (fun z₂ => torusDist d m z₁ z₂ ≤ j)).card : ℝ) * (f j - f (j + 1)) ≤
        (d : ℝ) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ 2 := by
      calc ∑ j ∈ range s_Q, ((Q.filter (fun z₂ => torusDist d m z₁ z₂ ≤ j)).card : ℝ) * (f j - f (j + 1))
          ≤ ∑ j ∈ range s_Q, ((3 : ℝ) ^ d * (1 + (j : ℝ)) ^ d) * ((d : ℝ) * (1 + (j : ℝ)) ^ (1 - (d : ℝ))) :=
            Finset.sum_le_sum fun j _ => mul_le_mul (hcard_ball j) (diff_rpow_two_sub_d_le hd j)
              (hf_decr j) (by positivity)
        _ = (d : ℝ) * (3 : ℝ) ^ d * ∑ j ∈ range s_Q, (1 + (j : ℝ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
            have hp : (1 + (j : ℝ)) ^ d * (1 + (j : ℝ)) ^ (1 - (d : ℝ)) = 1 + (j : ℝ) := by
              rw [← Real.rpow_natCast (1 + (j : ℝ)) d, ← Real.rpow_add (by positivity),
                  show (d : ℝ) + (1 - (d : ℝ)) = 1 by ring, Real.rpow_one]
            calc ((3 : ℝ) ^ d * (1 + (j : ℝ)) ^ d) * ((d : ℝ) * (1 + (j : ℝ)) ^ (1 - (d : ℝ)))
                = (d : ℝ) * (3 : ℝ) ^ d * ((1 + (j : ℝ)) ^ d * (1 + (j : ℝ)) ^ (1 - (d : ℝ))) := by ring
              _ = _ := by rw [hp]
        _ ≤ (d : ℝ) * (3 : ℝ) ^ d * ((s_Q : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc ∑ j ∈ range s_Q, (1 + (j : ℝ))
                ≤ ∑ _j ∈ range s_Q, (s_Q : ℝ) := Finset.sum_le_sum fun j hj => by
                    have hlt : j + 1 ≤ s_Q := mem_range.mp hj
                    have hcast : ((j + 1 : ℕ) : ℝ) ≤ (s_Q : ℝ) := by exact_mod_cast hlt
                    push_cast at hcast; linarith
              _ = (s_Q : ℝ) ^ 2 := by rw [Finset.sum_const, card_range, nsmul_eq_mul, sq]
    linarith
  have hQ_card : (Q.card : ℝ) = (s_Q : ℝ) ^ d := by
    rw [card_coarseBox z_Q hsm, Nat.cast_pow]
  calc ∑ z₁ ∈ Q, ∑ z₂ ∈ Q, f (torusDist d m z₁ z₂)
      ≤ ∑ _z₁ ∈ Q, ((4 + (d : ℝ)) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ 2) := Finset.sum_le_sum hper_z1
    _ = (Q.card : ℝ) * ((4 + (d : ℝ)) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (4 + (d : ℝ)) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ (d + 2) := by rw [hQ_card, pow_add]; ring

open Classical in
/-- Triple moment bound on `goodGeom`:
`E[1_{goodGeom} * coarseLoad e * (rad z₁)^d * (rad z₂)^d] ≤ √M_load2 * √M_rad4d`. -/
theorem triple_moment_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d l N b : ℕ} [NeZero ((l + 3) / b)] {β p_eff M0 : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hb : b0_coarse d β ≤ b) (hN : b ≤ N) (hL : 200 * b ≤ l + 3)
    (hM0 : (2 * d : ℝ) ≤ M0) (hp0 : 0 ≤ p_eff) (hp_le : p_eff ≤ p0_coarse d b)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (cfg : Ω → SwitchCfg d l N)
    (hcfg_marg : ∀ τ : SwitchCfg d l N, ∑ ω ∈ univ.filter (fun ω => cfg ω = τ), w ω = bernWeight d l N (β / (N : ℝ)) τ)
    (G : Ω → Prop) (u : Fin N) (B_u : Ω → Finset (X d l))
    (hsparse_B : ∀ S : Finset (X d l),
      (∀ (x₀ : X d l) (r : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ r)).card : ℝ) ≤ M0 * (1 + (r : ℝ)) ^ alpha_coarse) →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B_u ω), w ω ≤ p_eff ^ S.card)
    (e : TPt d ((l + 3) / b) × Fin d) (z₁ z₂ : TPt d ((l + 3) / b)) :
    have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
    ∑ ω ∈ univ.filter (goodGeom d l N b cfg u B_u G),
        w ω * (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ) *
          (radiusR d l N b cfg u B_u G ω z₁ : ℝ) ^ d *
          (radiusR d l N b cfg u B_u G ω z₂ : ℝ) ^ d ≤
      Real.sqrt (momentConst (C_8 d) (c_8 d b) (ξ_8 d) 2) *
        Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d)) := by
  intro hbM
  let S := univ.filter (goodGeom d l N b cfg u B_u G)
  let Lf (ω : Ω) : ℝ := (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ)
  let R1 (ω : Ω) : ℝ := (radiusR d l N b cfg u B_u G ω z₁ : ℝ) ^ d
  let R2 (ω : Ω) : ℝ := (radiusR d l N b cfg u B_u G ω z₂ : ℝ) ^ d
  have hL2 := detour_load_moment_bound hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum cfg hcfg_marg G u B_u hsparse_B 2 e
  have hR1_4 := radius_moment_bound hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum cfg hcfg_marg G u B_u hsparse_B (4 * d) z₁
  have hR2_4 := radius_moment_bound hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum cfg hcfg_marg G u B_u hsparse_B (4 * d) z₂
  have hcs1 := weighted_cs_le S (w := w) (a := Lf) (b := fun ω => R1 ω * R2 ω)
    (fun ω _ => hw_nn ω) (fun ω _ => Nat.cast_nonneg _) (fun ω _ => by dsimp only [R1, R2]; positivity)
  have hcs2 := weighted_cs_le S (w := w) (a := fun ω => (R1 ω) ^ 2) (b := fun ω => (R2 ω) ^ 2)
    (fun ω _ => hw_nn ω) (fun ω _ => sq_nonneg _) (fun ω _ => sq_nonneg _)
  have hpow4 : ∀ (x : ℝ), ((x ^ d) ^ 2) ^ 2 = x ^ (4 * d) := fun x => by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hR12_sq : ∑ ω ∈ S, w ω * (R1 ω * R2 ω) ^ 2 ≤ momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d) := by
    have hrew : ∑ ω ∈ S, w ω * (R1 ω * R2 ω) ^ 2 = ∑ ω ∈ S, w ω * (R1 ω) ^ 2 * (R2 ω) ^ 2 := by
      apply Finset.sum_congr rfl; intro ω _; ring
    rw [hrew]
    refine hcs2.trans ?_
    have hm1 : ∑ ω ∈ S, w ω * ((R1 ω) ^ 2) ^ 2 ≤ momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d) := by
      simpa [S, R1, hpow4] using hR1_4
    have hm2 : ∑ ω ∈ S, w ω * ((R2 ω) ^ 2) ^ 2 ≤ momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d) := by
      simpa [S, R2, hpow4] using hR2_4
    have hM_nn : 0 ≤ momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d) :=
      le_trans (Finset.sum_nonneg fun ω _ => mul_nonneg (hw_nn ω) (sq_nonneg _)) hm1
    calc Real.sqrt (∑ ω ∈ S, w ω * ((R1 ω) ^ 2) ^ 2) * Real.sqrt (∑ ω ∈ S, w ω * ((R2 ω) ^ 2) ^ 2)
        ≤ Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d)) *
          Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d)) :=
          mul_le_mul (Real.sqrt_le_sqrt hm1) (Real.sqrt_le_sqrt hm2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d) := Real.mul_self_sqrt hM_nn
  have hrew0 : ∑ ω ∈ S, w ω * Lf ω * R1 ω * R2 ω = ∑ ω ∈ S, w ω * Lf ω * (R1 ω * R2 ω) := by
    apply Finset.sum_congr rfl; intro ω _; ring
  rw [hrew0]
  exact hcs1.trans (mul_le_mul (Real.sqrt_le_sqrt hL2) (Real.sqrt_le_sqrt hR12_sq)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

open Classical in
/-- Every qualified hole `i ∈ J ∩ box z_D s_D` (`r ≤ s_D ≤ l + 3`) maps its exit block into
the covering coarse box `Q_D := coarseBox d m (boxCoverCorner z_D s_D) (boxCoverSide l b s_D)`. -/
lemma exitBlock_mem_coarseBox {d l N b r s_D : ℕ} [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hb : 1 ≤ b) (hN1 : 1 ≤ N) (hL : 200 * b ≤ l + 3)
    (hr120 : (120 * b) ^ (8 * d) ≤ r) (hrs : r ≤ s_D)
    {β : ℝ} (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l)
    (z_D : X d l) {i : X d l} (hiD : i ∈ box d l z_D s_D)
    (hq : isQualHole b r hN1 β u cfg i) :
    exitBlock b r hN1 β u cfg i ∈
      coarseBox d ((l + 3) / b) (boxCoverCorner z_D s_D) (boxCoverSide l b s_D) := by
  have hspec := qualHole_exit_spec hd hb hN1 hL u cfg hq
  dsimp only at hspec
  have hdist_fine : torusDist d (l + 3) i (exitHole b r hN1 β u cfg i) ≤ D₀_src d b r := by
    have hmem := hspec.2.2.2.2.2.2.2.1 (u.val * K_edge d l) le_rfl
    exact (mem_filter.mp hmem).2
  have hcf := coarse_dist_le_fine_dist hb (by omega) i (exitHole b r hN1 β u cfg i)
  obtain ⟨_, _, hDhi⟩ := D₀_src_bounds hd hb hr120
  have hr_ge1 : 1 ≤ r := by
    have : 1 ≤ (120 * b) ^ (8 * d) := Nat.one_le_pow _ _ (by omega)
    omega
  have hD_le_r : D₀_src d b r ≤ r := by
    have h1 : (D₀_src d b r : ℝ) ≤ (r : ℝ) := by
      have hhr : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      have hexp : (1 : ℝ) / (8 * (d : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 8 * d by omega)
      exact hDhi.trans ((Real.rpow_le_rpow_of_exponent_le hhr hexp).trans (by rw [Real.rpow_one]))
    exact_mod_cast h1
  have hdist_ie : torusDist d ((l + 3) / b) (blockOf d l b i) (exitBlock b r hN1 β u cfg i) ≤ s_D / b + 2 := by
    have hdiv := Nat.div_add_mod s_D b
    have hmod := Nat.mod_lt s_D hb
    have hlt : b * torusDist d ((l + 3) / b) (blockOf d l b i) (exitBlock b r hN1 β u cfg i) < b * (s_D / b + 3) := by
      change b * torusDist d ((l + 3) / b) (blockOf d l b i) (blockOf d l b (exitHole b r hN1 β u cfg i)) < _
      nlinarith
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
  have hdist_zi := blockOf_mem_ball_of_mem_box hb (by omega) z_D s_D hiD
  have htri := torusDist_triangle d ((l + 3) / b) (blockOf d l b z_D) (blockOf d l b i) (exitBlock b r hN1 β u cfg i)
  have hle_tot : torusDist d ((l + 3) / b) (blockOf d l b z_D) (exitBlock b r hN1 β u cfg i) ≤ 2 * (s_D / b + 2) := by
    exact le_trans htri (by omega)
  exact mem_coarseBox_of_torusDist_le z_D s_D hle_tot

open Classical in
/-- Multiplicity bound: at most `(6 * b)^d * (radiusR z')^d` qualified holes in `D` share exit block `z'`. -/
lemma card_exitBlock_fiber_le {d l N b : ℕ} (r : ℕ) [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hb : 1 ≤ b) (hN1 : 1 ≤ N) (hL : 200 * b ≤ l + 3)
    (β : ℝ) (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l)
    (D : Finset (X d l)) (z' : TPt d ((l + 3) / b)) :
    (((qualSet b r hN1 β u cfg ∩ D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card : ℝ) ≤
      (6 * (b : ℝ)) ^ d *
        (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z' : ℝ) ^ d := by
  set F := (qualSet b r hN1 β u cfg ∩ D).filter (fun i => exitBlock b r hN1 β u cfg i = z')
  by_cases hne : F.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    have hq₀ : isQualHole b r hN1 β u cfg i₀ := (mem_filter.mp (mem_inter.mp (mem_filter.mp hi₀).1).1).2
    have hgood : goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg := hq₀.2.1
    have hrad_eq : radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z' =
        coarseRadius d ((l + 3) / b) (dirtySet d l N b cfg.1 (uDirty hN1 u) (B_empty u cfg)) z' := by
      unfold radiusR; rw [if_pos hgood]
    have hR1 : 1 ≤ radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z' := by
      rw [hrad_eq]; unfold coarseRadius; dsimp only; omega
    have hsub : F ⊆ univ.filter (fun x : X d l =>
        torusDist d ((l + 3) / b) z' (blockOf d l b x) ≤
          radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z') := by
      intro i hi
      have hqi : isQualHole b r hN1 β u cfg i := (mem_filter.mp (mem_inter.mp (mem_filter.mp hi).1).1).2
      have hzeq : exitBlock b r hN1 β u cfg i = z' := (mem_filter.mp hi).2
      have hspec := qualHole_exit_spec hd hb hN1 hL u cfg hqi
      have hd_le := hspec.2.2.2.2.2.2.2.2.2
      rw [hzeq, ← hrad_eq] at hd_le
      exact mem_filter.mpr ⟨mem_univ _, hd_le⟩
    have hnat := (card_le_card hsub).trans (card_fine_in_coarseBall_le hb (by omega) z' hR1)
    have hcast : (F.card : ℝ) ≤ ((6 * b * radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z') ^ d : ℕ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rwa [mul_pow] at hcast
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    positivity

end CoarseBoxRieszAndMoments

end Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyDirichlet
