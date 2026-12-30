import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGap

/-!
# Section 15.8 Part B2: Local Energy Payment and Multi-Period Real-Hole Oscillation (Q20)

Proves `locEnergy`, `sum_locEnergy_le_Q19`, `realHolePath_period_diff_le`, and
`realHolePath_multiPeriod_diff_le` (discrete Section 15.8 eq (Q20)).
-/

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyPath

open scoped BigOperators
open Finset Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGap

section LocalEnergyQ20

/-- Local energy `E_i` around vertex `i` at radius `D + 2`: seam difference squared plus
local unrevealed hole-hole step gradients squared. -/
noncomputable def locEnergy {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (p : ℝ) (v : H0 ex → ℝ) (i : X d l) (D : ℕ) : ℝ :=
  (∑ y ∈ ballX d l i (D + 2),
    if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0) +
  (∑ m ∈ localSteps d l N i (D + 2),
    if ex.revealed m = none then
      p * (physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 -
           physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2) ^ 2
    else 0)

theorem locEnergy_nonneg {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) {p : ℝ} (hp0 : 0 ≤ p)
    (v : H0 ex → ℝ) (i : X d l) (D : ℕ) :
    0 ≤ locEnergy ex hval p v i D := by
  unfold locEnergy
  apply add_nonneg
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact mul_nonneg hp0 (sq_nonneg _); exact le_rfl]

/-- Overlap bound: `∑ i : X d l, locEnergy ex hval p v i D ≤ 12 * (2 * D + 5)^d * dotProduct f v`
when `T = ∅`, `0 ≤ p ≤ 1/2`, `0 < q ≤ 1/2`, and `v = (1 - (1 - q) • expKernel)⁻¹ *ᵥ f`! -/
theorem sum_locEnergy_le_Q19 {d l N : ℕ} (ex : Exposure d l N)
    (hval : isValidExposure d l N ∅ ex) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (f : H0 ex → ℝ) (D : ℕ) :
    let v : H0 ex → ℝ := (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ f
    ∑ i : X d l, locEnergy ex hval p v i D ≤
      12 * (2 * (D : ℝ) + 5) ^ d * dotProduct f v := by
  intro v
  have hq19 := discrete_Q19 ex hval hp0 (by linarith) hq0 (by linarith) f
  dsimp only at hq19
  set S_seam := ∑ x : H0 ex, (v x - (expKernel ex hval p *ᵥ v) x) ^ 2
  set S_hh := ∑ r : Fin (K_hh ex), p *
    (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
        r.val r.isLt.le (hhEdgeRev ex hval r).1 -
     trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
        r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2
  have hS_seam_le : S_seam ≤ 4 * dotProduct f v := by
    have hnn1 : 0 ≤ q * ∑ x : H0 ex, (v x) ^ 2 := mul_nonneg hq0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ (1 - q) * ∑ r : Fin (K_hh ex), p * (1 - p) *
        (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
            r.val r.isLt.le (hhEdgeRev ex hval r).1 -
         trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
            r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg _))
    have hS_nn : 0 ≤ S_seam := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcoef : (1 / 4 : ℝ) * S_seam ≤ ((1 - q) / 2) * S_seam :=
      mul_le_mul_of_nonneg_right (by linarith) hS_nn
    linarith
  have hS_hh_le : S_hh ≤ 4 * dotProduct f v := by
    have hnn1 : 0 ≤ q * ∑ x : H0 ex, (v x) ^ 2 := mul_nonneg hq0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ ((1 - q) / 2) * S_seam := mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hfac : (1 / 4 : ℝ) * S_hh ≤ (1 - q) * ∑ r : Fin (K_hh ex), p * (1 - p) *
        (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
            r.val r.isLt.le (hhEdgeRev ex hval r).1 -
         trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
            r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro r _
      have hsq := sq_nonneg (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun y => v (gFinal ex hval y)) r.val r.isLt.le (hhEdgeRev ex hval r).1 -
        trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun y => v (gFinal ex hval y)) r.val r.isLt.le (hhEdgeRev ex hval r).2)
      have h14 : (1 / 4 : ℝ) ≤ (1 - q) * (1 - p) := by nlinarith
      have hqp : (1 / 4 : ℝ) * p ≤ (1 - q) * (p * (1 - p)) := by nlinarith
      calc (1 / 4 : ℝ) * (p * (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
              (fun y => v (gFinal ex hval y)) r.val r.isLt.le (hhEdgeRev ex hval r).1 -
            trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
              (fun y => v (gFinal ex hval y)) r.val r.isLt.le (hhEdgeRev ex hval r).2) ^ 2)
          = ((1 / 4 : ℝ) * p) * _ := by ring
        _ ≤ ((1 - q) * (p * (1 - p))) * _ := mul_le_mul_of_nonneg_right hqp hsq
        _ = _ := by ring
    linarith
  -- Sum part 1 (seam term) over all `i : X d l`
  have hpart1 : (∑ i : X d l, ∑ y ∈ ballX d l i (D + 2),
      if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0) ≤
      (2 * (D : ℝ) + 5) ^ d * S_seam := by
    have hrew : (∑ i : X d l, ∑ y ∈ ballX d l i (D + 2),
          if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0) =
        ∑ y : X d l, ((ballX d l y (D + 2)).card : ℝ) *
          (if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0) := by
      simp_rw [ballX, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      have hcomm : (∑ i : X d l, if torusDist d (l + 3) i y ≤ D + 2 then
            if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0 else 0) =
          ∑ i ∈ univ.filter (fun i : X d l => torusDist d (l + 3) y i ≤ D + 2),
            if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0 := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _; rw [torusDist_comm]
      rw [hcomm, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    calc ∑ y : X d l, ((ballX d l y (D + 2)).card : ℝ) *
          (if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0)
        ≤ ∑ y : X d l, (2 * (D : ℝ) + 5) ^ d *
          (if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0) := by
          apply Finset.sum_le_sum; intro y _
          apply mul_le_mul_of_nonneg_right _ (by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
          have hc := card_ballX_le d l y (D + 2)
          have hcast : ((ballX d l y (D + 2)).card : ℝ) ≤ ((2 * (D + 2) + 1 : ℕ) : ℝ) ^ d := by
            exact_mod_cast hc
          have heq : ((2 * (D + 2) + 1 : ℕ) : ℝ) = 2 * (D : ℝ) + 5 := by push_cast; ring
          rwa [heq] at hcast
      _ = (2 * (D : ℝ) + 5) ^ d * S_seam := by
          rw [← Finset.mul_sum]
          congr 1
          dsimp only [S_seam]
          trans (∑ y ∈ expHoles ex 0,
            if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0)
          · symm
            rw [Finset.sum_subset (subset_univ _)]
            intro y _ hy; simp [hy]
          · rw [← Finset.sum_attach (expHoles ex 0)]
            refine Finset.sum_bij (fun x _ => x) (fun _ _ => mem_univ _) (fun _ _ _ _ h => h)
              (fun x _ => ⟨x, mem_attach _ _, rfl⟩) (fun x _ => by simp [x.2])
  -- Sum part 2 (localSteps edge term) over all `i : X d l`
  have hpart2 : (∑ i : X d l, ∑ m ∈ localSteps d l N i (D + 2),
      if ex.revealed m = none then
        p * (physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 -
             physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2) ^ 2
      else 0) ≤ 2 * (2 * (D : ℝ) + 5) ^ d * S_hh := by
    have hrew : (∑ i : X d l, ∑ m ∈ localSteps d l N i (D + 2),
          if ex.revealed m = none then
            p * (physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 -
                 physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2) ^ 2
          else 0) =
        ∑ m : Fin (M_steps d l N),
          ((univ.filter (fun i : X d l => m ∈ localSteps d l N i (D + 2))).card : ℝ) *
          (if ex.revealed m = none then
            p * (physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 -
                 physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2) ^ 2
           else 0) := by
      have h1 : ∀ i : X d l, (∑ m ∈ localSteps d l N i (D + 2),
          if ex.revealed m = none then
            p * (physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 -
                 physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2) ^ 2
          else 0) =
          ∑ m : Fin (M_steps d l N),
            if m ∈ localSteps d l N i (D + 2) then
              (if ex.revealed m = none then
                p * (physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 -
                     physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2) ^ 2
               else 0) else 0 := fun i => by
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext m; simp only [mem_filter, mem_univ, true_and]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    have hsum_hh_eq : (∑ m : Fin (M_steps d l N),
        if ex.revealed m = none then
          p * (physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 -
               physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2) ^ 2
        else 0) = S_hh := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun m hm =>
          let hmem : m ∈ hhSteps ex := (mem_hhSteps_iff ex m).mpr (mem_filter.mp hm).2
          (⟨(hhSteps ex).idxOf m, List.idxOf_lt_length_iff.mpr hmem⟩ : Fin (K_hh ex)).rev)
        (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro m₁ h1 m₂ h2 heq
        have hidx := congrArg Fin.val (Fin.rev_injective heq)
        dsimp only at hidx
        have hm1 : m₁ ∈ hhSteps ex := (mem_hhSteps_iff ex m₁).mpr (mem_filter.mp h1).2
        have hm2 : m₂ ∈ hhSteps ex := (mem_hhSteps_iff ex m₂).mpr (mem_filter.mp h2).2
        rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm1),
          ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm2)]
        congr 1
      · intro r _
        let m := (hhSteps ex)[r.rev.val]'r.rev.isLt
        have hnone : ex.revealed m = none := (mem_hhSteps_iff ex m).mp (List.getElem_mem r.rev.isLt)
        refine ⟨m, mem_filter.mpr ⟨mem_univ _, hnone⟩, ?_⟩
        dsimp only
        have hidx : (hhSteps ex).idxOf m = r.rev.val :=
          List.Nodup.idxOf_getElem (hhSteps_nodup ex) r.rev.val r.rev.isLt
        have hfeq : (⟨(hhSteps ex).idxOf m,
            List.idxOf_lt_length_iff.mpr ((mem_hhSteps_iff ex m).mpr hnone)⟩ : Fin (K_hh ex)) = r.rev :=
          Fin.ext hidx
        rw [hfeq, Fin.rev_rev]
      · intro m hm
        have hnone : ex.revealed m = none := (mem_filter.mp hm).2
        have hmem : m ∈ hhSteps ex := (mem_hhSteps_iff ex m).mpr hnone
        let r₀ : Fin (K_hh ex) := ⟨(hhSteps ex).idxOf m, List.idxOf_lt_length_iff.mpr hmem⟩
        have hr₀_eq : (hhSteps ex)[r₀.val]'r₀.isLt = m := List.getElem_idxOf _
        obtain ⟨hk1, _⟩ := kAfter_step_none ex m.val m.isLt hnone
        have hstep_n := physTrajBwd_step_none ex hval p v m.val m.isLt hnone
        have hboth := (hval.2.2 m).mp hnone
        have huH1 : (stepEdges d l N m).1 ∈ expHoles ex (m.val + 1) := by
          rw [hstep_n.2.1, mem_expHoles_iff]; exact hboth.1
        have hwH1 : (stepEdges d l N m).2 ∈ expHoles ex (m.val + 1) := by
          rw [hstep_n.2.1, mem_expHoles_iff]; exact hboth.2
        have hk_eq : kAfter ex (m.val + 1) = r₀.rev.val := by
          rw [hk1, Fin.val_rev]; dsimp only [r₀]
          have hidx_eq : List.idxOf (⟨m.val, m.isLt⟩ : Fin (M_steps d l N)) (hhSteps ex) =
              List.idxOf m (hhSteps ex) := rfl
          have hr₀_lt : r₀.val < K_hh ex := r₀.isLt
          rw [hidx_eq]; omega
        have he1_eq : (⟨(cumForced ex (m.val + 1))⁻¹ (stepEdges d l N m).1,
            (cumForced_mem_expHoles_iff ex (m.val + 1) _).mp (by simpa using huH1)⟩ : H0 ex) =
            (hhEdgeRev ex hval r₀.rev).1 := by
          apply Subtype.ext; dsimp only [hhEdgeRev, hhEdge]; rw [Fin.rev_rev, hr₀_eq, hstep_n.1]
        have he2_eq : (⟨(cumForced ex (m.val + 1))⁻¹ (stepEdges d l N m).2,
            (cumForced_mem_expHoles_iff ex (m.val + 1) _).mp (by simpa using hwH1)⟩ : H0 ex) =
            (hhEdgeRev ex hval r₀.rev).2 := by
          apply Subtype.ext; dsimp only [hhEdgeRev, hhEdge]; rw [Fin.rev_rev, hr₀_eq, hstep_n.1]
        have htr1 : physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 =
            trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
              r₀.rev.val r₀.rev.isLt.le (hhEdgeRev ex hval r₀.rev).1 := by
          rw [physTrajBwd_eq_trajStep ex hval p v (m.val + 1) _ huH1, he1_eq]
          generalize_proofs hp1; revert hp1; rw [hk_eq]; intro _; rfl
        have htr2 : physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2 =
            trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1) (fun y => v (gFinal ex hval y))
              r₀.rev.val r₀.rev.isLt.le (hhEdgeRev ex hval r₀.rev).2 := by
          rw [physTrajBwd_eq_trajStep ex hval p v (m.val + 1) _ hwH1, he2_eq]
          generalize_proofs hp1; revert hp1; rw [hk_eq]; intro _; rfl
        rw [htr1, htr2]
    calc ∑ m : Fin (M_steps d l N),
          ((univ.filter (fun i : X d l => m ∈ localSteps d l N i (D + 2))).card : ℝ) *
          (if ex.revealed m = none then
            p * (physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 -
                 physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2) ^ 2
           else 0)
        ≤ ∑ m : Fin (M_steps d l N),
          (2 * (2 * (D : ℝ) + 5) ^ d) *
          (if ex.revealed m = none then
            p * (physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 -
                 physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2) ^ 2
           else 0) := by
          apply Finset.sum_le_sum; intro m _
          apply mul_le_mul_of_nonneg_right _ (by split_ifs <;> [exact mul_nonneg hp0 (sq_nonneg _); exact le_rfl])
          have hc := card_centers_localSteps_le d l N m (D + 2)
          have hcast : ((univ.filter (fun i : X d l => m ∈ localSteps d l N i (D + 2))).card : ℝ) ≤
              2 * ((2 * (D + 2) + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hc
          have heq : ((2 * (D + 2) + 1 : ℕ) : ℝ) = 2 * (D : ℝ) + 5 := by push_cast; ring
          rwa [heq] at hcast
      _ = 2 * (2 * (D : ℝ) + 5) ^ d * S_hh := by rw [← Finset.mul_sum, hsum_hh_eq]
  unfold locEnergy
  rw [Finset.sum_add_distrib]
  have hpow_nn : 0 ≤ (2 * (D : ℝ) + 5) ^ d := by positivity
  have h1 := mul_le_mul_of_nonneg_left hS_seam_le hpow_nn
  have h2 := mul_le_mul_of_nonneg_left hS_hh_le (by positivity : 0 ≤ 2 * (2 * (D : ℝ) + 5) ^ d)
  linarith

/-- Key helper: if `ex = extractExposure ∅ ω ξ` and `y₀ ∈ expHoles ex 0`, then `realWalkPos`
stays in `expHoles ex m` for every `m ≤ M_steps`! -/
theorem realWalkPos_mem_expHoles {d l N : ℕ} (ω : SwitchCfg d l N) (ξ : SoftCfg d l)
    {y₀ : X d l} (hy₀ : y₀ ∈ expHoles (extractExposure d l N ∅ ω ξ) 0)
    (m : ℕ) (hm : m ≤ M_steps d l N) :
    realWalkPos d l N ω y₀ m ∈ expHoles (extractExposure d l N ∅ ω ξ) m := by
  let ex := extractExposure d l N ∅ ω ξ
  have hB := (expBlocked_extractExposure_eq d l N ∅ ω ξ m hm).2
  rw [mem_expHoles_iff, hB]
  intro hmem
  rcases mem_image.mp hmem with ⟨z, hzB, heq⟩
  have hzeq : z = y₀ := (partStepPerm d l N (flatCfg d l N ω) m).injective heq
  subst hzeq
  rw [mem_expHoles_iff, expBlocked_zero] at hy₀
  exact hy₀ hzB

/-- Helper: on `ex = extractExposure ∅ ω ξ`, if `ex.revealed m = some b`, then `flatCfg ω m = b`! -/
theorem extractExposure_revealed_eq_flatCfg {d l N : ℕ} (ω : SwitchCfg d l N) (ξ : SoftCfg d l)
    (m : Fin (M_steps d l N)) {b : Bool} (hrev : (extractExposure d l N ∅ ω ξ).revealed m = some b) :
    flatCfg d l N ω m = b := by
  unfold extractExposure at hrev
  dsimp only at hrev
  split_ifs at hrev with h
  exact Option.some.inj hrev

/-- Discrete (Q20) one-period oscillation bound along a real hole path in `(ω, ξ)`. -/
theorem realHolePath_period_diff_le {d l N : ℕ} (ω : SwitchCfg d l N) (ξ : SoftCfg d l)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (v : H0 (extractExposure d l N ∅ ω ξ) → ℝ)
    (i : X d l) (D k_gap J_max : ℕ) (hk_pos : 1 ≤ k_gap) (u : Fin N)
    (hgap : ¬ hasSmallGap d l N i (D + 1) k_gap u ω)
    {y₀ : X d l} (hy₀ : y₀ ∈ expHoles (extractExposure d l N ∅ ω ξ) 0)
    (m_end : ℕ) (hm_end : m_end ≤ M_steps d l N)
    (hball : ∀ m ≤ m_end, realWalkPos d l N ω y₀ m ∈ ballX d l i D)
    (hjumps : realWalkJumps d l N ω y₀ ≤ J_max) :
    let ex := extractExposure d l N ∅ ω ξ
    let hval := extractExposure_valid d l N ∅ ω ξ
    |physTrajBwd ex hval p v 0 y₀ -
      physTrajBwd ex hval p v m_end (realWalkPos d l N ω y₀ m_end)| ≤
      (Real.sqrt (4 * (d : ℝ) * (N : ℝ) * p) +
        (J_max : ℝ) * (1 / Real.sqrt ((k_gap : ℝ) * p) + 2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p))) *
      Real.sqrt (locEnergy ex hval p v i D) := by
  intro ex hval
  let K := K_edge d l
  let w := physTrajBwd ex hval p v
  let E_loc := locEnergy ex hval p v i D
  have hE_nn : 0 ≤ E_loc := locEnergy_nonneg ex hval hp0.le v i D
  -- Step 1: Bound a single unrevealed firing jump `m = sliceStep t₀ j₀` with `y_m ∈ ballX i D`!
  have hjump_bound : ∀ m : Fin (M_steps d l N),
      ex.revealed m = none → flatCfg d l N ω m = true →
      (stepEdges d l N m).1 ∈ ballX d l i D ∨ (stepEdges d l N m).2 ∈ ballX d l i D →
      |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| ≤
        (1 / Real.sqrt ((k_gap : ℝ) * p) + 2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p)) * Real.sqrt E_loc := by
    intro m hnone hfire hinD
    let pr := (revProdEquiv N K).symm m
    let t₀ : Fin N := pr.1.rev
    let j₀ : Fin K := pr.2.rev
    have hm_eq : sliceStep t₀ j₀ = m := by
      apply (revProdEquiv N K).symm.injective
      rw [sliceStep_revProd]; ext <;> simp [t₀, j₀, pr]
    set u1 := (stepEdges d l N m).1
    set u2 := (stepEdges d l N m).2
    have hedge_m : edgePair d l (sliceEdgeEquiv d l j₀) = (u1, u2) := by
      rw [← stepEdges_sliceStep_eq_sliceEdgeEquiv t₀ j₀, hm_eq]
    have hj0_loc : sliceEdgeEquiv d l j₀ ∈ localEdges d l i (D + 1) := by
      apply localEdges_mono d l i (Nat.le_succ D)
      rw [localEdges, mem_filter]
      exact ⟨mem_univ _, by rw [hedge_m]; exact hinD⟩
    have hu12_D1 : u1 ∈ ballX d l i (D + 1) ∧ u2 ∈ ballX d l i (D + 1) := by
      have := endpoint_mem_ballX_succ (d := d) (l := l) (x := i) (D := D) (e := sliceEdgeEquiv d l j₀)
        (by rw [hedge_m]; exact hinD)
      rwa [hedge_m] at this
    -- From `¬ hasSmallGap`: `k_gap ≤ t₀.val`, and NO OTHER local edge in `D + 1` fires within `k_gap` slices!
    have ht0_ge : k_gap ≤ t₀.val := by
      by_contra hlt; push Not at hlt
      exact hgap (Or.inr (Or.inr (Or.inl ⟨t₀, j₀, hj0_loc, by rw [hm_eq]; exact hfire, Or.inl hlt⟩)))
    have hno_other_fire : ∀ (t : Fin N) (j : Fin K),
        sliceEdgeEquiv d l j ∈ localEdges d l i (D + 1) →
        (t, j) ≠ (t₀, j₀) →
        Int.natAbs ((t.val : ℤ) - (t₀.val : ℤ)) ≤ k_gap →
        flatCfg d l N ω (sliceStep t j) = false := by
      intro t j hj_loc hne hdist
      cases hf : flatCfg d l N ω (sliceStep t j) with
      | false => rfl
      | true =>
        exfalso; apply hgap
        exact Or.inr (Or.inr (Or.inr ⟨t, j, t₀, j₀, hne, hj_loc, hj0_loc, hf,
          by rw [hm_eq]; exact hfire, hdist⟩))
    -- Any step `k` in `[(t₀.val - k_gap) * K, m.val)` touching `u1` or `u2` has `flatCfg = false`!
    have hno_fire_touch : ∀ (k : Fin (M_steps d l N)),
        (t₀.val - k_gap) * K ≤ k.val → k.val < m.val →
        ((stepEdges d l N k).1 = u1 ∨ (stepEdges d l N k).2 = u1 ∨
         (stepEdges d l N k).1 = u2 ∨ (stepEdges d l N k).2 = u2) →
        flatCfg d l N ω k = false := by
      intro k hk_ge hk_lt htouch
      let pk := (revProdEquiv N K).symm k
      let tk : Fin N := pk.1.rev
      let jk : Fin K := pk.2.rev
      have hk_eq : sliceStep tk jk = k := by
        apply (revProdEquiv N K).symm.injective
        rw [sliceStep_revProd]; ext <;> simp [tk, jk, pk]
      have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
      have htk_val : tk.val = k.val / K := by
        have hv := congrArg Fin.val hk_eq; dsimp only [sliceStep] at hv
        rw [← hv, Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt jk.isLt, add_zero]
      have ht0_val : t₀.val = m.val / K := by
        have hv := congrArg Fin.val hm_eq; dsimp only [sliceStep] at hv
        rw [← hv, Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt j₀.isLt, add_zero]
      have htk_le : tk.val ≤ t₀.val := by rw [htk_val, ht0_val]; exact Nat.div_le_div_right hk_lt.le
      have htk_ge : t₀.val - k_gap ≤ tk.val := by
        rw [htk_val]; exact (Nat.le_div_iff_mul_le hKpos).mpr hk_ge
      have hdist : Int.natAbs ((tk.val : ℤ) - (t₀.val : ℤ)) ≤ k_gap := by omega
      have hne_pair : (tk, jk) ≠ (t₀, j₀) := by
        intro heq
        have : k = m := by rw [← hk_eq, ← hm_eq]; exact congrArg (fun p => sliceStep p.1 p.2) heq
        omega
      have hjk_loc : sliceEdgeEquiv d l jk ∈ localEdges d l i (D + 1) := by
        rw [localEdges, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [← stepEdges_sliceStep_eq_sliceEdgeEquiv tk jk, hk_eq]
        rcases htouch with h | h | h | h
        · left; rw [h]; exact hu12_D1.1
        · right; rw [h]; exact hu12_D1.1
        · left; rw [h]; exact hu12_D1.2
        · right; rw [h]; exact hu12_D1.2
      rw [← hk_eq]
      exact hno_other_fire tk jk hjk_loc hne_pair hdist
    -- Hence `u1, u2` stay fixed by `forcedStep` and stay in `expHoles` on `[(t₀.val - k_gap) * K, m.val]`!
    have hforced_fix : ∀ (k : Fin (M_steps d l N)),
        (t₀.val - k_gap) * K ≤ k.val → k.val < m.val →
        forcedStep ex k u1 = u1 ∧ forcedStep ex k u2 = u2 := by
      intro k hk_ge hk_lt
      constructor
      · unfold forcedStep
        cases hrev : ex.revealed k with
        | none => rfl
        | some b =>
          cases b with
          | false => rfl
          | true =>
            by_cases ht : (stepEdges d l N k).1 = u1 ∨ (stepEdges d l N k).2 = u1
            · have hf := extractExposure_revealed_eq_flatCfg ω ξ k hrev
              have hf0 := hno_fire_touch k hk_ge hk_lt (ht.imp id (fun h => Or.inl h))
              rw [hf] at hf0; exact absurd hf0.symm Bool.false_ne_true
            · push Not at ht
              exact Equiv.swap_apply_of_ne_of_ne (Ne.symm ht.1) (Ne.symm ht.2)
      · unfold forcedStep
        cases hrev : ex.revealed k with
        | none => rfl
        | some b =>
          cases b with
          | false => rfl
          | true =>
            by_cases ht : (stepEdges d l N k).1 = u2 ∨ (stepEdges d l N k).2 = u2
            · have hf := extractExposure_revealed_eq_flatCfg ω ξ k hrev
              have hf0 := hno_fire_touch k hk_ge hk_lt (Or.inr (Or.inr ht))
              rw [hf] at hf0; exact absurd hf0.symm Bool.false_ne_true
            · push Not at ht
              exact Equiv.swap_apply_of_ne_of_ne (Ne.symm ht.1) (Ne.symm ht.2)
    have hu12_holes : ∀ k : ℕ, (t₀.val - k_gap) * K ≤ k → k ≤ m.val →
        u1 ∈ expHoles ex k ∧ u2 ∈ expHoles ex k := by
      -- Backward induction from `m.val` down to `k`!
      have hboth_m := (hval.2.2 m).mp hnone
      have hm_holes : u1 ∈ expHoles ex m.val ∧ u2 ∈ expHoles ex m.val :=
        ⟨(mem_expHoles_iff _ _ _).mpr hboth_m.1, (mem_expHoles_iff _ _ _).mpr hboth_m.2⟩
      intro k hk_ge hk_le
      have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
      have hst_m : m.val = t₀.val * K + j₀.val := by
        have hv := congrArg Fin.val hm_eq; dsimp only [sliceStep] at hv; exact hv.symm
      have hm_gt_lo : (t₀.val - k_gap) * K < m.val := by
        have h1 : (t₀.val - k_gap + 1) * K ≤ t₀.val * K := Nat.mul_le_mul_right K (by omega)
        have h2 : (t₀.val - k_gap + 1) * K = (t₀.val - k_gap) * K + K := by ring
        omega
      have hdown : ∀ r : ℕ, (t₀.val - k_gap) * K ≤ m.val - r → r ≤ m.val →
          u1 ∈ expHoles ex (m.val - r) ∧ u2 ∈ expHoles ex (m.val - r) := by
        intro r; induction r with
        | zero => intro _ _; simpa using hm_holes
        | succ r' ih =>
          intro hge hr_le
          have hr_lt : m.val - (r' + 1) < m.val := by omega
          have hstep_eq : m.val - (r' + 1) + 1 = m.val - r' := by omega
          have hprev := ih (by omega) (by omega)
          let kf : Fin (M_steps d l N) := ⟨m.val - (r' + 1), lt_trans hr_lt m.isLt⟩
          have hfix := hforced_fix kf hge hr_lt
          have hcum : cumForced ex (m.val - r') = forcedStep ex kf * cumForced ex (m.val - (r' + 1)) := by
            rw [← hstep_eq]; dsimp only [cumForced]; rw [dif_pos kf.isLt]
          constructor
          · have h0 := (cumForced_mem_expHoles_iff ex (m.val - r') ((cumForced ex (m.val - r'))⁻¹ u1)).mp (by simpa using hprev.1)
            have hinv : (cumForced ex (m.val - (r' + 1))) ((cumForced ex (m.val - r'))⁻¹ u1) = u1 := by
              apply (forcedStep ex kf).injective
              rw [hfix.1]; change (forcedStep ex kf * cumForced ex (m.val - (r' + 1))) _ = u1
              rw [← hcum]; simp
            rw [← hinv]; exact (cumForced_mem_expHoles_iff ex (m.val - (r' + 1)) _).mpr h0
          · have h0 := (cumForced_mem_expHoles_iff ex (m.val - r') ((cumForced ex (m.val - r'))⁻¹ u2)).mp (by simpa using hprev.2)
            have hinv : (cumForced ex (m.val - (r' + 1))) ((cumForced ex (m.val - r'))⁻¹ u2) = u2 := by
              apply (forcedStep ex kf).injective
              rw [hfix.2]; change (forcedStep ex kf * cumForced ex (m.val - (r' + 1))) _ = u2
              rw [← hcum]; simp
            rw [← hinv]; exact (cumForced_mem_expHoles_iff ex (m.val - (r' + 1)) _).mpr h0
      have hres := hdown (m.val - k) (by omega) (by omega)
      rwa [Nat.sub_sub_self hk_le] at hres
    -- Variation of `w` at fixed vertex `y ∈ {u1, u2}` over `[a, m.val + 1]` is `≤ √(2 d N p) * √E_loc`!
    have hvar_y : ∀ (y : X d l) (hy12 : y = u1 ∨ y = u2) (a : ℕ),
        (t₀.val - k_gap) * K ≤ a → a ≤ m.val + 1 →
        |w (m.val + 1) y - w a y| ≤ Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p) * Real.sqrt E_loc := by
      intro y hy12 a ha_ge ha_le
      have hy_D1 : y ∈ ballX d l i (D + 1) := by rcases hy12 with rfl | rfl <;> [exact hu12_D1.1; exact hu12_D1.2]
      have hy_D2 : y ∈ ballX d l i (D + 2) := ballX_mono d l i (Nat.le_succ _) hy_D1
      let TouchY : Finset (Fin (M_steps d l N)) :=
        univ.filter (fun k : Fin (M_steps d l N) =>
          ex.revealed k = none ∧ ((stepEdges d l N k).1 = y ∨ (stepEdges d l N k).2 = y))
      have hTouchY_sub : TouchY ⊆ localSteps d l N i (D + 2) := by
        intro k hk
        rw [localSteps, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rcases (mem_filter.mp hk).2.2 with h | h <;> [left; right] <;> rwa [h]
      have hTouchY_card : TouchY.card ≤ 2 * d * N := by
        have hsub_all : TouchY ⊆ univ.filter (fun k : Fin (M_steps d l N) =>
            (stepEdges d l N k).1 = y ∨ (stepEdges d l N k).2 = y) :=
          fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.2⟩
        have hcard_all : (univ.filter (fun k : Fin (M_steps d l N) =>
            (stepEdges d l N k).1 = y ∨ (stepEdges d l N k).2 = y)).card ≤ 2 * d * N := by
          have hbij : (univ.filter (fun k : Fin (M_steps d l N) =>
              (stepEdges d l N k).1 = y ∨ (stepEdges d l N k).2 = y)).card =
              ∑ t : Fin N, (univ.filter (fun j : Fin K =>
                (stepEdges d l N (sliceStep t j)).1 = y ∨ (stepEdges d l N (sliceStep t j)).2 = y)).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij
              (fun k _ =>
                let pr := (revProdEquiv N K).symm k
                (⟨pr.1.rev, pr.2.rev⟩ : Sigma (fun _ : Fin N => Fin K)))
              ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_sigma]
              refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
              have hst : sliceStep ((revProdEquiv N K).symm k).1.rev ((revProdEquiv N K).symm k).2.rev = k := by
                apply (revProdEquiv N K).symm.injective; rw [sliceStep_revProd]; ext <;> simp
              rw [hst]; exact (mem_filter.mp hk).2
            · intro k₁ _ k₂ _ heq
              have h1 : ((revProdEquiv N K).symm k₁).1.rev = ((revProdEquiv N K).symm k₂).1.rev :=
                congrArg Sigma.fst heq
              have h2 : ((revProdEquiv N K).symm k₁).2.rev = ((revProdEquiv N K).symm k₂).2.rev := by
                have := congrArg Sigma.snd heq; simpa using this
              apply (revProdEquiv N K).symm.injective
              exact Prod.ext (Fin.rev_injective h1) (Fin.rev_injective h2)
            · rintro ⟨t, j⟩ ht
              refine ⟨sliceStep t j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (Finset.mem_sigma.mp ht).2).2⟩, ?_⟩
              exact Sigma.ext (by dsimp only; rw [sliceStep_revProd]; simp)
                (heq_of_eq (by dsimp only; rw [sliceStep_revProd]; simp))
          rw [hbij]
          calc ∑ t : Fin N, (univ.filter (fun j : Fin K =>
                  (stepEdges d l N (sliceStep t j)).1 = y ∨ (stepEdges d l N (sliceStep t j)).2 = y)).card
              ≤ ∑ _t : Fin N, (2 * d) := Finset.sum_le_sum fun t _ => card_sliceSteps_incident_le d l N t y
            _ = 2 * d * N := by rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
        exact le_trans (card_le_card hsub_all) hcard_all
      -- Telescope `|w (m.val + 1) y - w a y|` step by step!
      have hstep_y : ∀ (k : Fin (M_steps d l N)),
          (t₀.val - k_gap) * K ≤ k.val → k.val ≤ m.val →
          |w (k.val + 1) y - w k.val y| ≤
            if k ∈ TouchY then p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2| else 0 := by
        intro k hk_ge hk_le
        cases hrev : ex.revealed k with
        | none =>
          have hst := (physTrajBwd_step_none ex hval p v k.val k.isLt hrev).2.2 y
          set a1 := (stepEdges d l N k).1
          set a2 := (stepEdges d l N k).2
          change w k.val y = if y = a1 then (1 - p) * w (k.val + 1) a1 + p * w (k.val + 1) a2
            else if y = a2 then (1 - p) * w (k.val + 1) a2 + p * w (k.val + 1) a1
            else w (k.val + 1) y at hst
          rw [hst]
          by_cases h1 : y = a1
          · have hmem : k ∈ TouchY := mem_filter.mpr ⟨mem_univ _, hrev, Or.inl h1.symm⟩
            rw [if_pos h1, if_pos hmem, h1]
            have hdiff : w (k.val + 1) a1 - ((1 - p) * w (k.val + 1) a1 + p * w (k.val + 1) a2) =
                p * (w (k.val + 1) a1 - w (k.val + 1) a2) := by ring
            rw [hdiff, abs_mul, abs_of_nonneg hp0.le]
          · by_cases h2 : y = a2
            · have hmem : k ∈ TouchY := mem_filter.mpr ⟨mem_univ _, hrev, Or.inr h2.symm⟩
              rw [if_neg h1, if_pos h2, if_pos hmem, h2]
              have hdiff : w (k.val + 1) a2 - ((1 - p) * w (k.val + 1) a2 + p * w (k.val + 1) a1) =
                  -(p * (w (k.val + 1) a1 - w (k.val + 1) a2)) := by ring
              rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hp0.le]
            · rw [if_neg h1, if_neg h2, sub_self, abs_zero]
              split_ifs <;> [exact mul_nonneg hp0.le (abs_nonneg _); exact le_rfl]
        | some b =>
          have hne_none : ex.revealed k ≠ none := by rw [hrev]; simp
          have hk_lt_m : k.val < m.val := by
            rcases eq_or_lt_of_le hk_le with heq | hlt
            · exfalso; have hkm : k = m := Fin.ext heq; rw [hkm, hnone] at hrev; cases hrev
            · exact hlt
          have hyH : y ∈ expHoles ex k.val := by
            have := hu12_holes k.val hk_ge hk_le
            rcases hy12 with rfl | rfl <;> [exact this.1; exact this.2]
          have hfix_y : forcedStep ex k y = y := by
            have := hforced_fix k hk_ge hk_lt_m
            rcases hy12 with rfl | rfl <;> [exact this.1; exact this.2]
          have heq := (physTrajBwd_step_revealed ex hval p v k.val k.isLt hne_none y hyH).2
          rw [hfix_y] at heq
          change w k.val y = w (k.val + 1) y at heq
          rw [heq, sub_self, abs_zero]
          split_ifs <;> [exact mul_nonneg hp0.le (abs_nonneg _); exact le_rfl]
      have htele : |w (m.val + 1) y - w a y| ≤
          ∑ k ∈ TouchY, p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2| := by
        have hind : ∀ s : ℕ, a + s ≤ m.val + 1 →
            |w (a + s) y - w a y| ≤
              ∑ k ∈ univ.filter (fun k : Fin (M_steps d l N) => a ≤ k.val ∧ k.val < a + s),
                if k ∈ TouchY then p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2| else 0 := by
          intro s; induction s with
          | zero =>
            intro _
            simp only [add_zero, sub_self, abs_zero]
            exact Finset.sum_nonneg fun _ _ => by
              split_ifs <;> [exact mul_nonneg hp0.le (abs_nonneg _); exact le_rfl]
          | succ s' ih =>
            intro hs'
            have hk_lt : a + s' < M_steps d l N := lt_of_le_of_lt (by omega) m.isLt
            let k₀ : Fin (M_steps d l N) := ⟨a + s', hk_lt⟩
            have htri : |w (a + (s' + 1)) y - w a y| ≤
                |w (a + s') y - w a y| + |w (a + s' + 1) y - w (a + s') y| := by
              rw [← add_assoc]
              calc |w (a + s' + 1) y - w a y|
                  = |(w (a + s') y - w a y) + (w (a + s' + 1) y - w (a + s') y)| := by congr 1; ring
                _ ≤ _ := abs_add_le _ _
            have hfilt : univ.filter (fun k : Fin (M_steps d l N) => a ≤ k.val ∧ k.val < a + (s' + 1)) =
                insert k₀ (univ.filter (fun k : Fin (M_steps d l N) => a ≤ k.val ∧ k.val < a + s')) := by
              ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, k₀]; omega
            have hnotmem : k₀ ∉ univ.filter (fun k : Fin (M_steps d l N) => a ≤ k.val ∧ k.val < a + s') := by
              simp [k₀]
            have hstep0 := hstep_y k₀ (by dsimp only [k₀]; omega) (by dsimp only [k₀]; omega)
            rw [hfilt, Finset.sum_insert hnotmem, add_comm (if k₀ ∈ TouchY then _ else _)]
            exact le_trans htri (add_le_add (ih (by omega)) hstep0)
        have hfull := hind (m.val + 1 - a) (by omega)
        rw [Nat.add_sub_cancel' ha_le] at hfull
        refine le_trans hfull ?_
        calc ∑ k ∈ univ.filter (fun k : Fin (M_steps d l N) => a ≤ k.val ∧ k.val < m.val + 1),
              (if k ∈ TouchY then p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2| else 0)
            ≤ ∑ k : Fin (M_steps d l N),
              (if k ∈ TouchY then p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2| else 0) :=
              Finset.sum_le_univ_sum_of_nonneg fun k => by split_ifs <;> [exact mul_nonneg hp0.le (abs_nonneg _); exact le_rfl]
          _ = ∑ k ∈ TouchY, p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2| := by
              rw [← Finset.sum_filter]; congr 1; ext k; simp
      -- Apply Cauchy-Schwarz on `TouchY`!
      have hcs := sq_sum_le_card_mul_sum_sq (s := TouchY)
        (f := fun k => p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2|)
      have hsq_le : (∑ k ∈ TouchY, p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2|) ^ 2 ≤
          (2 * (d : ℝ) * (N : ℝ) * p) * E_loc := by
        have hsum_sq_le : ∑ k ∈ TouchY,
            (p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2|) ^ 2 ≤
            p * E_loc := by
          have h1 : ∑ k ∈ TouchY,
              (p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2|) ^ 2 =
              p * ∑ k ∈ TouchY, p * (w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
            rw [mul_pow, sq_abs]; ring
          rw [h1]
          apply mul_le_mul_of_nonneg_left _ hp0.le
          calc ∑ k ∈ TouchY, p * (w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2) ^ 2
              = ∑ k ∈ TouchY, if ex.revealed k = none then
                  p * (w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2) ^ 2 else 0 := by
                apply Finset.sum_congr rfl; intro k hk; rw [if_pos (mem_filter.mp hk).2.1]
            _ ≤ ∑ k ∈ localSteps d l N i (D + 2), if ex.revealed k = none then
                  p * (w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2) ^ 2 else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hTouchY_sub fun _ _ _ => by
                  split_ifs <;> [exact mul_nonneg hp0.le (sq_nonneg _); exact le_rfl]
            _ ≤ E_loc := by
                dsimp only [E_loc, locEnergy]
                have hnn : 0 ≤ ∑ y ∈ ballX d l i (D + 2),
                    if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0 :=
                  Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
                linarith
        calc (∑ k ∈ TouchY, p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2|) ^ 2
            ≤ (TouchY.card : ℝ) * ∑ k ∈ TouchY,
                (p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2|) ^ 2 := hcs
          _ ≤ (2 * (d : ℝ) * (N : ℝ)) * (p * E_loc) := by
              apply mul_le_mul (by exact_mod_cast hTouchY_card) hsum_sq_le
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = (2 * (d : ℝ) * (N : ℝ) * p) * E_loc := by ring
      have hsum_nn : 0 ≤ ∑ k ∈ TouchY, p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2| :=
        Finset.sum_nonneg fun _ _ => mul_nonneg hp0.le (abs_nonneg _)
      calc |w (m.val + 1) y - w a y|
          ≤ ∑ k ∈ TouchY, p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2| := htele
        _ = Real.sqrt ((∑ k ∈ TouchY, p * |w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2|) ^ 2) :=
            (Real.sqrt_sq hsum_nn).symm
        _ ≤ Real.sqrt ((2 * (d : ℝ) * (N : ℝ) * p) * E_loc) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p) * Real.sqrt E_loc := Real.sqrt_mul (by positivity) _
    -- Now average `|w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2|` over `t ∈ [t₀ - k_gap, t₀)`!
    let S_win : Finset (Fin N) := univ.filter (fun t : Fin N => t₀.val - k_gap ≤ t.val ∧ t.val < t₀.val)
    have hS_win_card : S_win.card = k_gap := by
      rw [← Finset.card_range k_gap]
      refine Finset.card_bij (fun t _ => t.val - (t₀.val - k_gap))
        (fun t ht => by have := (mem_filter.mp ht).2; exact mem_range.mpr (by omega))
        (fun t₁ h1 t₂ h2 heq => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2
          exact Fin.ext (by omega))
        (fun r hr => by
          have hr_lt := mem_range.mp hr
          refine ⟨⟨t₀.val - k_gap + r, lt_of_lt_of_le (by omega) t₀.isLt.le⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩)
    have havg_win : ∑ t ∈ S_win, |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2| ≤
        Real.sqrt ((k_gap : ℝ) / p) * Real.sqrt E_loc := by
      have hsq : (∑ t ∈ S_win, |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2|) ^ 2 ≤
          ((k_gap : ℝ) / p) * E_loc := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := S_win)
          (f := fun t => |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2|)
        have hsum_sq : p * ∑ t ∈ S_win, |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2| ^ 2 ≤ E_loc := by
          rw [Finset.mul_sum]
          have hsub_loc : S_win.image (fun t => sliceStep t j₀) ⊆ localSteps d l N i (D + 2) := by
            intro k hk
            rcases mem_image.mp hk with ⟨t, _, rfl⟩
            rw [localSteps, mem_filter]
            refine ⟨mem_univ _, ?_⟩
            rw [stepEdges_sliceStep_eq_sliceEdgeEquiv, hedge_m]
            exact Or.inl (ballX_mono d l i (Nat.le_succ _) hu12_D1.1)
          have hnone_win : ∀ t ∈ S_win, ex.revealed (sliceStep t j₀) = none := by
            intro t ht
            have ht_spec := (mem_filter.mp ht).2
            have hm_ge : (t₀.val - k_gap) * K ≤ (sliceStep t j₀).val := by
              change (t₀.val - k_gap) * K ≤ t.val * K + j₀.val
              have := Nat.mul_le_mul_right K ht_spec.1; omega
            have hm_le : (sliceStep t j₀).val ≤ m.val := by
              have hvm : m.val = t₀.val * K + j₀.val := by
                have hv := congrArg Fin.val hm_eq; dsimp only [sliceStep] at hv; exact hv.symm
              change t.val * K + j₀.val ≤ m.val
              have h1 : (t.val + 1) * K ≤ t₀.val * K := Nat.mul_le_mul_right K ht_spec.2
              have hlt : j₀.val < K := j₀.isLt
              have h2 : (t.val + 1) * K = t.val * K + K := by ring
              omega
            have hh := hu12_holes (sliceStep t j₀).val hm_ge hm_le
            rw [hval.2.2 (sliceStep t j₀), stepEdges_sliceStep_eq_sliceEdgeEquiv, hedge_m]
            exact ⟨(mem_expHoles_iff _ _ _).mp hh.1, (mem_expHoles_iff _ _ _).mp hh.2⟩
          calc ∑ t ∈ S_win, p * |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2| ^ 2
              = ∑ k ∈ S_win.image (fun t => sliceStep t j₀),
                  if ex.revealed k = none then
                    p * (w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2) ^ 2
                  else 0 := by
                symm
                rw [Finset.sum_image (g := fun t : Fin N => sliceStep t j₀)
                  (fun t₁ _ t₂ _ heq => congrArg Prod.fst (sliceStep_injective (a₁ := (t₁, j₀)) (a₂ := (t₂, j₀)) heq))]
                apply Finset.sum_congr rfl; intro t ht
                rw [if_pos (hnone_win t ht), stepEdges_sliceStep_eq_sliceEdgeEquiv, hedge_m, sq_abs]
            _ ≤ ∑ k ∈ localSteps d l N i (D + 2),
                  if ex.revealed k = none then
                    p * (w (k.val + 1) (stepEdges d l N k).1 - w (k.val + 1) (stepEdges d l N k).2) ^ 2
                  else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_loc fun _ _ _ => by
                  split_ifs <;> [exact mul_nonneg hp0.le (sq_nonneg _); exact le_rfl]
            _ ≤ E_loc := by
                dsimp only [E_loc, locEnergy]
                have hnn : 0 ≤ ∑ y ∈ ballX d l i (D + 2),
                    if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0 :=
                  Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
                linarith
        have hdiv : ∑ t ∈ S_win, |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2| ^ 2 ≤ E_loc / p := by
          rw [le_div_iff₀ hp0]; linarith
        calc (∑ t ∈ S_win, |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2|) ^ 2
            ≤ (S_win.card : ℝ) * ∑ t ∈ S_win, |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2| ^ 2 := hcs
          _ ≤ (k_gap : ℝ) * (E_loc / p) := by
              rw [hS_win_card]; exact mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = ((k_gap : ℝ) / p) * E_loc := by ring
      have hnn : 0 ≤ ∑ t ∈ S_win, |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [← Real.sqrt_sq hnn]
      exact le_trans (Real.sqrt_le_sqrt hsq) (le_of_eq (Real.sqrt_mul (by positivity) _))
    -- Combine triangle inequality over `t ∈ S_win` and divide by `k_gap`!
    have hk_posR : (0 : ℝ) < (k_gap : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_tri : (k_gap : ℝ) * |w (m.val + 1) u1 - w (m.val + 1) u2| ≤
        (Real.sqrt ((k_gap : ℝ) / p) + (k_gap : ℝ) * (2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p))) * Real.sqrt E_loc := by
      have hper_t : ∀ t ∈ S_win, |w (m.val + 1) u1 - w (m.val + 1) u2| ≤
          |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2| +
          2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p) * Real.sqrt E_loc := by
        intro t ht
        have ht_spec := (mem_filter.mp ht).2
        have ha_ge : (t₀.val - k_gap) * K ≤ (sliceStep t j₀).val + 1 := by
          change (t₀.val - k_gap) * K ≤ t.val * K + j₀.val + 1
          have := Nat.mul_le_mul_right K ht_spec.1; omega
        have ha_le : (sliceStep t j₀).val + 1 ≤ m.val + 1 := by
          have hvm : m.val = t₀.val * K + j₀.val := by
            have hv := congrArg Fin.val hm_eq; dsimp only [sliceStep] at hv; exact hv.symm
          change t.val * K + j₀.val + 1 ≤ m.val + 1
          have h1 : (t.val + 1) * K ≤ t₀.val * K := Nat.mul_le_mul_right K ht_spec.2
          have hlt : j₀.val < K := j₀.isLt
          have h2 : (t.val + 1) * K = t.val * K + K := by ring
          omega
        have hv1 := hvar_y u1 (Or.inl rfl) ((sliceStep t j₀).val + 1) ha_ge ha_le
        have hv2 := hvar_y u2 (Or.inr rfl) ((sliceStep t j₀).val + 1) ha_ge ha_le
        have htri : |w (m.val + 1) u1 - w (m.val + 1) u2| ≤
            |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2| +
            |w (m.val + 1) u1 - w ((sliceStep t j₀).val + 1) u1| +
            |w (m.val + 1) u2 - w ((sliceStep t j₀).val + 1) u2| := by
          have hid : w (m.val + 1) u1 - w (m.val + 1) u2 =
              (w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2) +
              (w (m.val + 1) u1 - w ((sliceStep t j₀).val + 1) u1) -
              (w (m.val + 1) u2 - w ((sliceStep t j₀).val + 1) u2) := by ring
          rw [hid]
          exact le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
        linarith
      calc (k_gap : ℝ) * |w (m.val + 1) u1 - w (m.val + 1) u2|
          = ∑ _t ∈ S_win, |w (m.val + 1) u1 - w (m.val + 1) u2| := by
            rw [Finset.sum_const, hS_win_card, nsmul_eq_mul]
        _ ≤ ∑ t ∈ S_win, (|w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2| +
              2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p) * Real.sqrt E_loc) :=
            Finset.sum_le_sum hper_t
        _ = (∑ t ∈ S_win, |w ((sliceStep t j₀).val + 1) u1 - w ((sliceStep t j₀).val + 1) u2|) +
            (k_gap : ℝ) * (2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p) * Real.sqrt E_loc) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hS_win_card, nsmul_eq_mul]
        _ ≤ _ := by linarith
    have hdiv_k := (le_div_iff₀' hk_posR).mpr hsum_tri
    refine le_trans hdiv_k (le_of_eq ?_)
    have hsq_eq : Real.sqrt ((k_gap : ℝ) / p) / (k_gap : ℝ) = 1 / Real.sqrt ((k_gap : ℝ) * p) := by
      have hs1 : Real.sqrt (k_gap : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_posR).ne'
      have hs2 : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
      rw [Real.sqrt_div hk_posR.le p, Real.sqrt_mul hk_posR.le p,
        div_div, div_eq_div_iff (mul_ne_zero hs2 hk_posR.ne') (mul_ne_zero hs1 hs2)]
      have hsqk : Real.sqrt (k_gap : ℝ) * Real.sqrt (k_gap : ℝ) = (k_gap : ℝ) := Real.mul_self_sqrt hk_posR.le
      calc Real.sqrt (k_gap : ℝ) * (Real.sqrt (k_gap : ℝ) * Real.sqrt p)
          = (Real.sqrt (k_gap : ℝ) * Real.sqrt (k_gap : ℝ)) * Real.sqrt p := by ring
        _ = (k_gap : ℝ) * Real.sqrt p := by rw [hsqk]
        _ = 1 * (Real.sqrt p * (k_gap : ℝ)) := by ring
    rw [mul_div_right_comm, add_div, hsq_eq, mul_div_cancel_left₀ _ hk_posR.ne']
  -- Step 2: Partition `[0, m_end)` into unrevealed non-firing touching steps and unrevealed firing jumps!
  let StaySet : Finset (Fin (M_steps d l N)) :=
    univ.filter (fun m : Fin (M_steps d l N) =>
      m.val < m_end ∧ ex.revealed m = none ∧ flatCfg d l N ω m = false ∧
      (realWalkPos d l N ω y₀ m.val = (stepEdges d l N m).1 ∨
       realWalkPos d l N ω y₀ m.val = (stepEdges d l N m).2))
  let JumpSet : Finset (Fin (M_steps d l N)) :=
    univ.filter (fun m : Fin (M_steps d l N) =>
      m.val < m_end ∧ ex.revealed m = none ∧ flatCfg d l N ω m = true ∧
      (realWalkPos d l N ω y₀ m.val = (stepEdges d l N m).1 ∨
       realWalkPos d l N ω y₀ m.val = (stepEdges d l N m).2))
  have hStay_sub_loc : StaySet ⊆ localSteps d l N i (D + 2) := by
    intro m hm
    have hsp := (mem_filter.mp hm).2
    have hinD : realWalkPos d l N ω y₀ m.val ∈ ballX d l i D := hball m.val hsp.1.le
    rw [localSteps, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases hsp.2.2.2 with h | h <;> [left; right] <;> rw [← h] <;> exact ballX_mono d l i (by omega) hinD
  -- Bound `StaySet.card ≤ 4 * d * N`: in each slice `t`, at most 1 local edge fires (`¬ hasSmallGap`),
  -- so `realWalkPos` visits at most 2 distinct vertices in slice `t`, touching at most `4 * d` edges!
  have hStay_card : StaySet.card ≤ 4 * d * N := by
    have hper_slice : ∀ t : Fin N,
        (univ.filter (fun j : Fin K => sliceStep t j ∈ StaySet)).card ≤ 4 * d := by
      intro t
      let S_t := univ.filter (fun j : Fin K => sliceStep t j ∈ StaySet)
      by_cases hne : S_t.Nonempty
      · -- At most 1 firing step in slice `t` touching `realWalkPos`!
        let j_min := S_t.min' hne
        let y_a := realWalkPos d l N ω y₀ (sliceStep t j_min).val
        -- Either no local edge fires in slice `t` (so `y` stays at `y_a`), or a unique local edge fires
        -- at `j_fire` (giving at most 1 new vertex `y_b` after `j_fire`)!
        have h_at_most_two : ∃ y_b : X d l, ∀ j ∈ S_t,
            realWalkPos d l N ω y₀ (sliceStep t j).val = y_a ∨
            realWalkPos d l N ω y₀ (sliceStep t j).val = y_b := by
          let F_t := univ.filter (fun j : Fin K =>
            (sliceStep t j).val < m_end ∧
            sliceEdgeEquiv d l j ∈ localEdges d l i (D + 1) ∧
            flatCfg d l N ω (sliceStep t j) = true)
          have hF_le1 : F_t.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro j₁ h1 j₂ h2
            by_contra hne_j
            have hsp1 := (mem_filter.mp h1).2
            have hsp2 := (mem_filter.mp h2).2
            exact hgap (Or.inr (Or.inr (Or.inr ⟨t, j₁, t, j₂, fun h => hne_j (congrArg Prod.snd h),
              hsp1.2.1, hsp2.2.1, hsp1.2.2, hsp2.2.2, by simp⟩)))
          by_cases hFe : F_t.Nonempty
          · rcases hFe with ⟨jf, hjf⟩
            have huniq : ∀ j ∈ F_t, j = jf := fun j hj => Finset.card_le_one.mp hF_le1 j hj jf hjf
            refine ⟨realWalkPos d l N ω y₀ ((sliceStep t jf).val + 1), fun j hj => ?_⟩
            have hj_ge : j_min ≤ j := Finset.min'_le S_t j hj
            have hj_lt_m : (sliceStep t j).val < m_end := (mem_filter.mp (mem_filter.mp hj).2).2.1
            have hno_fire_other : ∀ k : Fin (M_steps d l N),
                (sliceStep t j_min).val ≤ k.val → k.val < (sliceStep t j).val →
                k ≠ sliceStep t jf → k ∉ realWalkJumpSteps d l N ω y₀ := by
              intro k hk1 hk2 hne_f hkJ
              have hk_lt_end : k.val < m_end := lt_trans hk2 hj_lt_m
              have hk_inD : realWalkPos d l N ω y₀ k.val ∈ ballX d l i D := hball k.val hk_lt_end.le
              have hk_spec := (mem_filter.mp hkJ).2
              have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
              have hdiv_eq : k.val / K = t.val := by
                have h1 : t.val * K ≤ k.val := le_trans (Nat.le_add_right _ _) hk1
                have h2 : k.val < (t.val + 1) * K := by
                  have hlt_j : j.val < K := j.isLt
                  have hk2' : k.val < t.val * K + j.val := hk2
                  have hmul : (t.val + 1) * K = t.val * K + K := by ring
                  omega
                have hge_d : t.val ≤ k.val / K := (Nat.le_div_iff_mul_le hKpos).mpr h1
                have hlt_d : k.val / K < t.val + 1 := (Nat.div_lt_iff_lt_mul hKpos).mpr h2
                omega
              let jk : Fin K := ⟨k.val % K, Nat.mod_lt _ hKpos⟩
              have hk_eq : sliceStep t jk = k := by
                apply Fin.ext; dsimp only [sliceStep, jk]
                rw [← hdiv_eq, Nat.mul_comm, Nat.div_add_mod]
              have hjk_loc : sliceEdgeEquiv d l jk ∈ localEdges d l i (D + 1) := by
                apply localEdges_mono d l i (Nat.le_succ D)
                rw [localEdges, mem_filter]
                refine ⟨mem_univ _, ?_⟩
                rw [← stepEdges_sliceStep_eq_sliceEdgeEquiv t jk, hk_eq]
                rcases hk_spec.2 with h | h <;> [left; right] <;> rwa [← h]
              have hjk_inF : jk ∈ F_t := mem_filter.mpr ⟨mem_univ _, by rw [hk_eq]; exact hk_lt_end,
                hjk_loc, by rw [hk_eq]; exact hk_spec.1⟩
              exact hne_f (by rw [← hk_eq, huniq jk hjk_inF])
            by_cases hbefore : j.val ≤ jf.val
            · left
              apply realWalkPos_const_between_jumps d l N ω y₀
                (by dsimp only [sliceStep]; exact Nat.add_le_add_left hj_ge _) (sliceStep t j).isLt.le
              intro k hk1 hk2
              apply hno_fire_other k hk1 hk2
              intro heq; have hv := congrArg Fin.val heq; dsimp only [sliceStep] at hv hk2; omega
            · push Not at hbefore
              by_cases hmin_after : jf.val < j_min.val
              · left
                apply realWalkPos_const_between_jumps d l N ω y₀
                  (by dsimp only [sliceStep]; exact Nat.add_le_add_left hj_ge _) (sliceStep t j).isLt.le
                intro k hk1 hk2
                apply hno_fire_other k hk1 hk2
                intro heq; have hv := congrArg Fin.val heq; dsimp only [sliceStep] at hv hk1; omega
              · right
                apply realWalkPos_const_between_jumps d l N ω y₀
                  (by dsimp only [sliceStep]; omega) (sliceStep t j).isLt.le
                intro k hk1 hk2
                apply hno_fire_other k (by dsimp only [sliceStep] at hk1 ⊢; omega) hk2
                intro heq; have hv := congrArg Fin.val heq; dsimp only [sliceStep] at hv hk1; omega
          · refine ⟨y_a, fun j hj => Or.inl ?_⟩
            have hj_ge : j_min ≤ j := Finset.min'_le S_t j hj
            have hj_lt_m : (sliceStep t j).val < m_end := (mem_filter.mp (mem_filter.mp hj).2).2.1
            apply realWalkPos_const_between_jumps d l N ω y₀
              (by dsimp only [sliceStep]; exact Nat.add_le_add_left hj_ge _) (sliceStep t j).isLt.le
            intro k hk1 hk2 hkJ
            have hk_lt_end : k.val < m_end := lt_trans hk2 hj_lt_m
            have hk_inD : realWalkPos d l N ω y₀ k.val ∈ ballX d l i D := hball k.val hk_lt_end.le
            have hk_spec := (mem_filter.mp hkJ).2
            have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
            have hdiv_eq : k.val / K = t.val := by
              have h1 : t.val * K ≤ k.val := le_trans (Nat.le_add_right _ _) hk1
              have h2 : k.val < (t.val + 1) * K := by
                have hlt_j : j.val < K := j.isLt
                have hk2' : k.val < t.val * K + j.val := hk2
                have hmul : (t.val + 1) * K = t.val * K + K := by ring
                omega
              have hge_d : t.val ≤ k.val / K := (Nat.le_div_iff_mul_le hKpos).mpr h1
              have hlt_d : k.val / K < t.val + 1 := (Nat.div_lt_iff_lt_mul hKpos).mpr h2
              omega
            let jk : Fin K := ⟨k.val % K, Nat.mod_lt _ hKpos⟩
            have hk_eq : sliceStep t jk = k := by
              apply Fin.ext; dsimp only [sliceStep, jk]; rw [← hdiv_eq, Nat.mul_comm, Nat.div_add_mod]
            have hjk_loc : sliceEdgeEquiv d l jk ∈ localEdges d l i (D + 1) := by
              apply localEdges_mono d l i (Nat.le_succ D)
              rw [localEdges, mem_filter]
              refine ⟨mem_univ _, ?_⟩
              rw [← stepEdges_sliceStep_eq_sliceEdgeEquiv t jk, hk_eq]
              rcases hk_spec.2 with h | h <;> [left; right] <;> rwa [← h]
            exact hFe ⟨jk, mem_filter.mpr ⟨mem_univ _, by rw [hk_eq]; exact hk_lt_end,
              hjk_loc, by rw [hk_eq]; exact hk_spec.1⟩⟩
        rcases h_at_most_two with ⟨y_b, hy_ab⟩
        have hsub : S_t ⊆
            (univ.filter (fun j : Fin K => (stepEdges d l N (sliceStep t j)).1 = y_a ∨ (stepEdges d l N (sliceStep t j)).2 = y_a)) ∪
            (univ.filter (fun j : Fin K => (stepEdges d l N (sliceStep t j)).1 = y_b ∨ (stepEdges d l N (sliceStep t j)).2 = y_b)) := by
          intro j hj
          have htouch := (mem_filter.mp (mem_filter.mp hj).2).2.2.2.2
          rcases hy_ab j hj with h | h
          · rw [h] at htouch; exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, htouch.imp Eq.symm Eq.symm⟩)
          · rw [h] at htouch; exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, htouch.imp Eq.symm Eq.symm⟩)
        calc S_t.card
            ≤ _ := card_le_card hsub
          _ ≤ _ + _ := card_union_le _ _
          _ ≤ 2 * d + 2 * d := add_le_add (card_sliceSteps_incident_le d l N t y_a) (card_sliceSteps_incident_le d l N t y_b)
          _ = 4 * d := by ring
      · change S_t.card ≤ 4 * d
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
    have hbij : StaySet.card = ∑ t : Fin N, (univ.filter (fun j : Fin K => sliceStep t j ∈ StaySet)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun k _ =>
          let pr := (revProdEquiv N K).symm k
          (⟨pr.1.rev, pr.2.rev⟩ : Sigma (fun _ : Fin N => Fin K)))
        ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_sigma]
        refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have hst : sliceStep ((revProdEquiv N K).symm k).1.rev ((revProdEquiv N K).symm k).2.rev = k := by
          apply (revProdEquiv N K).symm.injective; rw [sliceStep_revProd]; ext <;> simp
        rw [hst]; exact hk
      · intro k₁ _ k₂ _ heq
        have h1 : ((revProdEquiv N K).symm k₁).1.rev = ((revProdEquiv N K).symm k₂).1.rev := congrArg Sigma.fst heq
        have h2 : ((revProdEquiv N K).symm k₁).2.rev = ((revProdEquiv N K).symm k₂).2.rev := by
          have := congrArg Sigma.snd heq; simpa using this
        apply (revProdEquiv N K).symm.injective; exact Prod.ext (Fin.rev_injective h1) (Fin.rev_injective h2)
      · rintro ⟨t, j⟩ ht
        exact ⟨sliceStep t j, (mem_filter.mp (Finset.mem_sigma.mp ht).2).2,
          Sigma.ext (by dsimp only; rw [sliceStep_revProd]; simp)
            (heq_of_eq (by dsimp only; rw [sliceStep_revProd]; simp))⟩
    rw [hbij]
    calc ∑ t : Fin N, (univ.filter (fun j : Fin K => sliceStep t j ∈ StaySet)).card
        ≤ ∑ _t : Fin N, (4 * d) := Finset.sum_le_sum fun t _ => hper_slice t
      _ = 4 * d * N := by rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hJump_card : JumpSet.card ≤ J_max := by
    have hsub : JumpSet ⊆ realWalkJumpSteps d l N ω y₀ := fun m hm => by
      have hsp := (mem_filter.mp hm).2
      exact mem_filter.mpr ⟨mem_univ _, hsp.2.2.1, hsp.2.2.2⟩
    exact le_trans (card_le_card hsub) hjumps
  -- Step 3: Telescope `|w 0 y₀ - w m_end y_{m_end}|` along `m = 0 .. m_end - 1`!
  have hstep_walk : ∀ (m : Fin (M_steps d l N)), m.val < m_end →
      |w m.val (realWalkPos d l N ω y₀ m.val) - w (m.val + 1) (realWalkPos d l N ω y₀ (m.val + 1))| ≤
        (if m ∈ StaySet then p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| else 0) +
        (if m ∈ JumpSet then |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| else 0) := by
    intro m hm_lt
    have hnn_stay : 0 ≤ (if m ∈ StaySet then p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| else 0) := by
      split_ifs <;> [exact mul_nonneg hp0.le (abs_nonneg _); exact le_rfl]
    have hnn_jump : 0 ≤ (if m ∈ JumpSet then |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| else 0) := by
      split_ifs <;> [exact abs_nonneg _; exact le_rfl]
    cases hrev : ex.revealed m with
    | some b =>
      have hne_none : ex.revealed m ≠ none := by rw [hrev]; simp
      have hfb := extractExposure_revealed_eq_flatCfg ω ξ m hrev
      have hyH : realWalkPos d l N ω y₀ m.val ∈ expHoles ex m.val :=
        realWalkPos_mem_expHoles ω ξ hy₀ m.val m.isLt.le
      have hst_w := (physTrajBwd_step_revealed ex hval p v m.val m.isLt hne_none _ hyH).2
      have hst_y := realWalkPos_step d l N ω y₀ m.val m.isLt
      have hfs_eq : realWalkPos d l N ω y₀ (m.val + 1) = forcedStep ex m (realWalkPos d l N ω y₀ m.val) := by
        rw [hst_y, hfb]; unfold forcedStep; rw [hrev]; cases b <;> simp
      rw [hfs_eq]
      dsimp only [w]
      rw [hst_w, sub_self, abs_zero]
      linarith
    | none =>
      have hst_w := (physTrajBwd_step_none ex hval p v m.val m.isLt hrev).2.2 (realWalkPos d l N ω y₀ m.val)
      have hst_y := realWalkPos_step d l N ω y₀ m.val m.isLt
      set a1 := (stepEdges d l N m).1
      set a2 := (stepEdges d l N m).2
      set ym := realWalkPos d l N ω y₀ m.val
      change w m.val ym = if ym = a1 then (1 - p) * w (m.val + 1) a1 + p * w (m.val + 1) a2
        else if ym = a2 then (1 - p) * w (m.val + 1) a2 + p * w (m.val + 1) a1
        else w (m.val + 1) ym at hst_w
      cases hf : flatCfg d l N ω m with
      | false =>
        rw [hf, if_neg Bool.false_ne_true] at hst_y
        rw [hst_y, hst_w]
        by_cases h1 : ym = a1
        · have hmem : m ∈ StaySet := mem_filter.mpr ⟨mem_univ _, hm_lt, hrev, hf, Or.inl h1⟩
          rw [if_pos h1, if_pos hmem, h1]
          have hd : (1 - p) * w (m.val + 1) a1 + p * w (m.val + 1) a2 - w (m.val + 1) a1 =
              -(p * (w (m.val + 1) a1 - w (m.val + 1) a2)) := by ring
          rw [hd, abs_neg, abs_mul, abs_of_nonneg hp0.le]; linarith
        · by_cases h2 : ym = a2
          · have hmem : m ∈ StaySet := mem_filter.mpr ⟨mem_univ _, hm_lt, hrev, hf, Or.inr h2⟩
            rw [if_neg h1, if_pos h2, if_pos hmem, h2]
            have hd : (1 - p) * w (m.val + 1) a2 + p * w (m.val + 1) a1 - w (m.val + 1) a2 =
                p * (w (m.val + 1) a1 - w (m.val + 1) a2) := by ring
            rw [hd, abs_mul, abs_of_nonneg hp0.le]; linarith
          · rw [if_neg h1, if_neg h2, sub_self, abs_zero]; linarith
      | true =>
        rw [hf, if_pos rfl] at hst_y
        rw [hst_y, hst_w]
        by_cases h1 : ym = a1
        · have hmem : m ∈ JumpSet := mem_filter.mpr ⟨mem_univ _, hm_lt, hrev, hf, Or.inl h1⟩
          rw [if_pos h1, if_pos hmem, h1, Equiv.swap_apply_left]
          have hd : (1 - p) * w (m.val + 1) a1 + p * w (m.val + 1) a2 - w (m.val + 1) a2 =
              (1 - p) * (w (m.val + 1) a1 - w (m.val + 1) a2) := by ring
          rw [hd, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
          have hle1 : (1 - p) * |w (m.val + 1) a1 - w (m.val + 1) a2| ≤ |w (m.val + 1) a1 - w (m.val + 1) a2| :=
            mul_le_of_le_one_left (abs_nonneg _) (by linarith)
          linarith
        · by_cases h2 : ym = a2
          · have hmem : m ∈ JumpSet := mem_filter.mpr ⟨mem_univ _, hm_lt, hrev, hf, Or.inr h2⟩
            rw [if_neg h1, if_pos h2, if_pos hmem, h2, Equiv.swap_apply_right]
            have hd : (1 - p) * w (m.val + 1) a2 + p * w (m.val + 1) a1 - w (m.val + 1) a1 =
                -((1 - p) * (w (m.val + 1) a1 - w (m.val + 1) a2)) := by ring
            rw [hd, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
            have hle1 : (1 - p) * |w (m.val + 1) a1 - w (m.val + 1) a2| ≤ |w (m.val + 1) a1 - w (m.val + 1) a2| :=
              mul_le_of_le_one_left (abs_nonneg _) (by linarith)
            linarith
          · rw [if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne h1 h2, sub_self, abs_zero]; linarith
  have htele_walk : |w 0 y₀ - w m_end (realWalkPos d l N ω y₀ m_end)| ≤
      (∑ m ∈ StaySet, p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2|) +
      (∑ m ∈ JumpSet, |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2|) := by
    have hind : ∀ s : ℕ, s ≤ m_end →
        |w 0 y₀ - w s (realWalkPos d l N ω y₀ s)| ≤
          ∑ m ∈ univ.filter (fun m : Fin (M_steps d l N) => m.val < s),
            ((if m ∈ StaySet then p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| else 0) +
             (if m ∈ JumpSet then |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| else 0)) := by
      intro s; induction s with
      | zero => intro _; simp [realWalkPos_zero]
      | succ s' ih =>
        intro hs'
        have hm_lt : s' < M_steps d l N := lt_of_lt_of_le (by omega) hm_end
        let m₀ : Fin (M_steps d l N) := ⟨s', hm_lt⟩
        have htri : |w 0 y₀ - w (s' + 1) (realWalkPos d l N ω y₀ (s' + 1))| ≤
            |w 0 y₀ - w s' (realWalkPos d l N ω y₀ s')| +
            |w s' (realWalkPos d l N ω y₀ s') - w (s' + 1) (realWalkPos d l N ω y₀ (s' + 1))| := by
          calc |w 0 y₀ - w (s' + 1) (realWalkPos d l N ω y₀ (s' + 1))|
              = |(w 0 y₀ - w s' (realWalkPos d l N ω y₀ s')) +
                 (w s' (realWalkPos d l N ω y₀ s') - w (s' + 1) (realWalkPos d l N ω y₀ (s' + 1)))| := by
                congr 1; ring
            _ ≤ _ := abs_add_le _ _
        have hfilt : univ.filter (fun m : Fin (M_steps d l N) => m.val < s' + 1) =
            insert m₀ (univ.filter (fun m : Fin (M_steps d l N) => m.val < s')) := by
          ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, m₀]; omega
        have hnotmem : m₀ ∉ univ.filter (fun m : Fin (M_steps d l N) => m.val < s') := by simp [m₀]
        rw [hfilt, Finset.sum_insert hnotmem, add_comm ((if m₀ ∈ StaySet then _ else _) + (if m₀ ∈ JumpSet then _ else _))]
        exact le_trans htri (add_le_add (ih (by omega)) (hstep_walk m₀ (by dsimp only [m₀]; omega)))
    refine le_trans (hind m_end le_rfl) ?_
    rw [Finset.sum_add_distrib]
    apply add_le_add
    · calc ∑ m ∈ univ.filter (fun m : Fin (M_steps d l N) => m.val < m_end),
            (if m ∈ StaySet then p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| else 0)
          ≤ ∑ m : Fin (M_steps d l N),
            (if m ∈ StaySet then p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> [exact mul_nonneg hp0.le (abs_nonneg _); exact le_rfl]
        _ = ∑ m ∈ StaySet, p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext m; simp
    · calc ∑ m ∈ univ.filter (fun m : Fin (M_steps d l N) => m.val < m_end),
            (if m ∈ JumpSet then |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| else 0)
          ≤ ∑ m : Fin (M_steps d l N),
            (if m ∈ JumpSet then |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> [exact abs_nonneg _; exact le_rfl]
        _ = ∑ m ∈ JumpSet, |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext m; simp
  -- Step 4: Bound StaySet sum by `√(4 d N p) * √E_loc` and JumpSet sum by `J_max * (...) * √E_loc`!
  have hStay_sum : ∑ m ∈ StaySet, p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| ≤
      Real.sqrt (4 * (d : ℝ) * (N : ℝ) * p) * Real.sqrt E_loc := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := StaySet)
      (f := fun m => p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2|)
    have hsum_sq : ∑ m ∈ StaySet,
        (p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2|) ^ 2 ≤ p * E_loc := by
      have h1 : ∑ m ∈ StaySet,
          (p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2|) ^ 2 =
          p * ∑ m ∈ StaySet, p * (w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; rw [mul_pow, sq_abs]; ring
      rw [h1]; apply mul_le_mul_of_nonneg_left _ hp0.le
      calc ∑ m ∈ StaySet, p * (w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2) ^ 2
          = ∑ m ∈ StaySet, if ex.revealed m = none then
              p * (w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2) ^ 2 else 0 := by
            apply Finset.sum_congr rfl; intro m hm; rw [if_pos (mem_filter.mp hm).2.2.1]
        _ ≤ ∑ m ∈ localSteps d l N i (D + 2), if ex.revealed m = none then
              p * (w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2) ^ 2 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hStay_sub_loc fun _ _ _ => by
              split_ifs <;> [exact mul_nonneg hp0.le (sq_nonneg _); exact le_rfl]
        _ ≤ E_loc := by
            dsimp only [E_loc, locEnergy]
            have hnn : 0 ≤ ∑ y ∈ ballX d l i (D + 2),
                if hy : y ∈ expHoles ex 0 then (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 else 0 :=
              Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
            linarith
    have hsq_le : (∑ m ∈ StaySet, p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2|) ^ 2 ≤
        (4 * (d : ℝ) * (N : ℝ) * p) * E_loc := by
      calc (∑ m ∈ StaySet, _) ^ 2
          ≤ (StaySet.card : ℝ) * ∑ m ∈ StaySet, _ := hcs
        _ ≤ (4 * (d : ℝ) * (N : ℝ)) * (p * E_loc) :=
            mul_le_mul (by exact_mod_cast hStay_card) hsum_sq
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (4 * (d : ℝ) * (N : ℝ) * p) * E_loc := by ring
    have hnn : 0 ≤ ∑ m ∈ StaySet, p * |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg hp0.le (abs_nonneg _)
    rw [← Real.sqrt_sq hnn]
    exact le_trans (Real.sqrt_le_sqrt hsq_le) (le_of_eq (Real.sqrt_mul (by positivity) _))
  have hJump_sum : ∑ m ∈ JumpSet, |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2| ≤
      (J_max : ℝ) * (1 / Real.sqrt ((k_gap : ℝ) * p) + 2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p)) * Real.sqrt E_loc := by
    calc ∑ m ∈ JumpSet, |w (m.val + 1) (stepEdges d l N m).1 - w (m.val + 1) (stepEdges d l N m).2|
        ≤ ∑ _m ∈ JumpSet, ((1 / Real.sqrt ((k_gap : ℝ) * p) + 2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p)) * Real.sqrt E_loc) := by
          apply Finset.sum_le_sum; intro m hm
          have hsp := (mem_filter.mp hm).2
          have hinD : (stepEdges d l N m).1 ∈ ballX d l i D ∨ (stepEdges d l N m).2 ∈ ballX d l i D := by
            have hy := hball m.val hsp.1.le
            rcases hsp.2.2.2 with h | h <;> [left; right] <;> rwa [← h]
          exact hjump_bound m hsp.2.1 hsp.2.2.1 hinD
      _ = (JumpSet.card : ℝ) * ((1 / Real.sqrt ((k_gap : ℝ) * p) + 2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p)) * Real.sqrt E_loc) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J_max : ℝ) * (1 / Real.sqrt ((k_gap : ℝ) * p) + 2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p)) * Real.sqrt E_loc := by
          rw [mul_assoc (J_max : ℝ)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJump_card) (by positivity)
  linarith

/-- Discrete Section 15.8 eq (Q20): multi-period real hole path oscillation bound from seam `(0, i)`
through `n` full periods and up to slice `u`! -/
theorem realHolePath_multiPeriod_diff_le {d l N : ℕ} (ω : SwitchCfg d l N) (ξ : SoftCfg d l)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (v : H0 (extractExposure d l N ∅ ω ξ) → ℝ)
    (i : X d l) (hi : i ∈ expHoles (extractExposure d l N ∅ ω ξ) 0)
    (D k_gap J_max n : ℕ) (hk_pos : 1 ≤ k_gap) (u : Fin N)
    (hgap : ¬ hasSmallGap d l N i (D + 1) k_gap u ω)
    (hball_full : ∀ r < n, ∀ m ≤ M_steps d l N,
      realWalkPos d l N ω ((permOf d l N ω : X d l → X d l)^[r] i) m ∈ ballX d l i D)
    (hball_last : ∀ m ≤ u.val * K_edge d l,
      realWalkPos d l N ω ((permOf d l N ω : X d l → X d l)^[n] i) m ∈ ballX d l i D)
    (hjumps_all : ∀ r ≤ n, realWalkJumps d l N ω ((permOf d l N ω : X d l → X d l)^[r] i) ≤ J_max) :
    let ex := extractExposure d l N ∅ ω ξ
    let hval := extractExposure_valid d l N ∅ ω ξ
    let y_end := realWalkPos d l N ω ((permOf d l N ω : X d l → X d l)^[n] i) (u.val * K_edge d l)
    |v ⟨i, hi⟩ - physTrajBwd ex hval p v (u.val * K_edge d l) y_end| ≤
      ((n : ℝ) + 1) *
        (1 + Real.sqrt (4 * (d : ℝ) * (N : ℝ) * p) +
          (J_max : ℝ) * (1 / Real.sqrt ((k_gap : ℝ) * p) + 2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p))) *
        Real.sqrt (locEnergy ex hval p v i D) := by
  intro ex hval y_end
  let C_per : ℝ := Real.sqrt (4 * (d : ℝ) * (N : ℝ) * p) +
    (J_max : ℝ) * (1 / Real.sqrt ((k_gap : ℝ) * p) + 2 * Real.sqrt (2 * (d : ℝ) * (N : ℝ) * p))
  let E_loc := locEnergy ex hval p v i D
  have hE_nn : 0 ≤ E_loc := locEnergy_nonneg ex hval hp0.le v i D
  have hiter_hole : ∀ r : ℕ, ((permOf d l N ω : X d l → X d l)^[r] i) ∈ expHoles ex 0 := by
    intro r
    induction r with
    | zero => exact hi
    | succ r' ih =>
      rw [Function.iterate_succ_apply']
      have hM := realWalkPos_mem_expHoles ω ξ ih (M_steps d l N) le_rfl
      rw [realWalkPos_full] at hM
      rw [mem_expHoles_iff, hval.2.1] at hM
      rwa [mem_expHoles_iff, expBlocked_zero]
  have hseam_diff : ∀ (y : X d l) (hy : y ∈ expHoles ex 0), y ∈ ballX d l i D →
      |v ⟨y, hy⟩ - physTrajBwd ex hval p v 0 y| ≤ Real.sqrt E_loc := by
    intro y hy hyD
    rw [physTrajBwd_zero ex hval p v ⟨y, hy⟩]
    have hsq : (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 ≤ E_loc := by
      have hyD2 : y ∈ ballX d l i (D + 2) := ballX_mono d l i (by omega) hyD
      have h1 : (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 ≤
          ∑ z ∈ ballX d l i (D + 2),
            if hz : z ∈ expHoles ex 0 then (v ⟨z, hz⟩ - (expKernel ex hval p *ᵥ v) ⟨z, hz⟩) ^ 2 else 0 := by
        have heq : (v ⟨y, hy⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hy⟩) ^ 2 =
            (if hz : y ∈ expHoles ex 0 then (v ⟨y, hz⟩ - (expKernel ex hval p *ᵥ v) ⟨y, hz⟩) ^ 2 else 0) := by
          rw [dif_pos hy]
        rw [heq]
        exact Finset.single_le_sum
          (f := fun z => if hz : z ∈ expHoles ex 0 then (v ⟨z, hz⟩ - (expKernel ex hval p *ᵥ v) ⟨z, hz⟩) ^ 2 else 0)
          (fun _ _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hyD2
      have h2 : 0 ≤ ∑ m ∈ localSteps d l N i (D + 2),
          if ex.revealed m = none then
            p * (physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).1 -
                 physTrajBwd ex hval p v (m.val + 1) (stepEdges d l N m).2) ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact mul_nonneg hp0.le (sq_nonneg _); exact le_rfl]
      dsimp only [E_loc, locEnergy]; linarith
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt hsq
  -- Induct over `r ≤ n` for `|v i - v (σ^[r] i)| ≤ r * (1 + C_per) * √E_loc`!
  have hfull_ind : ∀ r ≤ n,
      |v ⟨i, hi⟩ - v ⟨(permOf d l N ω : X d l → X d l)^[r] i, hiter_hole r⟩| ≤
        (r : ℝ) * (1 + C_per) * Real.sqrt E_loc := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r' ih =>
      intro hr'
      set yr := (permOf d l N ω : X d l → X d l)^[r'] i
      set yr1 := (permOf d l N ω : X d l → X d l)^[r' + 1] i
      have hyr1_eq : yr1 = realWalkPos d l N ω yr (M_steps d l N) := by
        dsimp only [yr1, yr]; rw [Function.iterate_succ_apply', realWalkPos_full]
      have hyr_D : yr ∈ ballX d l i D := hball_full r' (by omega) 0 (Nat.zero_le _)
      have h1 := ih (by omega)
      have h2 := hseam_diff yr (hiter_hole r') hyr_D
      have h3 := realHolePath_period_diff_le ω ξ hp0 hp1 v i D k_gap J_max hk_pos u hgap
        (hiter_hole r') (M_steps d l N) le_rfl (hball_full r' (by omega)) (hjumps_all r' (by omega))
      dsimp only at h3
      have hM_eq : physTrajBwd ex hval p v (M_steps d l N) (realWalkPos d l N ω yr (M_steps d l N)) =
          v ⟨yr1, hiter_hole (r' + 1)⟩ := by
        rw [← hyr1_eq]; exact physTrajBwd_full ex hval p v ⟨yr1, hiter_hole (r' + 1)⟩
      change |physTrajBwd ex hval p v 0 yr -
        physTrajBwd ex hval p v (M_steps d l N) (realWalkPos d l N ω yr (M_steps d l N))| ≤
        C_per * Real.sqrt E_loc at h3
      rw [hM_eq] at h3
      have htri : |v ⟨i, hi⟩ - v ⟨yr1, hiter_hole (r' + 1)⟩| ≤
          |v ⟨i, hi⟩ - v ⟨yr, hiter_hole r'⟩| +
          |v ⟨yr, hiter_hole r'⟩ - physTrajBwd ex hval p v 0 yr| +
          |physTrajBwd ex hval p v 0 yr - v ⟨yr1, hiter_hole (r' + 1)⟩| := by
        have hid : v ⟨i, hi⟩ - v ⟨yr1, hiter_hole (r' + 1)⟩ =
            (v ⟨i, hi⟩ - v ⟨yr, hiter_hole r'⟩) +
            (v ⟨yr, hiter_hole r'⟩ - physTrajBwd ex hval p v 0 yr) +
            (physTrajBwd ex hval p v 0 yr - v ⟨yr1, hiter_hole (r' + 1)⟩) := by ring
        rw [hid]
        exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      push_cast; linarith
  -- Add the final short period `[0, u.val * K_edge d l]`!
  set yn := (permOf d l N ω : X d l → X d l)^[n] i
  have hyn_D : yn ∈ ballX d l i D := hball_last 0 (Nat.zero_le _)
  have huK_le : u.val * K_edge d l ≤ M_steps d l N := by
    unfold M_steps; exact Nat.mul_le_mul_right _ u.isLt.le
  have h1 := hfull_ind n le_rfl
  have h2 := hseam_diff yn (hiter_hole n) hyn_D
  have h3 := realHolePath_period_diff_le ω ξ hp0 hp1 v i D k_gap J_max hk_pos u hgap
    (hiter_hole n) (u.val * K_edge d l) huK_le hball_last (hjumps_all n le_rfl)
  dsimp only at h3
  have htri : |v ⟨i, hi⟩ - physTrajBwd ex hval p v (u.val * K_edge d l) y_end| ≤
      |v ⟨i, hi⟩ - v ⟨yn, hiter_hole n⟩| +
      |v ⟨yn, hiter_hole n⟩ - physTrajBwd ex hval p v 0 yn| +
      |physTrajBwd ex hval p v 0 yn - physTrajBwd ex hval p v (u.val * K_edge d l) y_end| := by
    have hid : v ⟨i, hi⟩ - physTrajBwd ex hval p v (u.val * K_edge d l) y_end =
        (v ⟨i, hi⟩ - v ⟨yn, hiter_hole n⟩) +
        (v ⟨yn, hiter_hole n⟩ - physTrajBwd ex hval p v 0 yn) +
        (physTrajBwd ex hval p v 0 yn - physTrajBwd ex hval p v (u.val * K_edge d l) y_end) := by ring
    rw [hid]
    exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  linarith

end LocalEnergyQ20

end Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyPath
