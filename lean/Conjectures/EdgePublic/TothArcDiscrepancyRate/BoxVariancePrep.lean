import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd

/-!
# Section 15.1 Single-Pin Truncated Potential, Usable Slices, Exceptional Lines & High-Potential Paths

Provides the exact finite-`N` Section 15.1 inputs for `BoxVarianceQ5`:
- `singlePinF` and `singlePinV`: single-pin hitting potential and backward discrete evolution,
  with `0 ≤ f ≤ 1`, `f(x) = 1`, `∑ f ≤ 1 / q`, `∑ v_m ≤ 1 / q`, and `P₀ ((1 - q) • f) = f` off `x`.
- `card_usableQuietSlices_ge`: at least `N / 2` chronological slices are both forced-quiet and
  have static hole Dirichlet energy `holeDirichlet ≤ 20 * h / (N * p)`.
- `card_exceptionalLines_le`: exact discrete positive-variation bound showing at most
  `512 * d * (N * p) / h + 2` cyclic forced-transport lines starting at slice `u` either pass
  through `x` at seam `0` or climb from `< h / 4` at slice `u` to `≥ h` anywhere in the period.
- `exists_highPotential_path` & `highReach_to_list`: finite-state maximum principle producing a
  concrete spacetime path from `(0, i)` to `(M, x)` along which `singlePinV ≥ h` everywhere
  whenever `i ≠ x` and `singlePinF i > h`.
-/

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVariancePrep

open Finset BigOperators Matrix
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.Rank1Det
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SwitchEntropy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd

section SinglePinPotentialAndUsableSlices

/-- Exact single-pin hitting potential `f = (1 - D_x * P₀)⁻¹ *ᵥ 1_x` on `H0 ex` for `T = {x}`. -/
noncomputable def singlePinF {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) (p q : ℝ) : H0 ex → ℝ :=
  let D : Matrix (H0 ex) (H0 ex) ℝ := Matrix.diagonal (fun y : H0 ex => if y.1 = x then 0 else 1 - q)
  (1 - D * expKernel ex hval p)⁻¹ *ᵥ (fun y : H0 ex => if y.1 = x then 1 else 0)

/-- Backward discrete potential `v_m = physTrajBwd ... ((1 - q) • singlePinF)` on `X d l`. -/
noncomputable def singlePinV {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) (p q : ℝ) (m : ℕ) (y : X d l) : ℝ :=
  physTrajBwd ex hval p (fun z => (1 - q) * singlePinF x ex hval p q z) m y

/-- Basic properties of `singlePinF`: `0 ≤ f ≤ 1`, `f(x) = 1`, `∑ f ≤ 1 / q`,
and for `y ≠ x`: `(expKernel *ᵥ ((1 - q) • f)) y = f y`. -/
theorem singlePinF_spec {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let f := singlePinF x ex hval p q
    (∀ y : H0 ex, 0 ≤ f y ∧ f y ≤ 1) ∧
    (∀ y : H0 ex, y.1 = x → f y = 1) ∧
    (∑ y : H0 ex, f y ≤ 1 / q) ∧
    (∀ y : H0 ex, y.1 ≠ x → (expKernel ex hval p *ᵥ (fun z => (1 - q) * f z)) y = f y) := by
  intro f
  have hxH : x ∈ expHoles ex 0 := by
    rw [mem_expHoles_iff, expBlocked_zero]
    exact fun hxB => disjoint_left.mp hval.1 hxB (mem_singleton_self x)
  let xH : H0 ex := ⟨x, hxH⟩
  have hxeq_iff : ∀ y : H0 ex, y.1 = x ↔ y = xH := fun y =>
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hM0 : ∀ r c, 0 ≤ expKernel ex hval p r c := meanSwapProd_nonneg _ _ _ (fun _ => ⟨hp0, hp1⟩)
  have hMrow : ∀ r, ∑ c, expKernel ex hval p r c ≤ 1 := fun r => le_of_eq (meanSwapProd_rowSum _ _ _ r)
  have hMcol : ∀ c, ∑ r, expKernel ex hval p r c = 1 := meanSwapProd_colSum _ _ _
  let D : Matrix (H0 ex) (H0 ex) ℝ := Matrix.diagonal (fun y : H0 ex => if y.1 = x then 0 else 1 - q)
  have hD_eq : D = Matrix.diagonal (fun y : H0 ex => if y ∈ ({xH} : Finset (H0 ex)) then (0 : ℝ) else 1 - q) := by
    ext r c; simp [D, hxeq_iff]
  have hη_eq : (fun y : H0 ex => if y.1 = x then (1 : ℝ) else 0) =
      (fun y : H0 ex => if y ∈ ({xH} : Finset (H0 ex)) then (1 : ℝ) else 0) := by
    funext y; simp [hxeq_iff]
  have ha0 : 0 ≤ 1 - q := by linarith
  have ha1 : 1 - q < 1 := by linarith
  have hb := hitting_vec_bounds ({xH} : Finset (H0 ex)) hM0 hMrow ha0 ha1
  have hf_bounds : ∀ y : H0 ex, 0 ≤ f y ∧ f y ≤ 1 := fun y => by
    have := hb.1 y; simpa [f, singlePinF, D, hD_eq, hη_eq] using this
  have hf_x : ∀ y : H0 ex, y.1 = x → f y = 1 := fun y hy => by
    have hyx : y = xH := (hxeq_iff y).mp hy
    subst hyx
    have := hb.2 xH (mem_singleton_self xH); simpa [f, singlePinF, D, hD_eq, hη_eq] using this
  have hQ0 : ∀ r c, 0 ≤ (D * expKernel ex hval p) r c := by
    intro r c; simp only [D, Matrix.diagonal_mul]; split_ifs <;> [simp; exact mul_nonneg ha0 (hM0 r c)]
  have hQrow : ∀ r, ∑ c, (D * expKernel ex hval p) r c ≤ 1 - q := by
    intro r; simp only [D, Matrix.diagonal_mul]; split_ifs
    · simp [ha0]
    · rw [← Finset.mul_sum]; exact mul_le_of_le_one_right ha0 (hMrow r)
  have hunit := isUnit_one_sub_of_rowSum_lt_one hQ0 hQrow ha1
  have hmul : (1 - D * expKernel ex hval p) *ᵥ f = fun y : H0 ex => if y.1 = x then 1 else 0 := by
    dsimp only [f, singlePinF]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hf_out : ∀ y : H0 ex, y.1 ≠ x → (expKernel ex hval p *ᵥ (fun z => (1 - q) * f z)) y = f y := by
    intro y hy
    have h0 := congrFun hmul y
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0
    simp only [Pi.sub_apply, hy, ↓reduceIte] at h0
    have hDy : ((D * expKernel ex hval p) *ᵥ f) y = (expKernel ex hval p *ᵥ (fun z => (1 - q) * f z)) y := by
      simp only [Matrix.mulVec, dotProduct, D, Matrix.diagonal_mul, hy, ↓reduceIte]
      apply Finset.sum_congr rfl; intro z _; ring
    linarith
  have hsum_le : ∑ y : H0 ex, f y ≤ 1 / q := by
    have hsum_eq : ∑ y : H0 ex, f y =
        (∑ y : H0 ex, if y.1 = x then (1 : ℝ) else 0) + ∑ y : H0 ex, ((D * expKernel ex hval p) *ᵥ f) y := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      have h0 := congrFun hmul y
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0
      simp only [Pi.sub_apply] at h0
      linarith
    have h1 : (∑ y : H0 ex, if y.1 = x then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single xH]
      · simp [xH]
      · intro y _ hy; simp [(hxeq_iff y).not.mpr hy]
      · intro h; exact absurd (mem_univ xH) h
    have h2 : ∑ y : H0 ex, ((D * expKernel ex hval p) *ᵥ f) y ≤ (1 - q) * ∑ z : H0 ex, f z := by
      calc ∑ y : H0 ex, ((D * expKernel ex hval p) *ᵥ f) y
          ≤ ∑ y : H0 ex, (1 - q) * ∑ z : H0 ex, expKernel ex hval p y z * f z := by
            apply Finset.sum_le_sum; intro y _
            simp only [Matrix.mulVec, dotProduct, D, Matrix.diagonal_mul]
            split_ifs
            · simp only [zero_mul, Finset.sum_const_zero]
              exact mul_nonneg ha0 (Finset.sum_nonneg fun z _ => mul_nonneg (hM0 y z) (hf_bounds z).1)
            · rw [Finset.mul_sum]; apply le_of_eq; apply Finset.sum_congr rfl; intro z _; ring
        _ = (1 - q) * ∑ z : H0 ex, (∑ y : H0 ex, expKernel ex hval p y z) * f z := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            apply congrArg ((1 - q) * ·)
            apply Finset.sum_congr rfl; intro z _; rw [← Finset.sum_mul]
        _ = (1 - q) * ∑ z : H0 ex, f z := by
            apply congrArg ((1 - q) * ·)
            apply Finset.sum_congr rfl; intro z _; rw [hMcol z, one_mul]
    rw [h1] at hsum_eq
    have hqsum : q * ∑ y : H0 ex, f y ≤ 1 := by linarith only [hsum_eq, h2]
    exact (le_div_iff₀ hq0).mpr (by linarith only [hqsum])
  exact ⟨hf_bounds, hf_x, hsum_le, hf_out⟩

/-- Total mass of `singlePinV` at any step `m` is at most `(1 - q) / q ≤ 1 / q`. -/
theorem singlePinV_sum_le {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (m : ℕ) :
    ∑ y : X d l, singlePinV x ex hval p q m y ≤ 1 / q := by
  unfold singlePinV
  rw [physTrajBwd_sum_eq, ← Finset.mul_sum]
  have hspec := singlePinF_spec x ex hval hp0 hp1 hq0 hq1
  have hnn : 0 ≤ ∑ z : H0 ex, singlePinF x ex hval p q z :=
    Finset.sum_nonneg fun z _ => (hspec.1 z).1
  calc (1 - q) * ∑ z : H0 ex, singlePinF x ex hval p q z
      ≤ 1 * ∑ z : H0 ex, singlePinF x ex hval p q z :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
    _ = ∑ z : H0 ex, singlePinF x ex hval p q z := one_mul _
    _ ≤ 1 / q := hspec.2.2.1

/-- Helper wrapper for `discrete_Q6` directly in terms of `singlePinF` and factor `p` (for `p ≤ 1/2`). -/
theorem discrete_Q6_singlePin_p {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) {p q h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ∑ r : Fin (K_hh ex), p *
      (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
       min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2 ≤ 2 * h := by
  have hq6 := discrete_Q6 x ex hval hp0 (by linarith) hq0 hq1 hh0 hh1
  change (∑ r : Fin (K_hh ex), p * (1 - p) *
      (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
       min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2) ≤ h at hq6
  have h2 : ∑ r : Fin (K_hh ex), p *
      (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
       min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2 ≤
      2 * ∑ r : Fin (K_hh ex), p * (1 - p) *
      (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
       min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro r _
    have hsq := sq_nonneg (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
        (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
        r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
      min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
        (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
        r.val r.isLt.le (hhEdgeRev ex hval r).2) h)
    have hpp : p ≤ 2 * (p * (1 - p)) := by nlinarith
    calc p * (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
        min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2
        ≤ 2 * (p * (1 - p)) * (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
        min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2 := mul_le_mul_of_nonneg_right hpp hsq
      _ = 2 * (p * (1 - p) * (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
        min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
          (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
          r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2) := by ring
  linarith

/-- Existence of at least `N / 2` quiet usable slices when `4 * numActiveForced ex ≤ N`, `p ≤ 1/2`,
and `32 * N * d^3 * V * p^3 ≤ h`! -/
theorem card_usableQuietSlices_ge {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) {p q h : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hforced : 4 * numActiveForced ex ≤ N)
    (hN_err : 32 * (N : ℝ) * (d : ℝ) ^ 3 * (V d l : ℝ) * p ^ 3 ≤ h) :
    let usable := (quietSlices ex).filter (fun t : Fin N =>
      holeDirichlet ex (t.val * K_edge d l)
        (fun y => min (singlePinV x ex hval p q (t.val * K_edge d l) y) h) ≤
      20 * h / ((N : ℝ) * p))
    N ≤ 2 * usable.card := by
  intro usable
  have hspec := singlePinF_spec x ex hval hp0.le (by linarith) hq0 hq1
  have hv_b : ∀ z : H0 ex, 0 ≤ (1 - q) * singlePinF x ex hval p q z ∧
      (1 - q) * singlePinF x ex hval p q z ≤ 1 := fun z =>
    ⟨mul_nonneg (by linarith) (hspec.1 z).1,
     mul_le_one₀ (by linarith) (hspec.1 z).1 (hspec.1 z).2⟩
  have hstep_le := discrete_Q6_singlePin_p x ex hval hp0.le hp1 hq0 hq1 hh0.le hh1
  have hsum_dir := sum_quietSlices_holeDirichlet_le ex hval (h := h) hp0.le (by linarith)
    (fun z => (1 - q) * singlePinF x ex hval p q z) hv_b
  have htot : ∑ t ∈ quietSlices ex,
      p * holeDirichlet ex (t.val * K_edge d l)
        (fun y => min (singlePinV x ex hval p q (t.val * K_edge d l) y) h) ≤ 5 * h := by
    unfold singlePinV
    linarith [hsum_dir, hstep_le, hN_err]
  by_cases hN0 : N = 0
  · subst hN0; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  let bad := (quietSlices ex).filter (fun t : Fin N =>
    ¬ holeDirichlet ex (t.val * K_edge d l)
        (fun y => min (singlePinV x ex hval p q (t.val * K_edge d l) y) h) ≤
      20 * h / ((N : ℝ) * p))
  have hbad_le : (bad.card : ℝ) * (20 * h / (N : ℝ)) ≤ 5 * h := by
    calc (bad.card : ℝ) * (20 * h / (N : ℝ))
        = ∑ _t ∈ bad, (20 * h / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ bad, p * holeDirichlet ex (t.val * K_edge d l)
            (fun y => min (singlePinV x ex hval p q (t.val * K_edge d l) y) h) := by
          apply Finset.sum_le_sum; intro t ht
          have hgt : 20 * h / ((N : ℝ) * p) < holeDirichlet ex (t.val * K_edge d l)
              (fun y => min (singlePinV x ex hval p q (t.val * K_edge d l) y) h) :=
            lt_of_not_ge (mem_filter.mp ht).2
          have hmul := mul_le_mul_of_nonneg_left hgt.le hp0.le
          have hsimp : p * (20 * h / ((N : ℝ) * p)) = 20 * h / (N : ℝ) := by
            field_simp [hp0.ne', hNpos.ne']
          rwa [hsimp] at hmul
      _ ≤ ∑ t ∈ quietSlices ex, p * holeDirichlet ex (t.val * K_edge d l)
            (fun y => min (singlePinV x ex hval p q (t.val * K_edge d l) y) h) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ =>
            mul_nonneg hp0.le (holeDirichlet_nonneg _ _ _)
      _ ≤ 5 * h := htot
  have hbad_nat : 4 * bad.card ≤ N := by
    have hreal : 4 * (bad.card : ℝ) ≤ (N : ℝ) := by
      have h1 : (bad.card : ℝ) * (20 * h) ≤ 5 * h * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hbad_le hNpos.le
        have hcancel : (bad.card : ℝ) * (20 * h / (N : ℝ)) * (N : ℝ) = (bad.card : ℝ) * (20 * h) := by
          field_simp [hNpos.ne']
        linarith
      have h2 : (4 * (bad.card : ℝ)) * (5 * h) ≤ (N : ℝ) * (5 * h) := by linarith
      exact le_of_mul_le_mul_right h2 (by linarith)
    exact_mod_cast hreal
  have hsplit : usable.card + bad.card = (quietSlices ex).card :=
    Finset.card_filter_add_card_filter_not _
  have hqcard := card_quietSlices_ge ex
  omega

end SinglePinPotentialAndUsableSlices

section ExceptionalForcedLines

/-- Exact discrete algebraic positive-variation inequality for truncated `swapStepOp`:
if `a' = (1 - p) * a + p * b`, `0 ≤ p ≤ 1`, then
`min a h - min a' h ≤ p * |min a h - min b h|`! -/
theorem min_sub_swapStep_le {p h a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min a h - min ((1 - p) * a + p * b) h ≤ p * |min a h - min b h| := by
  set a' := (1 - p) * a + p * b
  by_cases ha' : h ≤ a'
  · rw [min_eq_right ha']
    have h1 : min a h ≤ h := min_le_right a h
    have h2 : 0 ≤ p * |min a h - min b h| := mul_nonneg hp0 (abs_nonneg _)
    linarith
  · push Not at ha'
    rw [min_eq_left ha'.le]
    by_cases ha : h ≤ a
    · rw [min_eq_right ha]
      have h1 : (1 - p) * h + p * min b h ≤ a' := by
        have := min_le_left b h
        nlinarith
      have h2 : h - a' ≤ p * (h - min b h) := by nlinarith
      have h3 : h - min b h ≤ |h - min b h| := le_abs_self _
      nlinarith
    · push Not at ha
      rw [min_eq_left ha.le]
      have h1 : p * min b h ≤ p * b := mul_le_mul_of_nonneg_left (min_le_left b h) hp0
      have h2 : a - a' = p * (a - b) := by ring
      have h3 : a - min b h ≤ |a - min b h| := le_abs_self _
      nlinarith

/-- Physical location at step `m` (`0 ≤ m ≤ M_steps`) along the forced-transport line starting
at seam-0 hole `z0 : H0 ex`. -/
noncomputable def forcedLinePos {d l N : ℕ} (ex : Exposure d l N) (z0 : H0 ex) (m : ℕ) : X d l :=
  cumForced ex m z0.1

/-- Forward positive-variation sum of `w = min v h` along the forced line `z0 : H0 ex`
across the full period `[0, M]`. -/
noncomputable def linePosVar {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) (p q h : ℝ) (z0 : H0 ex) : ℝ :=
  ∑ m : Fin (M_steps d l N),
    max 0 (min (singlePinV x ex hval p q (m.val + 1) (forcedLinePos ex z0 (m.val + 1))) h -
           min (singlePinV x ex hval p q m.val (forcedLinePos ex z0 m.val)) h)

/-- Cyclic forced-transport position at step `m` (`0 ≤ m ≤ M_steps`) along the full-period line
starting at slice `u : Fin N` from seam-0 label `z0 : H0 ex`:
on `[u * K, M]` it follows `cumForced m z0`, and after wrapping across the seam `M → 0`
to `gFinal z0`, on `[0, u * K]` it follows `cumForced m (gFinal z0)`. -/
noncomputable def cyclicLinePos {d l N : ℕ} {T : Finset (X d l)} (ex : Exposure d l N)
    (hval : isValidExposure d l N T ex) (u : Fin N) (z0 : H0 ex) (m : ℕ) : X d l :=
  if u.val * K_edge d l ≤ m then cumForced ex m z0.1
  else cumForced ex m (gFinal ex hval z0).1

/-- Number of steps `m : Fin (M_steps d l N)` that are unrevealed hole-hole steps incident to the
forced line `forcedLinePos ex z0` is at most `2 * d * (N + numActiveForced ex)`! -/
theorem card_line_touchSteps_le {d l N : ℕ} (ex : Exposure d l N) (z0 : H0 ex) :
    (univ.filter (fun m : Fin (M_steps d l N) =>
      ex.revealed m = none ∧
      (forcedLinePos ex z0 m.val = (stepEdges d l N m).1 ∨
       forcedLinePos ex z0 m.val = (stepEdges d l N m).2))).card ≤
      2 * d * (N + numActiveForced ex) := by
  let S := univ.filter (fun m : Fin (M_steps d l N) =>
    ex.revealed m = none ∧
    (forcedLinePos ex z0 m.val = (stepEdges d l N m).1 ∨
     forcedLinePos ex z0 m.val = (stepEdges d l N m).2))
  let K := K_edge d l
  change S.card ≤ 2 * d * (N + numActiveForced ex)
  by_cases hM0 : M_steps d l N = 0
  · have hemp : S = ∅ := by
      ext m; exact absurd m.isLt (by omega)
    rw [hemp, card_empty]; exact Nat.zero_le _
  have hKpos : 0 < K := by
    by_contra h; push Not at h
    have hK0 : K = 0 := by omega
    have hM : M_steps d l N = N * K := rfl
    rw [hK0, mul_zero] at hM
    exact hM0 hM
  have hNpos : 0 < N := by
    by_contra h; push Not at h
    have hN0 : N = 0 := by omega
    exact hM0 (by simp [M_steps, hN0])
  let seg (m : Fin (M_steps d l N)) : ℕ :=
    (univ.filter (fun m' : Fin (M_steps d l N) => m'.val < m.val ∧ ex.revealed m' = some true)).card
  let tag (m : Fin (M_steps d l N)) : ℕ := m.val / K + seg m
  have htag_mem : ∀ m ∈ S, tag m ∈ Finset.range (N + numActiveForced ex) := by
    intro m _
    rw [Finset.mem_range]
    have hdiv : m.val / K < N :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m.isLt (Nat.mul_comm N K))
    have hseg : seg m ≤ numActiveForced ex := by
      unfold seg numActiveForced
      exact card_le_card (fun m' hm' => mem_filter.mpr ⟨mem_univ m', (mem_filter.mp hm').2.2⟩)
    dsimp only [tag]; omega
  rw [Finset.card_eq_sum_card_fiberwise htag_mem]
  calc ∑ c ∈ Finset.range (N + numActiveForced ex), (S.filter (fun m => tag m = c)).card
      ≤ ∑ _c ∈ Finset.range (N + numActiveForced ex), 2 * d := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hne : (S.filter (fun m => tag m = c)).Nonempty
        · rcases hne with ⟨m₀, hm₀⟩
          let t₀ : Fin N := ⟨m₀.val / K, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m₀.isLt (Nat.mul_comm N K))⟩
          let y₀ : X d l := forcedLinePos ex z0 m₀.val
          have hfiber_spec : ∀ m ∈ S.filter (fun m => tag m = c),
              m.val / K = t₀.val ∧ forcedLinePos ex z0 m.val = y₀ := by
            intro m hm
            have htc : tag m = tag m₀ := (mem_filter.mp hm).2.trans (mem_filter.mp hm₀).2.symm
            have hsame : m.val / K = m₀.val / K ∧ seg m = seg m₀ := by
              have hmono : ∀ a b : Fin (M_steps d l N), a.val ≤ b.val →
                  a.val / K ≤ b.val / K ∧ seg a ≤ seg b := fun a b hab =>
                ⟨Nat.div_le_div_right hab, card_le_card fun m' hm' =>
                  mem_filter.mpr ⟨mem_univ m', lt_of_lt_of_le (mem_filter.mp hm').2.1 hab,
                    (mem_filter.mp hm').2.2⟩⟩
              rcases le_total m.val m₀.val with hle | hle
              · obtain ⟨h1, h2⟩ := hmono m m₀ hle
                dsimp only [tag] at htc; exact ⟨by omega, by omega⟩
              · obtain ⟨h1, h2⟩ := hmono m₀ m hle
                dsimp only [tag] at htc; exact ⟨by omega, by omega⟩
            refine ⟨hsame.1, ?_⟩
            have hconst : ∀ a b : Fin (M_steps d l N), a.val ≤ b.val → seg a = seg b →
                cumForced ex b.val = cumForced ex a.val := by
              intro a b hab hseq
              have hno_true : ∀ (k : ℕ), a.val ≤ k → ∀ (hkb : k < b.val),
                  ex.revealed ⟨k, lt_trans hkb b.isLt⟩ ≠ some true := by
                intro k hak hkb htr
                have hsub : univ.filter (fun m' : Fin (M_steps d l N) => m'.val < a.val ∧ ex.revealed m' = some true) ⊂
                    univ.filter (fun m' : Fin (M_steps d l N) => m'.val < b.val ∧ ex.revealed m' = some true) := by
                  rw [Finset.ssubset_iff_of_subset]
                  · refine ⟨⟨k, lt_trans hkb b.isLt⟩, mem_filter.mpr ⟨mem_univ _, hkb, htr⟩, ?_⟩
                    intro hmem; have := (mem_filter.mp hmem).2.1; dsimp only at this; omega
                  · intro m' hm'
                    exact mem_filter.mpr ⟨mem_univ m', lt_of_lt_of_le (mem_filter.mp hm').2.1 hab,
                      (mem_filter.mp hm').2.2⟩
                have hlt := Finset.card_lt_card hsub
                dsimp only [seg] at hseq; omega
              have hind : ∀ r : ℕ, a.val + r ≤ b.val → cumForced ex (a.val + r) = cumForced ex a.val := by
                intro r
                induction r with
                | zero => intro _; simp
                | succ r' ihr =>
                  intro hr
                  rw [← add_assoc]
                  have hb_lt : b.val < M_steps d l N := b.isLt
                  have hlt : a.val + r' < M_steps d l N := by omega
                  simp only [cumForced, hlt, ↓reduceDIte]
                  have hnt := hno_true (a.val + r') (by omega) (by omega)
                  have hf1 : forcedStep ex ⟨a.val + r', hlt⟩ = 1 := by
                    unfold forcedStep
                    cases hr' : ex.revealed ⟨a.val + r', hlt⟩ with
                    | none => rfl
                    | some b' => cases b' with | false => rfl | true => exact absurd hr' hnt
                  rw [hf1, one_mul]
                  exact ihr (by omega)
              have hfin := hind (b.val - a.val) (by omega)
              rwa [Nat.add_sub_cancel' hab] at hfin
            dsimp only [y₀, forcedLinePos]
            rcases le_total m.val m₀.val with hle | hle
            · rw [hconst m m₀ hle hsame.2]
            · rw [hconst m₀ m hle hsame.2.symm]
          have hinj_card : (S.filter (fun m => tag m = c)).card ≤
              (univ.filter (fun j : Fin K =>
                (stepEdges d l N (sliceStep t₀ j)).1 = y₀ ∨
                (stepEdges d l N (sliceStep t₀ j)).2 = y₀)).card := by
            refine Finset.card_le_card_of_injOn (fun m => (⟨m.val % K, Nat.mod_lt m.val hKpos⟩ : Fin K)) ?_ ?_
            · intro m hm
              have hm' : m ∈ S.filter (fun m => tag m = c) := Finset.mem_coe.mp hm
              obtain ⟨hdiv, hy⟩ := hfiber_spec m hm'
              have hm_eq : sliceStep t₀ ⟨m.val % K, Nat.mod_lt m.val hKpos⟩ = m := by
                apply Fin.ext
                simp only [sliceStep, ← hdiv]
                have hdm := Nat.div_add_mod m.val K
                have hmul : m.val / K * K = K * (m.val / K) := Nat.mul_comm _ _
                dsimp only [K] at hdm hmul ⊢
                omega
              have hor := (mem_filter.mp (mem_filter.mp hm').1).2.2
              rw [Finset.mem_coe, Finset.mem_filter]
              refine ⟨mem_univ _, ?_⟩
              rw [hm_eq, ← hy]
              exact hor.imp Eq.symm Eq.symm
            · intro m₁ h1 m₂ h2 heq
              have hd1 : m₁.val / K = t₀.val := (hfiber_spec m₁ (Finset.mem_coe.mp h1)).1
              have hd2 : m₂.val / K = t₀.val := (hfiber_spec m₂ (Finset.mem_coe.mp h2)).1
              have hmod : m₁.val % K = m₂.val % K := congrArg Fin.val heq
              apply Fin.ext
              have hdm1 := Nat.div_add_mod m₁.val K
              have hdm2 := Nat.div_add_mod m₂.val K
              rw [hd1] at hdm1; rw [hd2] at hdm2
              omega
          exact le_trans hinj_card (card_sliceSteps_incident_le d l N t₀ y₀)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
    _ = (N + numActiveForced ex) * (2 * d) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = 2 * d * (N + numActiveForced ex) := by ring

/-- L2 bound on positive variation along all forced-transport lines:
`∑ z0 : H0 ex, (linePosVar z0)^2 ≤ 16 * d * (N * p) * h` (when `numActiveForced ex ≤ N`). -/
theorem sum_linePosVar_sq_le {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) {p q h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hforced : numActiveForced ex ≤ N) :
    ∑ z0 : H0 ex, (linePosVar x ex hval p q h z0) ^ 2 ≤
      16 * (d : ℝ) * ((N : ℝ) * p) * h := by
  let touch (z0 : H0 ex) : Finset (Fin (M_steps d l N)) :=
    univ.filter (fun m : Fin (M_steps d l N) =>
      ex.revealed m = none ∧
      (forcedLinePos ex z0 m.val = (stepEdges d l N m).1 ∨
       forcedLinePos ex z0 m.val = (stepEdges d l N m).2))
  have hinc_le : ∀ (z0 : H0 ex) (m : Fin (M_steps d l N)),
      max 0 (min (singlePinV x ex hval p q (m.val + 1) (forcedLinePos ex z0 (m.val + 1))) h -
             min (singlePinV x ex hval p q m.val (forcedLinePos ex z0 m.val)) h) ≤
      if m ∈ touch z0 then
        p * |min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
             min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h|
      else 0 := by
    intro z0 m
    cases hrev : ex.revealed m with
    | some b =>
      have hne : ex.revealed m ≠ none := by rw [hrev]; simp
      have hnot : m ∉ touch z0 := by simp [touch, hrev]
      have hyH : forcedLinePos ex z0 m.val ∈ expHoles ex m.val :=
        (cumForced_mem_expHoles_iff ex m.val z0.1).mpr z0.2
      have hstep := (physTrajBwd_step_revealed ex hval p
        (fun z => (1 - q) * singlePinF x ex hval p q z) m.val m.isLt hne _ hyH).2
      have hpos : forcedLinePos ex z0 (m.val + 1) = forcedStep ex m (forcedLinePos ex z0 m.val) := by
        simp only [forcedLinePos, cumForced, m.isLt, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [if_neg hnot, hpos]
      change max 0 (min (physTrajBwd ex hval p _ (m.val + 1) _) h - min (physTrajBwd ex hval p _ m.val _) h) ≤ 0
      rw [hstep, sub_self, max_self]
    | none =>
      have hstep := physTrajBwd_step_none ex hval p
        (fun z => (1 - q) * singlePinF x ex hval p q z) m.val m.isLt hrev
      have hpos : forcedLinePos ex z0 (m.val + 1) = forcedLinePos ex z0 m.val := by
        unfold forcedLinePos; rw [hstep.1]
      rw [hpos]
      set y := forcedLinePos ex z0 m.val
      set u1 := (stepEdges d l N m).1
      set u2 := (stepEdges d l N m).2
      have hvm := hstep.2.2 y
      change max 0 (min (physTrajBwd ex hval p _ (m.val + 1) y) h - min (physTrajBwd ex hval p _ m.val y) h) ≤ _
      rw [hvm]
      by_cases hy1 : y = u1
      · have hmem : m ∈ touch z0 := mem_filter.mpr ⟨mem_univ _, hrev, Or.inl hy1⟩
        rw [if_pos hy1, if_pos hmem, hy1]
        apply max_le (mul_nonneg hp0 (abs_nonneg _))
        exact min_sub_swapStep_le hp0 (by linarith)
      · by_cases hy2 : y = u2
        · have hmem : m ∈ touch z0 := mem_filter.mpr ⟨mem_univ _, hrev, Or.inr hy2⟩
          rw [if_neg hy1, if_pos hy2, if_pos hmem, hy2]
          apply max_le (mul_nonneg hp0 (abs_nonneg _))
          rw [abs_sub_comm]
          exact min_sub_swapStep_le hp0 (by linarith)
        · have hnot : m ∉ touch z0 := by simp [touch, y, u1, u2, hy1, hy2]
          rw [if_neg hy1, if_neg hy2, if_neg hnot, sub_self, max_self]
  have hline_sq : ∀ z0 : H0 ex,
      (linePosVar x ex hval p q h z0) ^ 2 ≤
      4 * (d : ℝ) * (N : ℝ) * p ^ 2 *
        ∑ m ∈ touch z0,
          (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
           min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2 := by
    intro z0
    have hle1 : linePosVar x ex hval p q h z0 ≤
        ∑ m ∈ touch z0, p * |min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
                              min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h| := by
      unfold linePosVar
      calc ∑ m : Fin (M_steps d l N),
            max 0 (min (singlePinV x ex hval p q (m.val + 1) (forcedLinePos ex z0 (m.val + 1))) h -
                   min (singlePinV x ex hval p q m.val (forcedLinePos ex z0 m.val)) h)
          ≤ ∑ m : Fin (M_steps d l N), if m ∈ touch z0 then
              p * |min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
                   min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h| else 0 :=
            Finset.sum_le_sum fun m _ => hinc_le z0 m
        _ = _ := by rw [← Finset.sum_filter]; simp [Finset.filter_mem_eq_inter]
    have hnn0 : 0 ≤ linePosVar x ex hval p q h z0 :=
      Finset.sum_nonneg fun _ _ => le_max_left 0 _
    have hcs := sq_sum_le_card_mul_sum_sq (s := touch z0)
      (f := fun m => p * |min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
                          min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h|)
    have hcard : ((touch z0).card : ℝ) ≤ 4 * (d : ℝ) * (N : ℝ) := by
      have h1 := card_line_touchSteps_le ex z0
      have h2 : 2 * d * (N + numActiveForced ex) ≤ 4 * d * N := by
        have : N + numActiveForced ex ≤ 2 * N := by omega
        calc 2 * d * (N + numActiveForced ex) ≤ 2 * d * (2 * N) := Nat.mul_le_mul_left _ this
          _ = 4 * d * N := by ring
      exact_mod_cast le_trans h1 h2
    have hsum_sq : ∑ m ∈ touch z0,
        (p * |min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
              min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h|) ^ 2 =
        p ^ 2 * ∑ m ∈ touch z0,
          (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
           min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
      rw [mul_pow, sq_abs]
    calc (linePosVar x ex hval p q h z0) ^ 2
        ≤ (∑ m ∈ touch z0, p * |min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
                                min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h|) ^ 2 :=
          pow_le_pow_left₀ hnn0 hle1 2
      _ ≤ ((touch z0).card : ℝ) * ∑ m ∈ touch z0,
            (p * |min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
                  min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h|) ^ 2 := hcs
      _ = ((touch z0).card : ℝ) * (p ^ 2 * ∑ m ∈ touch z0,
            (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
             min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2) := by rw [hsum_sq]
      _ ≤ (4 * (d : ℝ) * (N : ℝ)) * (p ^ 2 * ∑ m ∈ touch z0,
            (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
             min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (sq_nonneg p) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by ring
  have hdouble : ∑ z0 : H0 ex, ∑ m ∈ touch z0,
        (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
         min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2 ≤
      2 * ∑ r : Fin (K_hh ex),
        (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
            (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
            r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
         min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
            (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
            r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2 := by
    have hswap : (∑ z0 : H0 ex, ∑ m ∈ touch z0,
          (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
           min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2) =
        ∑ m ∈ univ.filter (fun m : Fin (M_steps d l N) => ex.revealed m = none),
          ((univ.filter (fun z0 : H0 ex =>
            forcedLinePos ex z0 m.val = (stepEdges d l N m).1 ∨
            forcedLinePos ex z0 m.val = (stepEdges d l N m).2)).card : ℝ) *
          (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
           min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2 := by
      trans ∑ z0 : H0 ex, ∑ m : Fin (M_steps d l N),
          if ex.revealed m = none ∧
            (forcedLinePos ex z0 m.val = (stepEdges d l N m).1 ∨
             forcedLinePos ex z0 m.val = (stepEdges d l N m).2)
          then (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
                min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2
          else 0
      · apply Finset.sum_congr rfl; intro z0 _
        rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro m _
      by_cases hnone : ex.revealed m = none
      · rw [if_pos hnone]
        simp only [hnone, true_and, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_const_zero, mul_zero, add_zero]
      · rw [if_neg hnone]
        simp [hnone]
    rw [hswap]
    have hcard2 : ∀ m : Fin (M_steps d l N),
        ((univ.filter (fun z0 : H0 ex =>
          forcedLinePos ex z0 m.val = (stepEdges d l N m).1 ∨
          forcedLinePos ex z0 m.val = (stepEdges d l N m).2)).card : ℝ) ≤ 2 := by
      intro m
      have hnat : (univ.filter (fun z0 : H0 ex =>
          forcedLinePos ex z0 m.val = (stepEdges d l N m).1 ∨
          forcedLinePos ex z0 m.val = (stepEdges d l N m).2)).card ≤ 2 := by
        let S_z := univ.filter (fun z0 : H0 ex =>
          forcedLinePos ex z0 m.val = (stepEdges d l N m).1 ∨
          forcedLinePos ex z0 m.val = (stepEdges d l N m).2)
        have hle := Finset.card_le_card_of_injOn (fun z0 : H0 ex => forcedLinePos ex z0 m.val)
          (s := S_z) (t := ({(stepEdges d l N m).1, (stepEdges d l N m).2} : Finset (X d l)))
          (fun z0 hz0 => by
            have hor := (mem_filter.mp (Finset.mem_coe.mp hz0)).2
            rw [Finset.mem_coe, mem_insert, mem_singleton]
            exact hor)
          (fun z1 _ z2 _ heq => Subtype.ext ((cumForced ex m.val).injective heq))
        exact le_trans hle (Finset.card_le_two)
      exact_mod_cast hnat
    calc ∑ m ∈ univ.filter (fun m : Fin (M_steps d l N) => ex.revealed m = none), _
        ≤ ∑ m ∈ univ.filter (fun m : Fin (M_steps d l N) => ex.revealed m = none),
            2 * (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
                 min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2 :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hcard2 m) (sq_nonneg _)
      _ = 2 * ∑ m ∈ univ.filter (fun m : Fin (M_steps d l N) => ex.revealed m = none),
            (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
             min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = 2 * ∑ r : Fin (K_hh ex), _ := by
          congr 1
          refine Finset.sum_bij
            (fun m hm =>
              let hmem : m ∈ hhSteps ex := (mem_hhSteps_iff ex m).mpr (mem_filter.mp hm).2
              (⟨(hhSteps ex).idxOf m, List.idxOf_lt_length_iff.mpr hmem⟩ : Fin (K_hh ex)).rev)
            (fun _ _ => mem_univ _) ?_ ?_ ?_
          · intro m₁ h1 m₂ h2 heq
            have hrev := Fin.rev_injective heq
            have hidx := congrArg Fin.val hrev; dsimp only at hidx
            have hm1 : m₁ ∈ hhSteps ex := (mem_hhSteps_iff ex m₁).mpr (mem_filter.mp h1).2
            have hm2 : m₂ ∈ hhSteps ex := (mem_hhSteps_iff ex m₂).mpr (mem_filter.mp h2).2
            have hg1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm1)
            have hg2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm2)
            rw [← hg1, ← hg2]; congr 1
          · intro r _
            let m := (hhSteps ex)[r.rev.val]'r.rev.isLt
            have hnone : ex.revealed m = none := (mem_hhSteps_iff ex m).mp (List.getElem_mem r.rev.isLt)
            refine ⟨m, mem_filter.mpr ⟨mem_univ _, hnone⟩, ?_⟩
            dsimp only
            have hidx : (hhSteps ex).idxOf m = r.rev.val :=
              List.Nodup.idxOf_getElem (hhSteps_nodup ex) r.rev.val r.rev.isLt
            have hfeq : (⟨(hhSteps ex).idxOf m,
                List.idxOf_lt_length_iff.mpr ((mem_hhSteps_iff ex m).mpr hnone)⟩ : Fin (K_hh ex)) =
                r.rev := Fin.ext hidx
            rw [hfeq, Fin.rev_rev]
          · intro m hm
            have hnone : ex.revealed m = none := (mem_filter.mp hm).2
            have hmem : m ∈ hhSteps ex := (mem_hhSteps_iff ex m).mpr hnone
            let r₀ : Fin (K_hh ex) := ⟨(hhSteps ex).idxOf m, List.idxOf_lt_length_iff.mpr hmem⟩
            have hr₀_eq : (hhSteps ex)[r₀.val]'r₀.isLt = m := List.getElem_idxOf _
            obtain ⟨hk1, _⟩ := kAfter_step_none ex m.val m.isLt hnone
            have hstep_n := physTrajBwd_step_none ex hval p
              (fun z => (1 - q) * singlePinF x ex hval p q z) m.val m.isLt hnone
            have hboth := (hval.2.2 m).mp hnone
            have huH1 : (stepEdges d l N m).1 ∈ expHoles ex (m.val + 1) := by
              rw [hstep_n.2.1, mem_expHoles_iff]; exact hboth.1
            have hwH1 : (stepEdges d l N m).2 ∈ expHoles ex (m.val + 1) := by
              rw [hstep_n.2.1, mem_expHoles_iff]; exact hboth.2
            have hr₀_lt : r₀.val < K_hh ex := r₀.isLt
            have hk_eq : kAfter ex (m.val + 1) = r₀.rev.val := by
              rw [hk1, Fin.val_rev]
              dsimp only [r₀]
              have hidx_eq : List.idxOf (⟨m.val, m.isLt⟩ : Fin (M_steps d l N)) (hhSteps ex) =
                  List.idxOf m (hhSteps ex) := rfl
              rw [hidx_eq]; omega
            have he1_eq : (⟨(cumForced ex (m.val + 1))⁻¹ (stepEdges d l N m).1,
                (cumForced_mem_expHoles_iff ex (m.val + 1) _).mp (by simpa using huH1)⟩ : H0 ex) =
                (hhEdgeRev ex hval r₀.rev).1 := by
              apply Subtype.ext
              dsimp only [hhEdgeRev, hhEdge]
              rw [Fin.rev_rev, hr₀_eq, hstep_n.1]
            have he2_eq : (⟨(cumForced ex (m.val + 1))⁻¹ (stepEdges d l N m).2,
                (cumForced_mem_expHoles_iff ex (m.val + 1) _).mp (by simpa using hwH1)⟩ : H0 ex) =
                (hhEdgeRev ex hval r₀.rev).2 := by
              apply Subtype.ext
              dsimp only [hhEdgeRev, hhEdge]
              rw [Fin.rev_rev, hr₀_eq, hstep_n.1]
            have htr1 : singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1 =
                trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
                  (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
                  r₀.rev.val r₀.rev.isLt.le (hhEdgeRev ex hval r₀.rev).1 := by
              unfold singlePinV
              rw [physTrajBwd_eq_trajStep ex hval p _ (m.val + 1) _ huH1, he1_eq]
              generalize_proofs hp1; revert hp1; rw [hk_eq]; intro _; rfl
            have htr2 : singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2 =
                trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
                  (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
                  r₀.rev.val r₀.rev.isLt.le (hhEdgeRev ex hval r₀.rev).2 := by
              unfold singlePinV
              rw [physTrajBwd_eq_trajStep ex hval p _ (m.val + 1) _ hwH1, he2_eq]
              generalize_proofs hp1; revert hp1; rw [hk_eq]; intro _; rfl
            rw [htr1, htr2]
  have hq6_p : p * ∑ r : Fin (K_hh ex),
        (min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
            (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
            r.val r.isLt.le (hhEdgeRev ex hval r).1) h -
         min (trajStep (hhEdgeRev ex hval) (fun _ => p) (fun _ => 1)
            (fun z => (1 - q) * singlePinF x ex hval p q (gFinal ex hval z))
            r.val r.isLt.le (hhEdgeRev ex hval r).2) h) ^ 2 ≤ 2 * h := by
    rw [Finset.mul_sum]
    exact discrete_Q6_singlePin_p x ex hval hp0 hp1 hq0 hq1 hh0 hh1
  calc ∑ z0 : H0 ex, (linePosVar x ex hval p q h z0) ^ 2
      ≤ ∑ z0 : H0 ex, 4 * (d : ℝ) * (N : ℝ) * p ^ 2 *
          ∑ m ∈ touch z0,
            (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
             min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2 :=
        Finset.sum_le_sum fun z0 _ => hline_sq z0
    _ = 4 * (d : ℝ) * (N : ℝ) * p ^ 2 *
          ∑ z0 : H0 ex, ∑ m ∈ touch z0,
            (min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).1) h -
             min (singlePinV x ex hval p q (m.val + 1) (stepEdges d l N m).2) h) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * (d : ℝ) * (N : ℝ) * p ^ 2 * (2 * ∑ r : Fin (K_hh ex), _) :=
        mul_le_mul_of_nonneg_left hdouble (by positivity)
    _ = 8 * (d : ℝ) * ((N : ℝ) * p) * (p * ∑ r : Fin (K_hh ex), _) := by ring
    _ ≤ 8 * (d : ℝ) * ((N : ℝ) * p) * (2 * h) :=
        mul_le_mul_of_nonneg_left hq6_p (by positivity)
    _ = 16 * (d : ℝ) * ((N : ℝ) * p) * h := by ring

/-- Key §15.1 exceptional forced-transport lines bound:
For `0 ≤ p ≤ 1/2`, `0 < q ≤ 1/4`, `0 < h ≤ 1/2`, `numActiveForced ex ≤ N`, and any slice `u : Fin N`,
the set of seam-0 hole labels `z0 : H0 ex` whose cyclic forced line starting at slice `u` either hits
`x` at seam `0` (`z0.1 = x` or `(gFinal ex hval z0).1 = x`) OR climbs from `v_{u*K}(pos_u) < h / 4`
to `v_m(cyclicLinePos u z0 m) ≥ h` at some `m ≤ M_steps` has cardinality at most
`512 * d * (N * p) / h + 2`! -/
theorem card_exceptionalLines_le {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) {p q h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1 / 4) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hforced : numActiveForced ex ≤ N) (u : Fin N) :
    let exc := univ.filter (fun z0 : H0 ex =>
      z0.1 = x ∨ (gFinal ex hval z0).1 = x ∨
      (singlePinV x ex hval p q (u.val * K_edge d l) (forcedLinePos ex z0 (u.val * K_edge d l)) < h / 4 ∧
       ∃ m ≤ M_steps d l N, h ≤ singlePinV x ex hval p q m (cyclicLinePos ex hval u z0 m)))
    (exc.card : ℝ) ≤ 512 * (d : ℝ) * ((N : ℝ) * p) / h + 2 := by
  intro exc
  have hspec := singlePinF_spec x ex hval hp0 (by linarith) hq0 (by linarith)
  have hsum_var_sq := sum_linePosVar_sq_le x ex hval hp0 hp1 hq0 (by linarith) hh0.le (by linarith) hforced
  let S_hi : Finset (H0 ex) := univ.filter (fun z0 : H0 ex => h / 4 ≤ linePosVar x ex hval p q h z0)
  let S_hi' : Finset (H0 ex) := univ.filter (fun z0 : H0 ex => h / 4 ≤ linePosVar x ex hval p q h (gFinal ex hval z0))
  let S_x1 : Finset (H0 ex) := univ.filter (fun z0 : H0 ex => z0.1 = x)
  let S_x2 : Finset (H0 ex) := univ.filter (fun z0 : H0 ex => (gFinal ex hval z0).1 = x)
  have htele_var : ∀ (z0 : H0 ex) (a b : ℕ), a ≤ b → b ≤ M_steps d l N →
      min (singlePinV x ex hval p q b (forcedLinePos ex z0 b)) h -
      min (singlePinV x ex hval p q a (forcedLinePos ex z0 a)) h ≤
      linePosVar x ex hval p q h z0 := by
    intro z0 a b hab hbM
    have hsum_ab : ∀ r : ℕ, a + r ≤ M_steps d l N →
        min (singlePinV x ex hval p q (a + r) (forcedLinePos ex z0 (a + r))) h -
        min (singlePinV x ex hval p q a (forcedLinePos ex z0 a)) h ≤
        ∑ m ∈ univ.filter (fun m : Fin (M_steps d l N) => a ≤ m.val ∧ m.val < a + r),
          max 0 (min (singlePinV x ex hval p q (m.val + 1) (forcedLinePos ex z0 (m.val + 1))) h -
                 min (singlePinV x ex hval p q m.val (forcedLinePos ex z0 m.val)) h) := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [add_zero, sub_self]
        exact Finset.sum_nonneg fun _ _ => le_max_left 0 _
      | succ r' ih =>
        intro hr
        let m₀ : Fin (M_steps d l N) := ⟨a + r', by omega⟩
        have hfilt : univ.filter (fun m : Fin (M_steps d l N) => a ≤ m.val ∧ m.val < a + (r' + 1)) =
            insert m₀ (univ.filter (fun m : Fin (M_steps d l N) => a ≤ m.val ∧ m.val < a + r')) := by
          ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, m₀]; omega
        have hnot : m₀ ∉ univ.filter (fun m : Fin (M_steps d l N) => a ≤ m.val ∧ m.val < a + r') := by
          simp [m₀]
        rw [hfilt, Finset.sum_insert hnot]
        have hih := ih (by omega)
        have hstep : min (singlePinV x ex hval p q (a + (r' + 1)) (forcedLinePos ex z0 (a + (r' + 1)))) h -
            min (singlePinV x ex hval p q (a + r') (forcedLinePos ex z0 (a + r'))) h ≤
            max 0 (min (singlePinV x ex hval p q (m₀.val + 1) (forcedLinePos ex z0 (m₀.val + 1))) h -
                   min (singlePinV x ex hval p q m₀.val (forcedLinePos ex z0 m₀.val)) h) :=
          le_max_right 0 _
        linarith
    have h1 := hsum_ab (b - a) (by omega)
    rw [Nat.add_sub_cancel' hab] at h1
    exact le_trans h1 (Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_left 0 _)
  have hsub : exc ⊆ S_x1 ∪ S_x2 ∪ S_hi ∪ S_hi' := by
    intro z0 hz0
    have hprop := (mem_filter.mp hz0).2
    rcases hprop with hx1 | hx2 | ⟨hlow, m, hmM, hhigh⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx1⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hx2⟩)))
    · by_cases hx2' : (gFinal ex hval z0).1 = x
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hx2'⟩)))
      · have huM : u.val * K_edge d l ≤ M_steps d l N :=
          Nat.mul_le_mul_right (K_edge d l) u.isLt.le
        by_cases hum : u.val * K_edge d l ≤ m
        · have hcyc : cyclicLinePos ex hval u z0 m = forcedLinePos ex z0 m := by
            simp [cyclicLinePos, forcedLinePos, hum]
          rw [hcyc] at hhigh
          have htele := htele_var z0 (u.val * K_edge d l) m hum hmM
          have hmin_hi : min (singlePinV x ex hval p q m (forcedLinePos ex z0 m)) h = h :=
            min_eq_right hhigh
          have hmin_lo : min (singlePinV x ex hval p q (u.val * K_edge d l)
              (forcedLinePos ex z0 (u.val * K_edge d l))) h ≤ h / 4 :=
            le_trans (min_le_left _ _) hlow.le
          have hvar : h / 4 ≤ linePosVar x ex hval p q h z0 := by linarith
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hvar⟩))
        · have hcyc : cyclicLinePos ex hval u z0 m = forcedLinePos ex (gFinal ex hval z0) m := by
            simp [cyclicLinePos, forcedLinePos, hum]
          rw [hcyc] at hhigh
          let z1 : H0 ex := gFinal ex hval z0
          have ht1 := htele_var z0 (u.val * K_edge d l) (M_steps d l N) huM le_rfl
          have ht2 := htele_var z1 0 m (Nat.zero_le m) hmM
          have hM_val : singlePinV x ex hval p q (M_steps d l N) (forcedLinePos ex z0 (M_steps d l N)) =
              (1 - q) * singlePinF x ex hval p q z1 := by
            have hposM : forcedLinePos ex z0 (M_steps d l N) = z1.1 := rfl
            rw [hposM]; unfold singlePinV; exact physTrajBwd_full ex hval p _ z1
          have h0_val : singlePinV x ex hval p q 0 (forcedLinePos ex z1 0) =
              singlePinF x ex hval p q z1 := by
            have hpos0 : forcedLinePos ex z1 0 = z1.1 := by simp [forcedLinePos, cumForced]
            rw [hpos0]; unfold singlePinV
            rw [physTrajBwd_zero ex hval p _ z1]
            exact hspec.2.2.2 z1 hx2'
          have hseam : min (singlePinF x ex hval p q z1) h -
              min ((1 - q) * singlePinF x ex hval p q z1) h ≤ h / 4 := by
            have hf0 := (hspec.1 z1).1
            by_cases hfh : h ≤ singlePinF x ex hval p q z1
            · rw [min_eq_right hfh]
              have h1 : (1 - q) * h ≤ min ((1 - q) * singlePinF x ex hval p q z1) h :=
                le_min (mul_le_mul_of_nonneg_left hfh (by linarith)) (by nlinarith)
              nlinarith
            · push Not at hfh
              rw [min_eq_left hfh.le, min_eq_left (by nlinarith)]
              nlinarith
          have hmin_hi : min (singlePinV x ex hval p q m (forcedLinePos ex z1 m)) h = h :=
            min_eq_right hhigh
          have hmin_lo : min (singlePinV x ex hval p q (u.val * K_edge d l)
              (forcedLinePos ex z0 (u.val * K_edge d l))) h ≤ h / 4 :=
            le_trans (min_le_left _ _) hlow.le
          have hsum_ge : h / 2 ≤ linePosVar x ex hval p q h z0 + linePosVar x ex hval p q h z1 := by
            rw [hM_val] at ht1
            rw [h0_val] at ht2
            linarith
          by_cases hz0_hi : h / 4 ≤ linePosVar x ex hval p q h z0
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz0_hi⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by linarith⟩)
  have hc_hi : (S_hi.card : ℝ) ≤ 256 * (d : ℝ) * ((N : ℝ) * p) / h := by
    have hmarkov : (S_hi.card : ℝ) * (h / 4) ^ 2 ≤ 16 * (d : ℝ) * ((N : ℝ) * p) * h := by
      calc (S_hi.card : ℝ) * (h / 4) ^ 2
          = ∑ _z ∈ S_hi, (h / 4) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ S_hi, (linePosVar x ex hval p q h z) ^ 2 :=
            Finset.sum_le_sum fun z hz => pow_le_pow_left₀ (by linarith) (mem_filter.mp hz).2 2
        _ ≤ ∑ z : H0 ex, (linePosVar x ex hval p q h z) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ 16 * (d : ℝ) * ((N : ℝ) * p) * h := hsum_var_sq
    rw [le_div_iff₀ hh0]
    nlinarith
  have hc_hi' : S_hi'.card = S_hi.card := by
    refine Finset.card_bij (fun z _ => gFinal ex hval z)
      (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)
      (fun _ _ _ _ heq => (gFinal ex hval).injective heq)
      (fun z hz => by
        refine ⟨(gFinal ex hval)⁻¹ z, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        have hinv : gFinal ex hval ((gFinal ex hval)⁻¹ z) = z := by simp
        rw [hinv]
        exact (mem_filter.mp hz).2)
  have hc_x1 : S_x1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb; exact Subtype.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hc_x2 : S_x2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact (gFinal ex hval).injective (Subtype.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  have hcard_union : exc.card ≤ S_x1.card + S_x2.card + S_hi.card + S_hi'.card := by
    have hu1 : exc.card ≤ (S_x1 ∪ S_x2 ∪ S_hi ∪ S_hi').card := card_le_card hsub
    have hu2 : (S_x1 ∪ S_x2 ∪ S_hi ∪ S_hi').card ≤ (S_x1 ∪ S_x2 ∪ S_hi).card + S_hi'.card :=
      card_union_le (S_x1 ∪ S_x2 ∪ S_hi) S_hi'
    have hu3 : (S_x1 ∪ S_x2 ∪ S_hi).card ≤ (S_x1 ∪ S_x2).card + S_hi.card :=
      card_union_le (S_x1 ∪ S_x2) S_hi
    have hu4 : (S_x1 ∪ S_x2).card ≤ S_x1.card + S_x2.card := card_union_le S_x1 S_x2
    omega
  have hcast : (exc.card : ℝ) ≤ (S_x1.card : ℝ) + (S_x2.card : ℝ) + (S_hi.card : ℝ) + (S_hi'.card : ℝ) := by
    exact_mod_cast hcard_union
  have h1 : (S_x1.card : ℝ) ≤ 1 := by exact_mod_cast hc_x1
  have h2 : (S_x2.card : ℝ) ≤ 1 := by exact_mod_cast hc_x2
  have hhi'_r : (S_hi'.card : ℝ) = (S_hi.card : ℝ) := by exact_mod_cast hc_hi'
  have h2hi : 2 * (256 * (d : ℝ) * ((N : ℝ) * p) / h) = 512 * (d : ℝ) * ((N : ℝ) * p) / h := by ring
  linarith only [hcast, h1, h2, hhi'_r, hc_hi, h2hi]

end ExceptionalForcedLines

section HighPotentialPaths

/-- One legal forward step of a discrete high-potential spacetime path (modulo seam wrap `M → 0`). -/
def isHighStep {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) (p q h : ℝ)
    (a b : Fin (M_steps d l N + 1) × X d l) : Prop :=
  b.2 ∈ expHoles ex b.1.val ∧
  h ≤ singlePinV x ex hval p q b.1.val b.2 ∧
  ((∃ hm : a.1.val < M_steps d l N,
      b.1.val = a.1.val + 1 ∧
      ((ex.revealed ⟨a.1.val, hm⟩ ≠ none ∧ b.2 = forcedStep ex ⟨a.1.val, hm⟩ a.2) ∨
       (ex.revealed ⟨a.1.val, hm⟩ = none ∧
         (b.2 = a.2 ∨
          (a.2 = (stepEdges d l N ⟨a.1.val, hm⟩).1 ∧ b.2 = (stepEdges d l N ⟨a.1.val, hm⟩).2) ∨
          (a.2 = (stepEdges d l N ⟨a.1.val, hm⟩).2 ∧ b.2 = (stepEdges d l N ⟨a.1.val, hm⟩).1))))) ∨
   (a.1.val = M_steps d l N ∧ b.1.val = 0 ∧ a.2 ≠ x ∧ b.2 = a.2))

/-- Inductive reachability along `isHighStep` from `(0, i)`. -/
inductive HighReach {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) (p q h : ℝ) (i : X d l) :
    Fin (M_steps d l N + 1) × X d l → Prop
  | base (hi : i ∈ expHoles ex 0) (hv : h ≤ singlePinV x ex hval p q 0 i) :
      HighReach x ex hval p q h i (0, i)
  | step {a b : Fin (M_steps d l N + 1) × X d l}
      (hr : HighReach x ex hval p q h i a)
      (hs : isHighStep x ex hval p q h a b) :
      HighReach x ex hval p q h i b

theorem highReach_hole_and_ge {d l N : ℕ} {x : X d l} {ex : Exposure d l N}
    {hval : isValidExposure d l N {x} ex} {p q h : ℝ} {i : X d l}
    {s : Fin (M_steps d l N + 1) × X d l} (hr : HighReach x ex hval p q h i s) :
    s.2 ∈ expHoles ex s.1.val ∧ h ≤ singlePinV x ex hval p q s.1.val s.2 := by
  cases hr with
  | base hi hv => exact ⟨hi, hv⟩
  | step _ hs => exact ⟨hs.1, hs.2.1⟩

/-- Every `HighReach` witness unpacks to a finite concrete list of spacetime states starting at `(0, i)`
and ending at `s`, with every consecutive pair satisfying `isHighStep`. -/
theorem highReach_to_list {d l N : ℕ} {x : X d l} {ex : Exposure d l N}
    {hval : isValidExposure d l N {x} ex} {p q h : ℝ} {i : X d l}
    {s : Fin (M_steps d l N + 1) × X d l} (hr : HighReach x ex hval p q h i s) :
    ∃ L : List (Fin (M_steps d l N + 1) × X d l),
      L.head? = some (0, i) ∧
      L.getLast? = some s ∧
      (∀ z ∈ L, z.2 ∈ expHoles ex z.1.val ∧ h ≤ singlePinV x ex hval p q z.1.val z.2) ∧
      (∀ k (hk : k + 1 < L.length), isHighStep x ex hval p q h L[k] L[k + 1]) := by
  induction hr with
  | base hi hv =>
    refine ⟨[(0, i)], rfl, rfl, ?_, ?_⟩
    · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact ⟨hi, hv⟩
    · intro k hk; simp at hk
  | @step a b _ hs ih =>
    rcases ih with ⟨L, hhead, hlast, hall, hchain⟩
    refine ⟨L ++ [b], ?_, ?_, ?_, ?_⟩
    · cases L with
      | nil => simp at hhead
      | cons c rest => simpa using hhead
    · simp
    · intro z hz
      rcases List.mem_append.mp hz with hzL | hzb
      · exact hall z hzL
      · simp only [List.mem_singleton] at hzb; subst hzb; exact ⟨hs.1, hs.2.1⟩
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      by_cases hlt : k + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hchain k hlt
      · have hkeq : k + 1 = L.length := by omega
        have hklt : k < L.length := by omega
        rw [List.getElem_append_left hklt, List.getElem_append_right (by omega)]
        have hLk : L[k]'hklt = a := by
          have hgl : L.getLast? = L[L.length - 1]? := List.getLast?_eq_getElem?
          rw [hlast] at hgl
          have hlen : L.length - 1 = k := by omega
          rw [hlen, List.getElem?_eq_getElem hklt] at hgl
          exact (Option.some.inj hgl).symm
        rw [hLk]
        simpa [show k + 1 - L.length = 0 by omega] using hs

/-- §15.1 Discrete Maximum-Principle High-Potential Path Theorem:
If `i ∈ expHoles ex 0`, `i ≠ x`, `0 ≤ p ≤ 1`, `0 < q < 1`, `0 < h`, and `h < singlePinF x ex hval p q ⟨i, hi⟩`,
then `(Fin.last (M_steps d l N), x)` is `HighReach`-reachable from `(0, i)`! -/
theorem exists_highPotential_path {d l N : ℕ} (x : X d l) (ex : Exposure d l N)
    (hval : isValidExposure d l N {x} ex) {p q h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hh0 : 0 < h)
    {i : X d l} (hi : i ∈ expHoles ex 0) (hix : i ≠ x)
    (hfi : h < singlePinF x ex hval p q ⟨i, hi⟩) :
    HighReach x ex hval p q h i (Fin.last (M_steps d l N), x) := by
  have hspec := singlePinF_spec x ex hval hp0 hp1 hq0 hq1.le
  have hv0i : singlePinV x ex hval p q 0 i = singlePinF x ex hval p q ⟨i, hi⟩ := by
    unfold singlePinV
    rw [physTrajBwd_zero ex hval p _ ⟨i, hi⟩]
    exact hspec.2.2.2 ⟨i, hi⟩ hix
  have hbase : HighReach x ex hval p q h i (0, i) :=
    HighReach.base hi (by linarith)
  by_contra hnot_target
  letI : DecidablePred (HighReach x ex hval p q h i) := fun _ => Classical.dec _
  let R : Finset (Fin (M_steps d l N + 1) × X d l) := univ.filter (HighReach x ex hval p q h i)
  have hRne : R.Nonempty := ⟨(0, i), mem_filter.mpr ⟨mem_univ _, hbase⟩⟩
  obtain ⟨s₀, hs₀R, hs₀_max⟩ :=
    Finset.exists_max_image R (fun s => singlePinV x ex hval p q s.1.val s.2) hRne
  let Mmax : ℝ := singlePinV x ex hval p q s₀.1.val s₀.2
  have hMmax_ge : h < Mmax := by
    have h0le := hs₀_max (0, i) (mem_filter.mpr ⟨mem_univ _, hbase⟩)
    change singlePinV x ex hval p q 0 i ≤ Mmax at h0le
    linarith
  have hwalk : ∀ (r : ℕ) (hr : s₀.1.val + r ≤ M_steps d l N),
      ∃ y : X d l,
        HighReach x ex hval p q h i (⟨s₀.1.val + r, Nat.lt_succ_of_le hr⟩, y) ∧
        Mmax ≤ singlePinV x ex hval p q (s₀.1.val + r) y := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨s₀.2, ?_, le_rfl⟩
      have hfin : (⟨s₀.1.val + 0, Nat.lt_succ_of_le hr⟩ : Fin (M_steps d l N + 1)) = s₀.1 := Fin.ext (by simp)
      rw [hfin]; exact (mem_filter.mp hs₀R).2
    | succ r' ih =>
      intro hr
      have hr' : s₀.1.val + r' ≤ M_steps d l N := by omega
      obtain ⟨y, hyR, hyM⟩ := ih hr'
      have hm : s₀.1.val + r' < M_steps d l N := by omega
      have hyH : y ∈ expHoles ex (s₀.1.val + r') := (highReach_hole_and_ge hyR).1
      cases hrev : ex.revealed ⟨s₀.1.val + r', hm⟩ with
      | some b =>
        have hne : ex.revealed ⟨s₀.1.val + r', hm⟩ ≠ none := by rw [hrev]; simp
        obtain ⟨hy1H, hv_eq⟩ := physTrajBwd_step_revealed ex hval p
          (fun z => (1 - q) * singlePinF x ex hval p q z) (s₀.1.val + r') hm hne y hyH
        let y' := forcedStep ex ⟨s₀.1.val + r', hm⟩ y
        have hv' : Mmax ≤ singlePinV x ex hval p q (s₀.1.val + (r' + 1)) y' := by
          rw [← add_assoc]; unfold singlePinV; rw [← hv_eq]; exact hyM
        refine ⟨y', HighReach.step hyR ?_, hv'⟩
        refine ⟨by dsimp only; rw [← add_assoc]; exact hy1H,
          by dsimp only; exact le_trans hMmax_ge.le hv',
          Or.inl ⟨hm, by dsimp only; omega, Or.inl ⟨hne, rfl⟩⟩⟩
      | none =>
        have hst := physTrajBwd_step_none ex hval p
          (fun z => (1 - q) * singlePinF x ex hval p q z) (s₀.1.val + r') hm hrev
        set u1 := (stepEdges d l N ⟨s₀.1.val + r', hm⟩).1
        set u2 := (stepEdges d l N ⟨s₀.1.val + r', hm⟩).2
        have hboth := (hval.2.2 ⟨s₀.1.val + r', hm⟩).mp hrev
        have hu1H : u1 ∈ expHoles ex (s₀.1.val + r' + 1) := by rw [hst.2.1, mem_expHoles_iff]; exact hboth.1
        have hu2H : u2 ∈ expHoles ex (s₀.1.val + r' + 1) := by rw [hst.2.1, mem_expHoles_iff]; exact hboth.2
        have hvm : singlePinV x ex hval p q (s₀.1.val + r') y =
            if y = u1 then (1 - p) * singlePinV x ex hval p q (s₀.1.val + r' + 1) u1 +
                p * singlePinV x ex hval p q (s₀.1.val + r' + 1) u2
            else if y = u2 then (1 - p) * singlePinV x ex hval p q (s₀.1.val + r' + 1) u2 +
                p * singlePinV x ex hval p q (s₀.1.val + r' + 1) u1
            else singlePinV x ex hval p q (s₀.1.val + r' + 1) y := hst.2.2 y
        by_cases hy1 : y = u1
        · rw [if_pos hy1] at hvm
          have hmax : Mmax ≤ singlePinV x ex hval p q (s₀.1.val + r' + 1) u1 ∨
              Mmax ≤ singlePinV x ex hval p q (s₀.1.val + r' + 1) u2 := by
            by_contra hboth_lt; push Not at hboth_lt
            have hpos : 0 < (1 - p) * (Mmax - singlePinV x ex hval p q (s₀.1.val + r' + 1) u1) +
                p * (Mmax - singlePinV x ex hval p q (s₀.1.val + r' + 1) u2) := by
              rcases eq_or_lt_of_le hp0 with rfl | hpp
              · linarith
              · have h1 : 0 ≤ (1 - p) * (Mmax - singlePinV x ex hval p q (s₀.1.val + r' + 1) u1) :=
                  mul_nonneg (by linarith) (by linarith)
                have h2 : 0 < p * (Mmax - singlePinV x ex hval p q (s₀.1.val + r' + 1) u2) :=
                  mul_pos hpp (by linarith)
                linarith
            linarith
          rcases hmax with h1 | h2
          · refine ⟨u1, HighReach.step hyR ?_, by rw [← add_assoc]; exact h1⟩
            refine ⟨by dsimp only; rw [← add_assoc]; exact hu1H,
              by dsimp only; rw [← add_assoc]; exact le_trans hMmax_ge.le h1,
              Or.inl ⟨hm, by dsimp only; omega, Or.inr ⟨hrev, Or.inl hy1.symm⟩⟩⟩
          · refine ⟨u2, HighReach.step hyR ?_, by rw [← add_assoc]; exact h2⟩
            refine ⟨by dsimp only; rw [← add_assoc]; exact hu2H,
              by dsimp only; rw [← add_assoc]; exact le_trans hMmax_ge.le h2,
              Or.inl ⟨hm, by dsimp only; omega, Or.inr ⟨hrev, Or.inr (Or.inl ⟨hy1, rfl⟩)⟩⟩⟩
        · by_cases hy2 : y = u2
          · rw [if_neg hy1, if_pos hy2] at hvm
            have hmax : Mmax ≤ singlePinV x ex hval p q (s₀.1.val + r' + 1) u2 ∨
                Mmax ≤ singlePinV x ex hval p q (s₀.1.val + r' + 1) u1 := by
              by_contra hboth_lt; push Not at hboth_lt
              have hpos : 0 < (1 - p) * (Mmax - singlePinV x ex hval p q (s₀.1.val + r' + 1) u2) +
                  p * (Mmax - singlePinV x ex hval p q (s₀.1.val + r' + 1) u1) := by
                rcases eq_or_lt_of_le hp0 with rfl | hpp
                · linarith
                · have h1 : 0 ≤ (1 - p) * (Mmax - singlePinV x ex hval p q (s₀.1.val + r' + 1) u2) :=
                    mul_nonneg (by linarith) (by linarith)
                  have h2 : 0 < p * (Mmax - singlePinV x ex hval p q (s₀.1.val + r' + 1) u1) :=
                    mul_pos hpp (by linarith)
                  linarith
              linarith
            rcases hmax with h2 | h1
            · refine ⟨u2, HighReach.step hyR ?_, by rw [← add_assoc]; exact h2⟩
              refine ⟨by dsimp only; rw [← add_assoc]; exact hu2H,
                by dsimp only; rw [← add_assoc]; exact le_trans hMmax_ge.le h2,
                Or.inl ⟨hm, by dsimp only; omega, Or.inr ⟨hrev, Or.inl hy2.symm⟩⟩⟩
            · refine ⟨u1, HighReach.step hyR ?_, by rw [← add_assoc]; exact h1⟩
              refine ⟨by dsimp only; rw [← add_assoc]; exact hu1H,
                by dsimp only; rw [← add_assoc]; exact le_trans hMmax_ge.le h1,
                Or.inl ⟨hm, by dsimp only; omega, Or.inr ⟨hrev, Or.inr (Or.inr ⟨hy2, rfl⟩)⟩⟩⟩
          · rw [if_neg hy1, if_neg hy2] at hvm
            have hy1H : y ∈ expHoles ex (s₀.1.val + r' + 1) := by rw [hst.2.1]; exact hyH
            refine ⟨y, HighReach.step hyR ?_, by rw [← add_assoc, ← hvm]; exact hyM⟩
            refine ⟨by dsimp only; rw [← add_assoc]; exact hy1H,
              by dsimp only; rw [← add_assoc, ← hvm]; exact le_trans hMmax_ge.le hyM,
              Or.inl ⟨hm, by dsimp only; omega, Or.inr ⟨hrev, Or.inl rfl⟩⟩⟩
  have hs0_le : s₀.1.val ≤ M_steps d l N := Nat.le_of_lt_succ s₀.1.isLt
  obtain ⟨yM, hyMR, hyMM⟩ := hwalk (M_steps d l N - s₀.1.val) (by omega)
  have hfinM : (⟨s₀.1.val + (M_steps d l N - s₀.1.val), Nat.lt_succ_of_le (by omega)⟩ : Fin (M_steps d l N + 1)) =
      Fin.last (M_steps d l N) := Fin.ext (by simp [Nat.add_sub_cancel' hs0_le])
  rw [hfinM] at hyMR
  rw [Nat.add_sub_cancel' hs0_le] at hyMM
  have hyMx : yM ≠ x := fun h => hnot_target (h ▸ hyMR)
  have hyMH : yM ∈ expHoles ex 0 := by
    have h1 := (highReach_hole_and_ge hyMR).1
    dsimp only [Fin.val_last] at h1
    rw [mem_expHoles_iff, hval.2.1] at h1
    rw [mem_expHoles_iff, expBlocked_zero]
    exact h1
  have hvalM : singlePinV x ex hval p q (M_steps d l N) yM =
      (1 - q) * singlePinF x ex hval p q ⟨yM, hyMH⟩ := by
    unfold singlePinV; exact physTrajBwd_full ex hval p _ ⟨yM, hyMH⟩
  have hval0 : singlePinV x ex hval p q 0 yM = singlePinF x ex hval p q ⟨yM, hyMH⟩ := by
    unfold singlePinV
    rw [physTrajBwd_zero ex hval p _ ⟨yM, hyMH⟩]
    exact hspec.2.2.2 ⟨yM, hyMH⟩ hyMx
  have hf_gt : Mmax < singlePinV x ex hval p q 0 yM := by
    rw [hval0]
    have hf_pos : 0 < singlePinF x ex hval p q ⟨yM, hyMH⟩ := by nlinarith [hvalM, hyMM, hMmax_ge, hh0]
    nlinarith [hvalM, hyMM]
  have hy0R : HighReach x ex hval p q h i (0, yM) :=
    HighReach.step hyMR ⟨hyMH, by simp only [Fin.val_zero]; linarith, Or.inr ⟨by simp, by simp, hyMx, rfl⟩⟩
  have hle_max := hs₀_max (0, yM) (mem_filter.mpr ⟨mem_univ _, hy0R⟩)
  change singlePinV x ex hval p q 0 yM ≤ Mmax at hle_max
  linarith

end HighPotentialPaths

end Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVariancePrep
