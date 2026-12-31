import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.WeightedSummation
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.WeightedKernelD9
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LocalDensityD7Bound
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RWOffDiag
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TwoSidedTail

/-!
# Section 16.7.2 Unboxed Weighted Comparison `(D10)` & Master Upper Bound `realM_hit_univ_le`
-/

namespace TothOCW

open Finset BigOperators Matrix MeasureTheory
open scoped Classical Matrix

noncomputable section

/-! ## Section 3: Unboxing `(K ω)^j` and `(rwPeriodMat)^j` on `boxT x₀ A` -/

/-- Entrywise unboxing inequality: `extSegMat y x - extSegBox (boxT x₀ A) y x ≤ exitMass (boxT x₀ A_sub) x`
whenever `A_sub ≤ A`. -/
lemma extSegMat_sub_extSegBoxSeq_le_exitMass {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) {β A_sub A : ℝ} (hβ : 0 < β) (hAA : A_sub ≤ A)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (x₀ : Fin d → ℤ)
    (s₀ : Fin (numLayers d N)) {K : ℕ} (hK : 0 < K) (y x : Tor d L) :
    extSegMat hL hd hN β P ω s₀ K y x -
      extSegBoxSeq hL hd hN β P ω x₀ A (layDir false s₀) K y x ≤
    exitMass hL hd hN β P ω x₀ A_sub s₀ K x := by
  have hlay : layDir false s₀ = cycLayer s₀ := rfl
  rw [hlay, ← extSegBox_eq_seq]
  have hmono : extSegBox hL hd hN β P ω x₀ A_sub s₀ K y x ≤ extSegBox hL hd hN β P ω x₀ A s₀ K y x := by
    rw [extSegBox_eq_seq, extSegBox_eq_seq]
    exact extSegBoxSeq_mono_A hL hd hN hβ P ω x₀ hAA (cycLayer s₀) K y x
  have hdiff_le : extSegMat hL hd hN β P ω s₀ K y x - extSegBox hL hd hN β P ω x₀ A_sub s₀ K y x ≤
      exitMass hL hd hN β P ω x₀ A_sub s₀ K x := by
    have hnn : ∀ z : Tor d L, 0 ≤ extSegMat hL hd hN β P ω s₀ K z x - extSegBox hL hd hN β P ω x₀ A_sub s₀ K z x :=
      fun z => sub_nonneg.mpr (extSegBox_le_extSegMat hL hd hN hβ P ω x₀ A_sub s₀ K z x)
    have hsum_eq : ∑ z : Tor d L, (extSegMat hL hd hN β P ω s₀ K z x - extSegBox hL hd hN β P ω x₀ A_sub s₀ K z x) =
        exitMass hL hd hN β P ω x₀ A_sub s₀ K x := by
      rw [Finset.sum_sub_distrib, (extSegMat_doubly_stoch hL hd hN hβ P ω s₀ K).2.2 x]
      unfold exitMass; congr 1
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro z _ hz
      exact extSegBox_zero_of_not_mem_boxT_left hL hd hN β P ω x₀ A_sub s₀ hK hz
    rw [← hsum_eq]
    exact Finset.single_le_sum (fun z _ => hnn z) (Finset.mem_univ y)
  linarith

/-! ## Section 6: Master Upper Bound `realM {x, y} x y flag Set.univ ≤ G x y + C_up * G x y * err` -/

set_option maxHeartbeats 2700000 in
/-- Master §16.7.2 upper bound: for `d ≥ 3`, there exist `b₀ > 1` and `C_up > 0` such that
for all `β ≥ b₀`, `x ≠ y` with `J ≤ D`, and both `flag : Bool`,
`realM {x, y} x y flag Set.univ ≤ G x y + C_up * G x y * err`. -/
theorem realM_hit_univ_le {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ b₀ C_up : ℝ, 1 < b₀ ∧ 0 < C_up ∧
      ∀ {β : ℝ}, b₀ ≤ β →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
          (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ),
        (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
        (∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card)) →
        (∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
          (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
          (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
            ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
        ∀ π : ℝ → Ω → Equiv.Perm (Fin d → ℤ),
        (∀ t z, Measurable (fun ω => π t ω z)) →
        (∀ t : ℝ, 0 ≤ t → t ≤ β →
          μ {ω | ¬ (∀ u v, π t ω u = v ↔
            (∃ a : ℝ, a ≤ t ∧
              Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
                p.1 < r.1 ∧
                (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
                ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, u) (a, v) ∧
              ∀ e, touchesZ e v → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
        ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
          (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ),
        (∀ i s, Measurable (Nproc i s)) →
        (∀ i ξ, Nproc i 0 ξ = 0) →
        (∀ (m : ℕ) (e : Fin m → (Fin d × Bool)) (a b : Fin m → ℝ) (k : Fin m → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i) →
          (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
          (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
            ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
        ∀ (x y : Fin d → ℤ), x ≠ y →
          let s : ℝ := (d : ℝ) / 2
          let D : ℝ := β ^ (s - 1)
          let J : ℝ := 1 + (∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2) / β
          let u : ℝ := J / D
          let err : ℝ := if s < 2 then u ^ (s - 1) else if s = 2 then u * (1 - Real.log u) else u
          let G := ∑' i : ℕ, (ν {ξ | (fun c : Fin d => x c +
            (Nproc (c, true) (((i : ℝ) + 1) * β) ξ : ℤ) - (Nproc (c, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal
          J ≤ D →
          ∀ (flag : Bool),
            let orbit := fun ω k (z : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
            let hit := fun ω (T : Finset (Fin d → ℤ)) (u v : Fin d → ℤ) (j : ℕ) =>
              0 < j ∧ orbit ω j u = v ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k u ∉ T
            let free := fun ω (z : Fin d → ℤ) => ∀ k : ℕ, 0 < k → orbit ω k z ≠ z
            (μ {ω | (flag = true → free ω x) ∧ ∃ j, hit ω {x, y} x y j}).toReal ≤ G + C_up * G * err := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  let s : ℝ := (d : ℝ) / 2
  have hs_ge : (3 : ℝ) / 2 ≤ s := by dsimp only [s]; linarith
  -- Step 1: Extract `bt` and choose `C_A` large enough for BOTH `bt.A₀_all`, `4 * bt.C_prop + 4`, and `10`:
  obtain ⟨bt, hD7_for_CA⟩ := goodExposureD7_exists_bound hd3
  let C_A : ℝ := max (4 * bt.C_prop + 4) (max bt.A₀_all 10)
  have hCA1 : 1 ≤ C_A := by
    have : (10 : ℝ) ≤ C_A := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hCA_all : bt.A₀_all ≤ C_A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCA_prop : bt.C_prop ≤ C_A := by
    have h1 : 4 * bt.C_prop + 4 ≤ C_A := le_max_left _ _
    have := bt.hC_prop; linarith
  have hCA_4prop : 4 * bt.C_prop + 4 ≤ C_A := le_max_left _ _
  obtain ⟨B_d7, C₁, C_loc, C_far, c_far, ξ_far, C_d7, C_fail,
    hBd7_ge1, hC₁, hCloc, hCfar, hcfar, hξfar, hCd7, hCfail, hD7_pkg⟩ := hD7_for_CA hCA1
  -- Step 2: Obtain `(D8)` moments for `pReq = d`:
  obtain ⟨B_d8, C_D8, hBd8_ge16, hCD8_pos, hD8_pkg⟩ :=
    displacement_moments_D8 bt hCA1 hCd7 d (by omega)
  -- Step 3: Obtain `green_two_sided_bounds`:
  obtain ⟨b_G, c_G, C_G, hbG1, hcG, hCG, hGreen⟩ := green_two_sided_bounds hd3
  -- Step 4: Exponential absorption bounds for `exit_j`, `exit_n`, and `C_far * exp(-c_far * (C_A * β)^ξ_far)`:
  have hExpExit : ∃ B_ex : ℝ, 16 ≤ B_ex ∧ ∀ {β : ℝ}, B_ex ≤ β →
      (4 * (C_A + 1) * β ^ s) ^ (d + 2) * Real.exp (-bt.c_prop * β) ≤ β ^ (-2 * s ^ 2) := by
    obtain ⟨C_e, hCe, he⟩ := exists_C_exp_neg_rpow_le bt.hc_prop (show (0 : ℝ) < 1 by norm_num)
      (show 0 ≤ (d + 2 : ℝ) * s + 2 * s ^ 2 + 1 by positivity)
    let K_ex : ℝ := (4 * (C_A + 1)) ^ (d + 2) * C_e
    refine ⟨max 16 (K_ex + 1), le_max_left _ _, ?_⟩
    intro β hβ
    have hβ1 : 1 ≤ β := by linarith [le_max_left (16 : ℝ) (K_ex + 1)]
    have hβ0 : 0 < β := by linarith
    have h1 := he β hβ1
    rw [Real.rpow_one] at h1
    have hK_le : K_ex ≤ β := by linarith [le_max_right (16 : ℝ) (K_ex + 1)]
    calc (4 * (C_A + 1) * β ^ s) ^ (d + 2) * Real.exp (-bt.c_prop * β)
        = (4 * (C_A + 1)) ^ (d + 2) * ((β ^ s) ^ (d + 2) * Real.exp (-bt.c_prop * β)) := by rw [mul_pow]; ring
      _ ≤ (4 * (C_A + 1)) ^ (d + 2) * ((β ^ s) ^ (d + 2) * (C_e * β ^ (-((d + 2 : ℝ) * s + 2 * s ^ 2 + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = K_ex * (β ^ ((d + 2 : ℝ) * s) * β ^ (-((d + 2 : ℝ) * s + 2 * s ^ 2 + 1))) := by
          dsimp only [K_ex]
          rw [← Real.rpow_natCast (β ^ s) (d + 2), ← Real.rpow_mul hβ0.le]
          push_cast; ring
      _ ≤ β ^ (1 : ℝ) * (β ^ ((d + 2 : ℝ) * s) * β ^ (-((d + 2 : ℝ) * s + 2 * s ^ 2 + 1))) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = β ^ (-2 * s ^ 2) := by
          rw [← mul_assoc, ← Real.rpow_add hβ0, ← Real.rpow_add hβ0]; congr 1; ring
  obtain ⟨B_ex, hBex16, hExit_absorb⟩ := hExpExit
  have hExpFar1 : ∃ B_f1 : ℝ, 16 ≤ B_f1 ∧ ∀ {β : ℝ}, B_f1 ≤ β →
      C_far * Real.exp (-c_far * (C_A * β) ^ ξ_far) ≤ β ^ (-2 * s ^ 2) := by
    have hc_eff : 0 < c_far * C_A ^ ξ_far := mul_pos hcfar (Real.rpow_pos_of_pos (by linarith) _)
    obtain ⟨C_e, hCe, he⟩ := exists_C_exp_neg_rpow_le hc_eff hξfar (show 0 ≤ 2 * s ^ 2 + 1 by positivity)
    refine ⟨max 16 (C_far * C_e + 1), le_max_left _ _, ?_⟩
    intro β hβ
    have hβ1 : 1 ≤ β := by linarith [le_max_left (16 : ℝ) (C_far * C_e + 1)]
    have hβ0 : 0 < β := by linarith
    have hrew : -c_far * (C_A * β) ^ ξ_far = -(c_far * C_A ^ ξ_far) * β ^ ξ_far := by
      rw [Real.mul_rpow (by linarith) hβ0.le]; ring
    rw [hrew]
    have hK_le : C_far * C_e ≤ β := by linarith [le_max_right (16 : ℝ) (C_far * C_e + 1)]
    calc C_far * Real.exp (-(c_far * C_A ^ ξ_far) * β ^ ξ_far)
        ≤ C_far * (C_e * β ^ (-(2 * s ^ 2 + 1))) := mul_le_mul_of_nonneg_left (he β hβ1) hCfar.le
      _ = (C_far * C_e) * β ^ (-(2 * s ^ 2 + 1)) := by ring
      _ ≤ β ^ (1 : ℝ) * β ^ (-(2 * s ^ 2 + 1)) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = β ^ (-2 * s ^ 2) := by rw [← Real.rpow_add hβ0]; congr 1; ring
  obtain ⟨B_f1, hBf1_16, hFar1_absorb⟩ := hExpFar1
  -- Assemble constants:
  let B_p0 : ℝ := bt.fc.p₀_sp ^ (-(10 : ℝ) / 9)
  let B_box : ℝ := max (2 * (d : ℝ) + 4) (bt.A₀_nash + 4)
  let b₀ : ℝ := max (max (max B_d7 B_d8) (max b_G B_ex)) (max (max B_f1 B_p0) (max B_box 16))
  have hb0_ge16 : 16 ≤ b₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hb0_gt1 : 1 < b₀ := by linarith
  -- Constants for the final `C_up`:
  let C_wt : ℝ := ((1 + 4 * (d : ℝ)) + C_D8) ^ d
  let C_pt : ℝ := 2 * (2 : ℝ) ^ d * C_wt * bt.C_pt * (3 : ℝ) ^ s
  let C_d9 : ℝ := 48 * (d : ℝ) * (2 : ℝ) ^ d * C_wt ^ 2 * C₁
  let C_d10 : ℝ := 2 * C_pt * (3 : ℝ) ^ s * C_d9
  let C_sum : ℝ := (8 * (d : ℝ)) ^ s + (4 + 2 / ((d : ℝ) / 2 - 2 + 1) + 4)
  let C_tail_d : ℝ := (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) ^ 2
  let C_err_all : ℝ := C_d10 * C_sum + 2 * C_fail + 4 + 4 + 44 * (C_loc * C_A ^ d + 1) + C_tail_d * (2 : ℝ) ^ (s - 1) + 1
  let C_up : ℝ := C_err_all / c_G
  have hCsum_pos : 0 < C_sum := by
    dsimp only [C_sum]
    have : (0 : ℝ) < (d : ℝ) / 2 - 2 + 1 := by linarith
    positivity
  have hCup_pos : 0 < C_up := by
    have := bt.hC_pt; have := bt.fc.hC_dual
    dsimp only [C_up, C_err_all, C_d10, C_pt, C_d9, C_wt, C_tail_d]; positivity
  refine ⟨b₀, C_up, hb0_gt1, hCup_pos, ?_⟩
  intro β hβ Ω _ μ _ bells hbells_ran hcount_m hcount_law π hπm hπdef
    Ξ _ ν _ Nproc hNm hN0 hNlaw x y hxy _s D J u err G hJD flag orbit hit free
  have hβ16 : 16 ≤ β := hb0_ge16.trans hβ
  have hβ1 : 1 ≤ β := by linarith only [hβ16]
  have hβ0 : 0 < β := by linarith only [hβ16]
  have hβ_d7 : B_d7 ≤ β := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ
  have hβ_d8 : B_d8 ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ
  have hβ_G : b_G ≤ β := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ
  have hβ_ex : B_ex ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ
  have hβ_f1 : B_f1 ≤ β := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβ
  have hβ_p0 : B_p0 ≤ β := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβ
  have hβ_box : B_box ≤ β := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hβ
  have hp_le_p0 : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp := by
    have hBp0_pos : 0 < B_p0 := Real.rpow_pos_of_pos bt.fc.hp₀_pos _
    have h1 := (Real.rpow_le_rpow_iff_of_neg hβ0 hBp0_pos (by norm_num : (-(9 : ℝ) / 10) < 0)).mpr hβ_p0
    have h2 : B_p0 ^ (-(9 : ℝ) / 10) = bt.fc.p₀_sp := by
      unfold B_p0; rw [← Real.rpow_mul bt.fc.hp₀_pos.le]; norm_num
    linarith only [h1, h2]
  have hD_ge4 : 4 ≤ D := by
    have h1 : (16 : ℝ) ^ ((1 : ℝ) / 2) ≤ β ^ (s - 1) := by
      calc (16 : ℝ) ^ ((1 : ℝ) / 2) ≤ β ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hβ16 (by norm_num)
        _ ≤ β ^ (s - 1) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hs_ge])
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
      rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h16.symm.le.trans h1
  have hD0 : 0 < D := by linarith only [hD_ge4]
  have hR2_nn : 0 ≤ ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hJ_ge1 : 1 ≤ J := by dsimp only [J]; linarith only [div_nonneg hR2_nn hβ0.le]
  have hJ0 : 0 < J := by linarith only [hJ_ge1]
  have hu0 : 0 < u := div_pos hJ0 hD0
  have hu1 : u ≤ 1 := (div_le_one hD0).mpr hJD
  have hu_err := u_and_u_rpow_le_err hd3 hu0 hu1
  have herr_pos : 0 < err := lt_of_lt_of_le hu0 hu_err.1
  -- Set `n := Nat.floor D` (`4 ≤ n`, `D / 2 ≤ n ≤ D`):
  let n : ℕ := Nat.floor D
  have hn_ge4 : 4 ≤ n := Nat.le_floor hD_ge4
  have hn_ge1 : 1 ≤ n := by omega
  have hn_le_D : (n : ℝ) ≤ D := Nat.floor_le hD0.le
  have hD_le_2n : D / 2 ≤ (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one D
    dsimp only [n]; linarith only [hD_ge4,hlt]
  -- Compare `G` with `β^(-s) * J^(1 - s)` and `β^(-s) * D^(1 - s)`:
  have hG_eq : G = ∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (y - x) := by
    dsimp only [G]; apply tsum_congr; intro i
    have hset : {ξ | (fun c : Fin d => x c + (Nproc (c, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
          (Nproc (c, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y} =
        {ξ | rwInc Nproc 0 (((i : ℝ) + 1) * β) ξ = y - x} := by
      ext ξ; simp only [Set.mem_setOf_eq, rwInc, hN0, Nat.sub_zero, Nat.cast_zero, sub_zero, funext_iff, Pi.sub_apply]
      constructor <;> intro h c <;> linarith only [h c]
    rw [hset]
    rw [rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl (by positivity) (y - x), sub_zero]
  have hrad_sq : TothGreen.radius (y - x) ^ 2 = ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 := by
    unfold TothGreen.radius
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    apply Finset.sum_congr rfl; intro i _; simp only [Pi.sub_apply, Int.cast_sub]; ring
  have hG_lo : c_G * β ^ (-s) * J ^ (1 - s) ≤ G := by
    rw [hG_eq]; have h := (hGreen hβ_G (y - x)).2.1
    simpa [J, s, hrad_sq] using h
  have hG_pos : 0 < G := lt_of_lt_of_le (by positivity) hG_lo
  have hD_le_Jerr : β ^ (-s) * D ^ (1 - s) ≤ β ^ (-s) * J ^ (1 - s) * err := by
    have h1 : D ^ (1 - s) = J ^ (1 - s) * u ^ (s - 1) := by
      dsimp only [u]; rw [Real.div_rpow hJ0.le hD0.le, mul_div_assoc', ← Real.rpow_add hJ0,
        show (1 - s) + (s - 1) = 0 by ring, Real.rpow_zero, one_div, ← Real.rpow_neg hD0.le]
      congr 1; ring
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_err.2 (Real.rpow_nonneg hJ0.le _)) (by positivity)
  have hβ_exp_le_D : β ^ (s - 2 * s ^ 2) ≤ β ^ (-s) * D ^ (1 - s) := by
    have hD_pow : β ^ (-s) * D ^ (1 - s) = β ^ (-s ^ 2 + s - 1) := by
      dsimp only [D]; rw [← Real.rpow_mul hβ0.le, ← Real.rpow_add hβ0]; congr 1; ring
    rw [hD_pow]
    exact Real.rpow_le_rpow_of_exponent_le hβ1 (by nlinarith only [hs_ge])
  have hβ_2s2_le_D : β ^ (-2 * s ^ 2) ≤ β ^ (-s) * D ^ (1 - s) :=
    (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hs_ge])).trans hβ_exp_le_D
  -- First note `realM {x, y} x y flag Set.univ ≤ P(hitPairEvent π β x y)`:
  have hM_le_hit : (μ {ω | (flag = true → free ω x) ∧ ∃ j, hit ω {x, y} x y j}).toReal ≤
      (μ {ω | hitPairEvent π β x y ω}).toReal := by
    apply ENNReal.toReal_mono (measure_ne_top μ _); apply measure_mono
    rintro ω ⟨_, j, hj0, hjy, hmin⟩
    refine ⟨j, hj0, hjy, fun m hm1 hm2 => ?_⟩
    have hnot := hmin m hm1 hm2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hnot
  -- Choose coupling tolerance `δ = (1 / 4) * β^(-s) * J^(1 - s) * err`:
  let δ : ℝ := (1 / 4) * (β ^ (-s) * J ^ (1 - s) * err)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨q, L_coup, hq0, hq_le, _, hCoup⟩ :=
    exists_two_point_hit_coupling bt.hd hβ0 Ω μ bells hbells_ran hcount_m hcount_law π hπm hπdef
      x y hδ_pos (q_max := 1 / 2) (by norm_num) (by norm_num)
  have hq1 : q < 1 := by linarith only [hq_le]
  obtain ⟨L₀_d7, _, hAtL⟩ := hD7_pkg hβ1 hβ_d7 hq0 hq1
  -- Choose sufficiently large even `L`:
  let A_big : ℝ := C_A * β ^ s
  let A : ℝ := A_big - 2 * (d : ℝ)
  let A_n : ℝ := (n : ℝ) * (C_A * β)
  let tail_n : ℝ := β ^ (-s) * (n : ℝ) ^ (1 - s)
  have htail_pos : 0 < tail_n := by dsimp only [tail_n]; positivity
  let L_req_xy : ℝ := 4 * ((Finset.univ.sup (fun i : Fin d => (y i - x i).natAbs) : ℕ) : ℝ) + 4
  let L_req_abs : ℝ := (1 / (Real.sqrt q * Real.sqrt tail_n)) ^ (1 / s) + 1
  let L_req_disc : ℝ := ((2 * n : ℝ) ^ 2 * (d : ℝ) * (4 * β)) / δ + 1
  let L_req : ℝ := max (max L₀_d7 L_coup) (max (max L_req_xy L_req_abs) (max L_req_disc (100 * (A_n + 1) + 4)))
  let L_raw : ℕ := max (Nat.ceil L_req) 2
  let L : ℕ := 2 * L_raw
  have hL_ev : Even L := ⟨L_raw, by omega⟩
  have hL4 : 4 ≤ L := by omega
  haveI : NeZero L := ⟨by omega⟩
  have hL_ge : L_req ≤ (L : ℝ) := by
    have h1 : L_req ≤ (L_raw : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ 2)
    have h2 : (L_raw : ℝ) ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith only [show (0:ℝ) ≤ L_raw by positivity]
    exact h1.trans h2
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL_d7 : L₀_d7 ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge
  have hL_coup : L_coup ≤ (L : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge
  have hLA_n : 100 * (A_n + 1) ≤ (L : ℝ) := by
    have := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hL_ge
    linarith only [this]
  have hxyL : ∀ i : Fin d, 2 * (y i - x i).natAbs ≤ L := by
    intro i
    have h1 : (y i - x i).natAbs ≤ Finset.univ.sup (fun c : Fin d => (y c - x c).natAbs) :=
      Finset.le_sup (f := fun c : Fin d => (y c - x c).natAbs) (Finset.mem_univ i)
    have h2 : L_req_xy ≤ (L : ℝ) :=
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hL_ge
    have h3 : (2 * (y i - x i).natAbs : ℝ) ≤ (L : ℝ) := by
      have h1R : ((y i - x i).natAbs : ℝ) ≤ ((Finset.univ.sup (fun c : Fin d => (y c - x c).natAbs) : ℕ) : ℝ) := by
        exact_mod_cast h1
      dsimp only [L_req_xy] at h2; linarith only [h2,h1R,show (0:ℝ) ≤ (y i - x i).natAbs by positivity]
    exact_mod_cast h3
  have hL_absorb : (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤ Real.sqrt tail_n := by
    have h1 : (1 / (Real.sqrt q * Real.sqrt tail_n)) ^ (1 / s) ≤ (L : ℝ) := by
      have := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hL_ge
      dsimp only [L_req_abs] at this; linarith only [this]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith only [hs_ge] : 0 ≤ s)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith only [hs_ge] : s ≠ 0), Real.rpow_one] at h2
    rw [neg_div, Real.rpow_neg hL_pos.le, div_le_iff₀ (Real.sqrt_pos.mpr hq0)]
    have h3 : (L : ℝ) ^ (-s) = ((L : ℝ) ^ s)⁻¹ := Real.rpow_neg hL_pos.le s
    rw [show (L : ℝ) ^ s = (L : ℝ) ^ ((d : ℝ) / 2) by rfl] at h2
    have h4 : 1 / (Real.sqrt q * Real.sqrt tail_n) ≤ (L : ℝ) ^ ((d : ℝ) / 2) := h2
    have hu := (div_le_iff₀ (by positivity : 0 < Real.sqrt q * Real.sqrt tail_n)).mp h4
    rw [← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    linarith only [hu]




  have hL_disc : (2 * n : ℝ) ^ 2 * (d : ℝ) * (4 * β / (L : ℝ)) ≤ δ := by
    have h1 : ((2 * n : ℝ) ^ 2 * (d : ℝ) * (4 * β)) / δ ≤ (L : ℝ) := by
      have := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hL_ge
      dsimp only [L_req_disc] at this; linarith only [this]
    rw [div_le_iff₀ hδ_pos] at h1
    rw [← mul_div_assoc, div_le_iff₀ hL_pos]; linarith only [h1]
  -- Choose sufficiently large `N` divisible by 6:
  obtain ⟨N₀_d7, _, hAtN⟩ := hAtL hL_ev hL_d7
  obtain ⟨N_coup, _, hNc⟩ := hCoup hL_ev hL_coup
  let N_req_d8 : ℝ := 16 * (d : ℝ) ^ 2 * β ^ (s + 1)
  let N_req_tail : ℝ := 44 * (d : ℝ) * (L : ℝ) ^ d * β / δ + 1
  let N_req_disc : ℝ := ((2 * n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2)) / δ + 1
  let N_req : ℝ := max (max N₀_d7 N_coup) (max N_req_d8 (max N_req_tail N_req_disc))
  let N_raw : ℕ := max (Nat.ceil N_req) 1
  let N : ℕ := 6 * N_raw
  have hN : 0 < N := by omega
  have hN6 : 6 ∣ N := ⟨N_raw, rfl⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge : N_req ≤ (N : ℝ) := by
    have h1 : N_req ≤ (N_raw : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ 1)
    have h2 : (N_raw : ℝ) ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith only [show (0:ℝ) ≤ N_raw by positivity]
    exact h1.trans h2
  have hN_d7 : N₀_d7 ≤ (N : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN_ge
  have hN_coup : N_coup ≤ (N : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN_ge
  have hN_d8 : max (8 * (d : ℝ) * β) (16 * (d : ℝ) ^ 2 * β ^ (s + 1)) ≤ (N : ℝ) := by
    apply max_le
    · have h1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
      have h2 : β ≤ β ^ (s + 1) := by
        conv_lhs => rw [← Real.rpow_one β]
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hs_ge])
      have h3 : 8 * (d : ℝ) * β ≤ 16 * (d : ℝ) ^ 2 * β ^ (s + 1) := by
        linarith only [mul_le_mul h1 h2 hβ0.le (sq_nonneg _), mul_nonneg (Nat.cast_nonneg d) hβ0.le]
      exact h3.trans ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hN_ge)
    · exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans hN_ge
  have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_d8
  have hN_tail_err : 44 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ)) ≤ δ := by
    have h1 : 44 * (d : ℝ) * (L : ℝ) ^ d * β / δ ≤ (N : ℝ) := by
      have := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hN_ge
      dsimp only [N_req_tail] at this; linarith only [this]
    rw [div_le_iff₀ hδ_pos] at h1
    rw [mul_div_assoc', div_le_iff₀ hN_pos]; linarith only [h1]
  have hN_disc : (2 * n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ)) ≤ δ := by
    have h1 : ((2 * n : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2)) / δ ≤ (N : ℝ) := by
      have := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hN_ge
      dsimp only [N_req_disc] at this; linarith only [this]
    rw [div_le_iff₀ hδ_pos] at h1
    rw [← mul_div_assoc, div_le_iff₀ hN_pos]; linarith only [h1]
  -- Extract all finite-torus guarantees at `(L, N)`:
  obtain ⟨hLA_big, hBoot_all, hEq18, hBlk1, hRegAll, hD7_fail⟩ := hAtN hN hN6 hN_d7
  let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos bt.hd hN⟩
  let T₀ : Finset (Tor d L) := {redT x, redT y}
  let P := softPins d L N ∪ testPins s₀ T₀
  have hTne : T₀.Nonempty := ⟨redT x, by simp [T₀]⟩
  have hTcard : T₀.card ≤ 2 := Finset.card_le_two
  have hRet2 : ∀ (s_l : Fin (numLayers d N)) (T : Finset (Tor d L)), T.Nonempty → T.card ≤ 2 →
      returnRate hL_ev bt.hd hN β q s_l T ≤ C₁ * β ^ (-s) := by
    intro s_l T hT hTc
    have h1 := hEq18 s_l T hT hTc
    have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        dirichletT hL_ev bt.hd hN β q s_l T ω
          ((mkKilledData hL_ev bt.hd hN hβ0 hq0 hq1 s_l T hT ω).f - etaT T)) := by
      apply cfgExp_nonneg hβ0 hN hq0.le hq1.le; intro ω
      refine le_trans ?_ ((mkKilledData hL_ev bt.hd hN hβ0 hq0 hq1 s_l T hT ω).hD_coercive _)
      exact mul_nonneg hq0.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    linarith only [h1,hD_nn]
  -- Step 5: Apply upper-bound-only `2n`-step decomposition at `m = 2 * n`:
  have hstep1 := cfgProb_nextPin_le_sum_Kext_add_tail hL_ev bt.hd hN hβ0 hq0 hq1 s₀ T₀ hTne
    (x := redT x) (y := redT y) (by simp [T₀]) (by simp [T₀]) (2 * n)
  -- Step 6: Bound the delayed tail `cfgExp (ipT (U^(2n) *ᵥ etaT T₀) f)`:
  let regErr_n : ℝ := (C_loc * C_A ^ d + 1) * β ^ (-2 * s ^ 2)
  have hAn_le_Abig : A_n ≤ A_big := by
    dsimp only [A_n, A_big]
    calc (n : ℝ) * (C_A * β) ≤ D * (C_A * β) := mul_le_mul_of_nonneg_right hn_le_D (by positivity)
      _ = C_A * (β ^ (s - 1) * β ^ (1 : ℝ)) := by dsimp only [D]; rw [Real.rpow_one]; ring
      _ = C_A * β ^ s := by rw [← Real.rpow_add hβ0]; congr 2; ring
  have hAn_ge : C_A * β ≤ A_n := by
    dsimp only [A_n]; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn_ge1)
  have hReg_n : ∀ (z₀ : Fin d → ℤ) (s_l : Fin (numLayers d N)),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => ¬ regSliceZ bt.fc.Mstar
          (liftBlocked (L := L) z₀ (blockedAtLayer hL_ev bt.hd hN P s_l ω)) z₀ A_n) ≤ regErr_n := by
    intro z₀ s_l
    have hsub_B : ∀ ω, blockedAtLayer hL_ev bt.hd hN P s_l ω ⊆ blockedEAt hL_ev bt.hd hN s_l ω :=
      fun ω => blockedAtLayer_subset_blockedEAt hL_ev bt.hd hN s₀ s_l T₀ ω
    have h1 := hRegAll s_l (blockedAtLayer hL_ev bt.hd hN P s_l) hsub_B z₀
      (show 1 ≤ A_n by nlinarith only [hCA1, hβ1, hAn_ge]) hLA_n
    refine h1.trans ?_
    have hloc : C_loc * A_n ^ d * β ^ (-((d : ℝ) ^ 2)) ≤ C_loc * C_A ^ d * β ^ (-2 * s ^ 2) := by
      have hpow : A_n ^ d ≤ C_A ^ d * β ^ (2 * s ^ 2) := by
        calc A_n ^ d ≤ (C_A * β ^ s) ^ d := pow_le_pow_left₀ (by positivity) hAn_le_Abig d
          _ = C_A ^ d * (β ^ s) ^ d := mul_pow _ _ _
          _ = C_A ^ d * β ^ (2 * s ^ 2) := by
              rw [← Real.rpow_natCast (β ^ s) d, ← Real.rpow_mul hβ0.le]
              congr 2; dsimp only [s]; ring
      have h4s : -((d : ℝ) ^ 2) = -(4 * s ^ 2) := by dsimp only [s]; ring
      rw [h4s]
      calc C_loc * A_n ^ d * β ^ (-(4 * s ^ 2))
          ≤ C_loc * (C_A ^ d * β ^ (2 * s ^ 2)) * β ^ (-(4 * s ^ 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCloc.le) (by positivity)
        _ = C_loc * C_A ^ d * (β ^ (2 * s ^ 2) * β ^ (-(4 * s ^ 2))) := by ring
        _ = C_loc * C_A ^ d * β ^ (-2 * s ^ 2) := by rw [← Real.rpow_add hβ0]; congr 2; ring
    have hfar : C_far * Real.exp (-c_far * A_n ^ ξ_far) ≤ β ^ (-2 * s ^ 2) := by
      have hle : C_far * Real.exp (-c_far * A_n ^ ξ_far) ≤ C_far * Real.exp (-c_far * (C_A * β) ^ ξ_far) := by
        apply mul_le_mul_of_nonneg_left _ hCfar.le
        apply Real.exp_le_exp.mpr
        have hp := Real.rpow_le_rpow (by positivity) hAn_ge hξfar.le
        nlinarith only [hp, hcfar]
      exact hle.trans (hFar1_absorb hβ_f1)
    dsimp only [regErr_n]; linarith only [hloc,hfar]
  have hTail2 := two_sided_delayed_tail_ineqs (regErr_n := regErr_n) bt hL_ev hN hN6 hβ1 hq0 hq1 hN_big hCA_all hCA_prop
    hp_le_p0 hBoot_all s₀ T₀ hTne hTcard n hn_ge1 hLA_n (by dsimp only [regErr_n]; positivity)
    hReg_n (by simpa only [neg_div,tail_n,s] using hL_absorb)
  have hTail_le : cfgExp (L := L) (N := N) (hd := bt.hd) β q
      (fun ω => ipT (((Uext hL_ev bt.hd hN β q s₀ T₀ ω) ^ (2 * n)) *ᵥ etaT T₀)
        ((mkKilledData hL_ev bt.hd hN hβ0 hq0 hq1 s₀ T₀ hTne ω).f)) ≤
      (4 + 44 * (C_loc * C_A ^ d + 1) + C_tail_d * (2 : ℝ) ^ (s - 1)) * (β ^ (-s) * D ^ (1 - s)) + δ := by
    have hElim := delayed_tail_elim hTail2.1 hTail2.2.2.1 hTail2.2.2.2
    have hsq_b : ((Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n) ^ 2 =
        C_tail_d * tail_n := by
      rw [mul_pow, Real.sq_sqrt htail_pos.le]
    rw [neg_div, show (d : ℝ) / 2 = s from rfl, show β ^ (-s) * (n : ℝ) ^ (1 - s) = tail_n from rfl, hsq_b] at hElim
    have hexit_n_le : (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β) ≤
        β ^ (-2 * s ^ 2) := by
      have h1 : ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ≤ 4 * (C_A + 1) * β ^ s := by
        have hfl : (Nat.floor A_n : ℝ) ≤ A_n := Nat.floor_le (by positivity)
        have hβs : 1 ≤ β ^ s := Real.one_le_rpow hβ1 (by positivity)
        push_cast; dsimp only [A_big] at hAn_le_Abig; linarith only [hfl,hβs,hAn_le_Abig,show 0 ≤ A_n by positivity]
      have h2 : (n : ℝ) ≤ 4 * (C_A + 1) * β ^ s := by
        have hDs : D ≤ β ^ s := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hs_ge])
        nlinarith only [hn_le_D, hCA1, hDs, Real.rpow_pos_of_pos hβ0 s]
      have h3 : (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d ≤ (4 * (C_A + 1) * β ^ s) ^ (d + 2) := by
        have hge1 : 1 ≤ 4 * (C_A + 1) * β ^ s := by
          have : 1 ≤ β ^ s := Real.one_le_rpow hβ1 (by positivity)
          nlinarith only [this, hCA1]
        calc (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d
            ≤ (4 * (C_A + 1) * β ^ s) * (4 * (C_A + 1) * β ^ s) ^ d :=
              mul_le_mul h2 (pow_le_pow_left₀ (by positivity) h1 d) (by positivity) (by positivity)
          _ = (4 * (C_A + 1) * β ^ s) ^ (d + 1) := by rw [pow_succ']
          _ ≤ (4 * (C_A + 1) * β ^ s) ^ (d + 2) := pow_le_pow_right₀ hge1 (by omega)
      exact (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans (hExit_absorb hβ_ex)
    have htail_D : tail_n ≤ (2 : ℝ) ^ (s - 1) * (β ^ (-s) * D ^ (1 - s)) := by
      dsimp only [tail_n]
      have hnp : (n : ℝ) ^ (1 - s) ≤ (D / 2) ^ (1 - s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hD_le_2n (by linarith only [hs_ge])
      rw [Real.div_rpow hD0.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(1 - s) = s - 1 by ring] at hnp
      calc β ^ (-s) * (n : ℝ) ^ (1 - s)
          ≤ β ^ (-s) * (D ^ (1 - s) * (2 : ℝ) ^ (s - 1)) := mul_le_mul_of_nonneg_left hnp (by positivity)
        _ = (2 : ℝ) ^ (s - 1) * (β ^ (-s) * D ^ (1 - s)) := by ring
    have h1 := hElim
    have h2 : 4 * (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β) ≤
        4 * (β ^ (-s) * D ^ (1 - s)) := by
      have := hexit_n_le.trans hβ_2s2_le_D; linarith only [this]
    have h3 : 44 * regErr_n ≤ 44 * (C_loc * C_A ^ d + 1) * (β ^ (-s) * D ^ (1 - s)) := by
      dsimp only [regErr_n]
      have hnn : 0 ≤ C_loc * C_A ^ d + 1 := by positivity
      linarith only [mul_le_mul_of_nonneg_left hβ_2s2_le_D hnn]
    have h4 : C_tail_d * tail_n ≤ C_tail_d * (2 : ℝ) ^ (s - 1) * (β ^ (-s) * D ^ (1 - s)) := by
      have hCt_nn : 0 ≤ C_tail_d := sq_nonneg _
      linarith only [mul_le_mul_of_nonneg_left htail_D hCt_nn]
    linarith only [h1, h2, h3, h4, hN_tail_err]
  -- Step 7: Bound `∑_{j=1}^{2n} cfgExp ((K ω)^j (redT y) (redT x))` via `(D10)` + exit + fail + `RWOffDiag`:
  have hA_ge_2d : 2 * (d : ℝ) + 4 ≤ A_big := by
    have h1 : 2 * (d : ℝ) + 4 ≤ β := (le_max_left _ _).trans hβ_box
    have h2 : β ≤ β ^ s := Real.self_le_rpow_of_one_le hβ1 (by linarith only [hs_ge])
    exact (h1.trans h2).trans (le_mul_of_one_le_left (by positivity) hCA1)
  have hA_nash : bt.A₀_nash ≤ A_big := by
    have h1 : bt.A₀_nash ≤ β := by have := (le_max_right (2 * (d : ℝ) + 4) (bt.A₀_nash + 4)).trans hβ_box; linarith only [this]
    have h2 : β ≤ β ^ s := Real.self_le_rpow_of_one_le hβ1 (by linarith only [hs_ge])
    exact (h1.trans h2).trans (le_mul_of_one_le_left (by positivity) hCA1)
  have hx_box : redT (L := L) x ∈ boxT x A := by
    simp only [boxT, Finset.mem_filter, Finset.mem_univ, true_and, rhoT_self]
    dsimp only [A]; linarith only [hA_ge_2d]
  have hrho_yx_le : rhoZ y x ≤ β ^ (s / 2) := by
    have h1 : rhoZ y x ^ 2 ≤ ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 := by
      unfold rhoZ
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, bt.hd⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => |(y i : ℝ) - (x i : ℝ)|) hne
      have hle : ‖fun i : Fin d => (y i : ℝ) - (x i : ℝ)‖ ≤ |(y i₀ : ℝ) - (x i₀ : ℝ)| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]; intro i; rw [Real.norm_eq_abs]; exact hi₀ i (Finset.mem_univ i)
      have hsq : ‖fun i : Fin d => (y i : ℝ) - (x i : ℝ)‖ ^ 2 ≤ ((x i₀ : ℝ) - (y i₀ : ℝ)) ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [sq_abs] at h; linarith only [h, show ((y i₀ : ℝ) - (x i₀ : ℝ)) ^ 2 = ((x i₀ : ℝ) - (y i₀ : ℝ)) ^ 2 by ring]
      exact hsq.trans (Finset.single_le_sum (fun i _ => sq_nonneg ((x i : ℝ) - (y i : ℝ))) (Finset.mem_univ i₀))
    have h2 : ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 ≤ β ^ s := by
      have h3 : ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 = β * (J - 1) := by dsimp only [J]; field_simp; ring
      have h4 : β * D = β ^ s := by
        dsimp only [D]; rw [mul_comm β, ← Real.rpow_add_one hβ0.ne']; congr 1; ring
      linarith only [h3, h4, hβ0, mul_le_mul_of_nonneg_left hJD hβ0.le]
    have h3 : rhoZ y x ^ 2 ≤ (β ^ (s / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (β ^ (s / 2)) 2, ← Real.rpow_mul hβ0.le,
        show s / 2 * ((2 : ℕ) : ℝ) = s by push_cast; ring]
      exact h1.trans h2
    nlinarith only [h3, rhoZ_nonneg y x, Real.rpow_nonneg hβ0.le (s / 2)]
  have hrho_yx_lt_L2 : rhoZ y x < (L : ℝ) / 2 := by
    have h1 : β ^ (s / 2) ≤ β ^ s := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hs_ge])
    have h2 : β ^ s ≤ A_big := le_mul_of_one_le_left (by positivity) hCA1
    linarith only [hrho_yx_le, h1, h2, hLA_big]
  have hy_box : redT (L := L) y ∈ boxT x A := by
    simp only [boxT, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rhoT_redT_eq_rhoZ hrho_yx_lt_L2]
    have h1 : β ^ (s / 2) ≤ β ^ s := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hs_ge])
    have h2 : 2 * (d : ℝ) ≤ β ^ s := by
      have h2a : 2 * (d : ℝ) ≤ β := by linarith only [(le_max_left (2 * (d : ℝ) + 4) (bt.A₀_nash + 4)).trans hβ_box]
      exact h2a.trans (Real.self_le_rpow_of_one_le hβ1 (by linarith only [hs_ge]))
    dsimp only [A, A_big]
    linarith only [hrho_yx_le, h1, h2, mul_le_mul_of_nonneg_right hCA_4prop (Real.rpow_nonneg hβ0.le s),
      mul_nonneg (zero_le_one.trans bt.hC_prop) (Real.rpow_nonneg hβ0.le s), Real.rpow_nonneg hβ0.le s]
  have hlift_y : liftT (L := L) x (redT y) = y := liftT_redT hrho_yx_lt_L2
  have hlift_x : liftT (L := L) x (redT x) = x := liftT_redT (by rw [rhoZ_self]; positivity)
  have hK_term_le : ∀ j ∈ Finset.Icc 1 (2 * n),
      cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => ((Kext hL_ev bt.hd hN β s₀ T₀ ω) ^ j) (redT y) (redT x)) ≤
      ((rwPeriodMat (L := L) (N := N) bt.hd hN β) ^ j) (redT y) (redT x) +
        C_d10 * ((j : ℝ) * β) ^ (-s) * ((j : ℝ) * β ^ (1 - s)) /
          (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d +
        C_fail * β ^ (1 - 2 * s ^ 2) + 2 * β ^ (-2 * s ^ 2) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2n : j ≤ 2 * n := (Finset.mem_Icc.mp hj).2
    have hj_ub : (j : ℝ) * β ≤ 2 * β ^ s := by
      have hjD : (j : ℝ) ≤ 2 * D := by
        have : (j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hj2n
        linarith only [this,hn_le_D]
      calc (j : ℝ) * β ≤ (2 * D) * β := mul_le_mul_of_nonneg_right hjD hβ0.le
        _ = 2 * (β ^ (s - 1) * β ^ (1 : ℝ)) := by dsimp only [D]; rw [Real.rpow_one]; ring
        _ = 2 * β ^ s := by rw [← Real.rpow_add hβ0]; congr 2; ring
    -- Box radius `A_sub = j * (bt.C_prop * β) ≤ A`:
    let A_sub : ℝ := (j : ℝ) * (bt.C_prop * β)
    have hAsub_le_A : A_sub ≤ A := by
      have h1 : A_sub ≤ 2 * bt.C_prop * β ^ s := by
        dsimp only [A_sub]; linarith only [mul_le_mul_of_nonneg_left hj_ub (zero_le_one.trans bt.hC_prop)]
      have h2 : 2 * (d : ℝ) ≤ β ^ s := by
        have h2a : 2 * (d : ℝ) ≤ β := by linarith only [(le_max_left (2 * (d : ℝ) + 4) (bt.A₀_nash + 4)).trans hβ_box]
        exact h2a.trans (Real.self_le_rpow_of_one_le hβ1 (by linarith only [hs_ge]))
      dsimp only [A, A_big]
      linarith only [h1, h2, mul_le_mul_of_nonneg_right hCA_4prop (Real.rpow_nonneg hβ0.le s),
        mul_nonneg (zero_le_one.trans bt.hC_prop) (Real.rpow_nonneg hβ0.le s), Real.rpow_nonneg hβ0.le s]
    -- Pointwise split: `K^j ≤ W^j + 1_good * |K_box - W_box| + 1_bad + exit_K + exit_W` (Wait: `W_box ≤ W`, so we don't even need `exit_W`!!):
    have hpt_j : ∀ ω : SwCfg d L N bt.hd,
        ((Kext hL_ev bt.hd hN β s₀ T₀ ω) ^ j) (redT y) (redT x) ≤
        ((rwPeriodMat (L := L) (N := N) bt.hd hN β) ^ j) (redT y) (redT x) +
          (if GoodExposureD7 bt hL_ev hN β s₀ T₀ x A_big C_d7 ω then
            |extSegBoxSeq hL_ev bt.hd hN β P ω x A (layDir false s₀) (2 * d * (j * N)) (redT y) (redT x) -
             rwSegBoxSeq hL_ev bt.hd hN β x A (layDir false s₀) (2 * d * (j * N)) (redT y) (redT x)|
           else 0) +
          (if ¬ GoodExposureD7 bt hL_ev hN β s₀ T₀ x A_big C_d7 ω then (1 : ℝ) else 0) +
          exitMass hL_ev bt.hd hN β P ω x A_sub s₀ (2 * d * (j * N)) (redT x) := by
      intro ω
      have hK_le1 : ((Kext hL_ev bt.hd hN β s₀ T₀ ω) ^ j) (redT y) (redT x) ≤ 1 := by
        rw [Kext_pow_eq_extSegMat]
        have h1 := Finset.single_le_sum (f := fun z => extSegMat hL_ev bt.hd hN β P ω s₀ (2 * d * (j * N)) z (redT x))
          (fun z _ => (extSegMat_doubly_stoch hL_ev bt.hd hN hβ0 P ω s₀ (2 * d * (j * N))).1 z (redT x))
          (Finset.mem_univ (redT y))
        rwa [(extSegMat_doubly_stoch hL_ev bt.hd hN hβ0 P ω s₀ (2 * d * (j * N))).2.2 (redT x)] at h1
      have hW_nn : 0 ≤ ((rwPeriodMat (L := L) (N := N) bt.hd hN β) ^ j) (redT y) (redT x) := by
        rw [rwPeriodMat_pow_eq_rwSegMat hL_ev]
        exact (rwSegMat_doubly_stoch hL_ev bt.hd hN hβ0 s₀ (2 * d * (j * N))).1 (redT y) (redT x)
      have hex_nn : 0 ≤ exitMass hL_ev bt.hd hN β P ω x A_sub s₀ (2 * d * (j * N)) (redT x) :=
        exitMass_nonneg hL_ev bt.hd hN hβ0 P ω x A_sub s₀ (2 * d * (j * N)) (redT x)
      by_cases hg : GoodExposureD7 bt hL_ev hN β s₀ T₀ x A_big C_d7 ω
      · simp only [hg, ite_true, not_true_eq_false, ite_false, add_zero]
        have hK_unbox : ((Kext hL_ev bt.hd hN β s₀ T₀ ω) ^ j) (redT y) (redT x) -
            extSegBoxSeq hL_ev bt.hd hN β P ω x A (layDir false s₀) (2 * d * (j * N)) (redT y) (redT x) ≤
            exitMass hL_ev bt.hd hN β P ω x A_sub s₀ (2 * d * (j * N)) (redT x) := by
          rw [Kext_pow_eq_extSegMat]
          exact extSegMat_sub_extSegBoxSeq_le_exitMass hL_ev bt.hd hN hβ0 hAsub_le_A P ω x s₀ (by positivity) (redT y) (redT x)
        have hWbox_le : rwSegBoxSeq hL_ev bt.hd hN β x A (layDir false s₀) (2 * d * (j * N)) (redT y) (redT x) ≤
            ((rwPeriodMat (L := L) (N := N) bt.hd hN β) ^ j) (redT y) (redT x) := by
          have hle := extSegBox_le_extSegMat hL_ev bt.hd hN hβ0 Finset.univ
            (rwCfg (d := d) (L := L) (N := N) (hd := bt.hd)) x A s₀ (2 * d * (j * N)) (redT y) (redT x)
          rw [extSegBox_eq_seq, extSegMat_univ_eq_rwSegMat] at hle
          rw [rwPeriodMat_pow_eq_rwSegMat hL_ev]
          exact hle
        have habs := le_abs_self (extSegBoxSeq hL_ev bt.hd hN β P ω x A (layDir false s₀) (2 * d * (j * N)) (redT y) (redT x) -
          rwSegBoxSeq hL_ev bt.hd hN β x A (layDir false s₀) (2 * d * (j * N)) (redT y) (redT x))
        linarith only [hK_unbox, hWbox_le, habs]
      · simp only [hg, ite_false, not_false_eq_true, ite_true, add_zero]
        linarith only [hK_le1, hW_nn, hex_nn]
    have hExp_pt := cfgExp_mono hβ0 hN hq0.le hq1.le hpt_j
    have hconst : ∀ c : ℝ, cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun _ => c) = c := by
      intro c; unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
    rw [cfgExp_add, cfgExp_add, cfgExp_add, hconst] at hExp_pt
    -- Bound the 3 error expectations:
    have hD10_wt := weighted_midpoint_D10_box (C₁ := C₁) (A_big := A_big) bt hL_ev hN hβ16 hq0.le hq1.le hN_big hA_nash hLA_big
      hCd7.le hCD8_pos.le d bt.hd
      (by rw [neg_div]; exact hBlk1) (by rw [neg_div]; exact hRet2) s₀ T₀ x
      (hD8_pkg hβ_d8 hL_ev hN hN_d8 hLA_big s₀ T₀ x) hj1 hj_ub hx_box hy_box (by simp [T₀]) (by simp [T₀])
    have hwt_eq : wtZ (L := L) (2 * Real.sqrt ((j : ℝ) * β)) d x (redT y) (redT x) =
        (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d := by
      unfold wtZ; rw [hlift_y, hlift_x]
    simp only [hwt_eq, neg_div] at hD10_wt
    have hwt_pos : 0 < (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d := by
      have := rhoZ_nonneg y x; positivity
    have h1_le : cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        if GoodExposureD7 bt hL_ev hN β s₀ T₀ x A_big C_d7 ω then
          |extSegBoxSeq hL_ev bt.hd hN β P ω x A (layDir false s₀) (2 * d * (j * N)) (redT y) (redT x) -
           rwSegBoxSeq hL_ev bt.hd hN β x A (layDir false s₀) (2 * d * (j * N)) (redT y) (redT x)|
        else 0) ≤
        C_d10 * ((j : ℝ) * β) ^ (-s) * ((j : ℝ) * β ^ (1 - s)) /
          (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d := by
      rw [le_div_iff₀ hwt_pos, mul_comm]; exact hD10_wt
    have h2_le : cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        if ¬ GoodExposureD7 bt hL_ev hN β s₀ T₀ x A_big C_d7 ω then (1 : ℝ) else 0) ≤
        C_fail * β ^ (1 - 2 * s ^ 2) := by
      have heq : cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          if ¬ GoodExposureD7 bt hL_ev hN β s₀ T₀ x A_big C_d7 ω then (1 : ℝ) else 0) =
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => ¬ GoodExposureD7 bt hL_ev hN β s₀ T₀ x A_big C_d7 ω) := by
        unfold cfgExp cfgProb
        apply Finset.sum_congr rfl
        intro ω _
        by_cases hg : GoodExposureD7 bt hL_ev hN β s₀ T₀ x A_big C_d7 ω <;> simp [hg]
      rw [heq]; exact hD7_fail s₀ T₀ x
    have h3_le : cfgExp (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => exitMass hL_ev bt.hd hN β P ω x A_sub s₀ (2 * d * (j * N)) (redT x)) ≤
        β ^ (-2 * s ^ 2) := by
      have h1 := (bt.hExitMulti hL_ev hN hβ1 hq0.le hq1.le P x le_rfl s₀ j (le_refl (j * N))).1
      refine h1.trans ?_
      have h2 : ((2 * Nat.floor A_sub + 1 : ℕ) : ℝ) ≤ 4 * (C_A + 1) * β ^ s := by
        have hAs0 : 0 ≤ A_sub := mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (zero_le_one.trans bt.hC_prop) hβ0.le)
        have hfl : (Nat.floor A_sub : ℝ) ≤ A_sub := Nat.floor_le hAs0
        have hβs : 1 ≤ β ^ s := Real.one_le_rpow hβ1 (by positivity)
        have hAs : A_sub ≤ C_A * β ^ s := hAsub_le_A.trans (by dsimp only [A, A_big]; linarith only [Nat.cast_nonneg (α := ℝ) d])
        push_cast; linarith only [hfl,hβs,hAs,hAs0]
      have h3 : (j : ℝ) ≤ 4 * (C_A + 1) * β ^ s := by
        have hβs : 1 ≤ β ^ s := Real.one_le_rpow hβ1 (by positivity)
        linarith only [hj_ub, hβs, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) j) hβ1,
          le_mul_of_one_le_left (zero_le_one.trans hβs) hCA1]
      have h4 : (j : ℝ) * ((2 * Nat.floor A_sub + 1 : ℕ) : ℝ) ^ d ≤ (4 * (C_A + 1) * β ^ s) ^ (d + 2) := by
        have hge1 : 1 ≤ 4 * (C_A + 1) * β ^ s := by
          have : 1 ≤ β ^ s := Real.one_le_rpow hβ1 (by positivity)
          nlinarith only [this, hCA1]
        calc (j : ℝ) * ((2 * Nat.floor A_sub + 1 : ℕ) : ℝ) ^ d
            ≤ (4 * (C_A + 1) * β ^ s) * (4 * (C_A + 1) * β ^ s) ^ d :=
              mul_le_mul h3 (pow_le_pow_left₀ (by positivity) h2 d) (by positivity) (by positivity)
          _ = (4 * (C_A + 1) * β ^ s) ^ (d + 1) := by rw [pow_succ']
          _ ≤ (4 * (C_A + 1) * β ^ s) ^ (d + 2) := pow_le_pow_right₀ hge1 (by omega)
      exact (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans (hExit_absorb hβ_ex)
    have hnn2 : 0 ≤ β ^ (-2 * s ^ 2) := by positivity
    linarith only [hExp_pt, h1_le, h2_le, h3_le, hnn2]
  have hsum_K := Finset.sum_le_sum hK_term_le
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_K
  have hcard_2n : ((2 * n + 1 - 1 : ℕ) : ℝ) = (2 * n : ℝ) := by simp
  rw [hcard_2n] at hsum_K
  -- Sum the `(D10)` term via `weighted_D10_sum_le`:
  have hD10_sum : ∑ j ∈ Finset.Icc 1 (2 * n),
      C_d10 * ((j : ℝ) * β) ^ (-s) * ((j : ℝ) * β ^ (1 - s)) /
        (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d ≤
      C_d10 * C_sum * (β ^ (-s) * J ^ (1 - s) * err) := by
    have hrew : ∀ j ∈ Finset.Icc 1 (2 * n),
        C_d10 * ((j : ℝ) * β) ^ (-s) * ((j : ℝ) * β ^ (1 - s)) /
          (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d =
        C_d10 * (((j : ℝ) * β) ^ (-s) * ((j : ℝ) * β ^ (1 - s)) /
          (1 + rhoZ y x / (2 * Real.sqrt ((j : ℝ) * β))) ^ d) := fun j _ => by ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hC10_nn : 0 ≤ C_d10 := by
      have := bt.hC_pt; dsimp only [C_d10, C_pt, C_d9, C_wt]; positivity
    have h := mul_le_mul_of_nonneg_left (weighted_D10_sum_le hd3 hβ1 x y hJD) hC10_nn
    refine h.trans_eq ?_; dsimp only [C_sum]; ring
  -- Bound `(2*n) * C_fail * β^(1 - 2*s^2)` and `(2*n) * 2 * β^(-2*s^2)`:
  have hFail_sum : (2 * n : ℝ) * (C_fail * β ^ (1 - 2 * s ^ 2)) ≤ 2 * C_fail * (β ^ (-s) * D ^ (1 - s)) := by
    have h1 : (2 * n : ℝ) * β ^ (1 - 2 * s ^ 2) ≤ 2 * β ^ (s - 2 * s ^ 2) := by
      have h2nD : (2 * n : ℝ) ≤ 2 * D := by linarith only [hn_le_D]
      calc (2 * n : ℝ) * β ^ (1 - 2 * s ^ 2)
          ≤ (2 * D) * β ^ (1 - 2 * s ^ 2) := mul_le_mul_of_nonneg_right h2nD (by positivity)
        _ = 2 * (β ^ (s - 1) * β ^ (1 - 2 * s ^ 2)) := by dsimp only [D]; ring
        _ = 2 * β ^ (s - 2 * s ^ 2) := by rw [← Real.rpow_add hβ0]; congr 2; ring
    nlinarith only [h1, hβ_exp_le_D, hCfail]
  have hExit_sum : (2 * n : ℝ) * (2 * β ^ (-2 * s ^ 2)) ≤ 4 * (β ^ (-s) * D ^ (1 - s)) := by
    have h1 : (2 * n : ℝ) * β ^ (-2 * s ^ 2) ≤ 2 * β ^ (s - 2 * s ^ 2) := by
      have h2nD : (2 * n : ℝ) ≤ 2 * D := by linarith only [hn_le_D]
      have hle : β ^ (-2 * s ^ 2) ≤ β ^ (1 - 2 * s ^ 2) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hs_ge])
      calc (2 * n : ℝ) * β ^ (-2 * s ^ 2)
          ≤ (2 * D) * β ^ (1 - 2 * s ^ 2) := mul_le_mul h2nD hle (by positivity) (by positivity)
        _ = 2 * (β ^ (s - 1) * β ^ (1 - 2 * s ^ 2)) := by dsimp only [D]; ring
        _ = 2 * β ^ (s - 2 * s ^ 2) := by rw [← Real.rpow_add hβ0]; congr 2; ring
    linarith only [h1, hβ_exp_le_D]
  -- Bound `∑_{j=1}^{2n} (rwPeriodMat^j) (redT y) (redT x) ≤ G + 2 * δ` via `RWOffDiag`:
  have hRW_disc := rwPeriodMat_sum_sub_rw_prob_offdiag_le hL_ev hL4 bt.hd hN hβ0 (2 * n) x y hxyL
    Ξ ν Nproc hNm hN0 hNlaw
  have hRW_le_G : ∑ j ∈ Finset.Icc 1 (2 * n), (ν {ξ | (fun c : Fin d => x c +
        (Nproc (c, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (c, false) ((j : ℝ) * β) ξ : ℤ)) = y}).toReal ≤ G := by
    have hGsum : Summable (fun i : ℕ => (ν {ξ | (fun c : Fin d => x c +
        (Nproc (c, true) (((i : ℝ) + 1) * β) ξ : ℤ) - (Nproc (c, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal) := by
      have hkern : Summable (fun i : ℕ => TothGreen.kernel (((i : ℝ) + 1) * β) (y - x)) := by
        have hp : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-s) * β ^ (-s)) :=
          (TothGreen.powers (by linarith only [hs_ge] : -s < -1)).mul_right _
        refine hp.of_nonneg_of_le (fun i => TothGreen.kernel_nn (by positivity) (y - x)) (fun i => ?_)
        have h1 := TothGreen.kernel_le (TothGreen.mesh_lower hβ1 i) (y - x)
        rw [Real.mul_rpow (by positivity) hβ0.le] at h1
        simpa [s, neg_div] using h1
      refine hkern.congr (fun i => ?_)
      symm
      have hset : {ξ | (fun c : Fin d => x c + (Nproc (c, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
            (Nproc (c, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y} =
          {ξ | rwInc Nproc 0 (((i : ℝ) + 1) * β) ξ = y - x} := by
        ext ξ; simp only [Set.mem_setOf_eq, rwInc, hN0, Nat.sub_zero, Nat.cast_zero, sub_zero, funext_iff, Pi.sub_apply]
        constructor <;> intro h c <;> linarith only [h c]
      rw [hset]
      rw [rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl (by positivity) (y - x), sub_zero]
    have hshift : ∑ j ∈ Finset.Icc 1 (2 * n), (ν {ξ | (fun c : Fin d => x c +
          (Nproc (c, true) ((j : ℝ) * β) ξ : ℤ) - (Nproc (c, false) ((j : ℝ) * β) ξ : ℤ)) = y}).toReal =
        ∑ i ∈ Finset.range (2 * n), (ν {ξ | (fun c : Fin d => x c +
          (Nproc (c, true) (((i : ℝ) + 1) * β) ξ : ℤ) - (Nproc (c, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal := by
      refine Finset.sum_nbij' (fun j => j - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro i _; omega
      · intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1

        have hjeq : (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) := by
          have : (j - 1) + 1 = j := by omega
          exact_mod_cast this
        rw [hjeq]
    rw [hshift]
    exact hGsum.sum_le_tsum (Finset.range (2 * n)) (fun _ _ => ENNReal.toReal_nonneg)
  have hRW_tor_le : ∑ j ∈ Finset.Icc 1 (2 * n), ((rwPeriodMat (L := L) (N := N) bt.hd hN β) ^ j) (redT y) (redT x) ≤
      G + 2 * δ := by
    have h1 := (abs_le.mp hRW_disc).2
    have h2 : ((2 * n : ℕ) : ℝ) ^ 2 * (d : ℝ) * (8 * β ^ 2 / (N : ℝ) + 4 * β / (L : ℝ)) ≤ 2 * δ := by
      push_cast; rw [mul_add]; linarith only [hN_disc, hL_disc]
    linarith only [h1, h2, hRW_le_G]
  -- Combine coupling (`δ`), `RW` (`G + 2*δ`), `(D10)` sum, fail/exit sums, and delayed tail (`+ δ`):
  have hCoup_bd := (abs_le.mp (hNc hN hN_coup)).1
  have h4δ : 4 * δ = β ^ (-s) * J ^ (1 - s) * err := by dsimp only [δ]; ring
  have hFinal_raw : (μ {ω | hitPairEvent π β x y ω}).toReal ≤
      G + C_err_all * (β ^ (-s) * J ^ (1 - s) * err) := by
    have hD_err := hD_le_Jerr
    have hCtail_nn : 0 ≤ C_tail_d * (2 : ℝ) ^ (s - 1) := by dsimp only [C_tail_d]; positivity
    have hCfail_nn : 0 ≤ C_fail := hCfail.le
    have hCloc_nn : 0 ≤ C_loc * C_A ^ d + 1 := by positivity
    have hComb_D : (2 * C_fail + 4 + 4 + 44 * (C_loc * C_A ^ d + 1) + C_tail_d * (2 : ℝ) ^ (s - 1)) *
        (β ^ (-s) * D ^ (1 - s)) ≤
        (2 * C_fail + 4 + 4 + 44 * (C_loc * C_A ^ d + 1) + C_tail_d * (2 : ℝ) ^ (s - 1)) *
        (β ^ (-s) * J ^ (1 - s) * err) :=
      mul_le_mul_of_nonneg_left hD_err (by linarith only [hCtail_nn, hCfail_nn, hCloc_nn])
    dsimp only [C_err_all]
    linarith only [hCoup_bd, hstep1, hsum_K, hRW_tor_le, hD10_sum, hFail_sum, hExit_sum, hTail_le, h4δ, hComb_D]
  have hFinal_G : C_err_all * (β ^ (-s) * J ^ (1 - s) * err) ≤ C_up * G * err := by
    dsimp only [C_up]
    have hCerr_nn : 0 ≤ C_err_all := by
      have := bt.hC_pt; have := bt.fc.hC_dual
      dsimp only [C_err_all, C_d10, C_pt, C_d9, C_wt, C_tail_d]; positivity
    calc C_err_all * (β ^ (-s) * J ^ (1 - s) * err)
        = (C_err_all / c_G) * (c_G * β ^ (-s) * J ^ (1 - s)) * err := by field_simp [hcG.ne']
      _ ≤ (C_err_all / c_G) * G * err :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_lo (div_nonneg hCerr_nn hcG.le)) herr_pos.le
  linarith only [hM_le_hit, hFinal_raw, hFinal_G]

end
end TothOCW
