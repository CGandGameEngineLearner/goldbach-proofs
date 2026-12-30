import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyDirichlet

/-!
# Arc Discrepancy Energy Bounds — Terms 1 and 2 (Section 15.8, eq Q21)

Single-box bounds for Term 1 (path oscillation from seam `i` to `exitHole i`)
and Term 2 (within-block discrepancy from `exitHole i` to `W(exitBlock i)`),
plus the constants `C_T1`, `C_T2`, `C_T3`.
-/

noncomputable section

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyTerms

open Finset BigOperators
open scoped Matrix
open TorusModel DiscreteExposureBase DiscreteExposure
open LatticeNash LatticeNashFlows
open PhysTrajBwd CoarseDirtyTail CoarseGeometry CoarseDetours CoarseCapacity
open SparsityBootstrapBase SparsityBootstrap BoxVariancePrep BoxVarianceAssign BoxVarianceAvg BoxVarianceQ5
open ArcDiscrepancyFejer ArcDiscrepancyGap ArcDiscrepancyPath ArcDiscrepancyGeom ArcDiscrepancySource
open ArcDiscrepancyDirichlet

/-- Constant for Term 1 (path oscillation from seam `i` to `exitHole i`). -/
noncomputable def C_T1 (d : ℕ) (β : ℝ) : ℝ :=
  56 * Real.sqrt (12 * (7 : ℝ) ^ d * (d : ℝ) * β * C_Q17_rho d β)

/-- Constant for Term 2 (within-block discrepancy from `exitHole i` to `W(exitBlock i)`). -/
noncomputable def C_T2 (d : ℕ) (β : ℝ) : ℝ :=
  let b := b0_coarse d β
  4 * Real.sqrt ((9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d *
    momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) * C_blk d b * (5 : ℝ) ^ d)

/-- Constant for Term 3 (coarse-graph potential difference from `W(exitBlock i)` to `Wbar`). -/
noncomputable def C_T3 (d : ℕ) (β : ℝ) : ℝ :=
  let b := b0_coarse d β
  4 * Real.sqrt ((6 : ℝ) ^ (2 * d) * (9 : ℝ) ^ (d + 2) * (b : ℝ) ^ (d - 2) *
    (C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (4 + (d : ℝ)) * (3 : ℝ) ^ d *
    Real.sqrt (momentConst (C_8 d) (c_8 d b) (ξ_8 d) 2) *
    Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d)))

lemma C_T1_nonneg (d : ℕ) (β : ℝ) : 0 ≤ C_T1 d β := by unfold C_T1; positivity
lemma C_T2_nonneg (d : ℕ) (β : ℝ) : 0 ≤ C_T2 d β := by unfold C_T2; positivity
lemma C_T3_nonneg (d : ℕ) (β : ℝ) : 0 ≤ C_T3 d β := by unfold C_T3; positivity

lemma C_T1_pos {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < C_T1 d β := by
  unfold C_T1
  have h1 : 0 < C_Q17_rho d β := C_Q17_rho_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by linarith
  positivity

/-- Resolvent quadratic form nonnegativity `0 ≤ ⟨f, (1 - (1 - q) P₀)⁻¹ f⟩`. -/
lemma resolvent_dot_nonneg {d l N : ℕ} (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (f : H0 ex → ℝ) :
    0 ≤ dotProduct f ((1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ f) :=
  (abs_resolvent_v_le ex hval hp0 hp1 hq0 hq1
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) f
    (fun j => Finset.single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) (mem_univ j))).1

section Term1

open Classical in
/-- Pointwise Term 1 oscillation bound for every qualified hole `i`. -/
private lemma term1_ptwise_le {d l N b r : ℕ} (hd : 3 ≤ d) (hb1 : 1 ≤ b) (hN1 : 1 ≤ N)
    (hL_200 : 200 * b ≤ l + 3) (hr120 : (120 * b) ^ (8 * d) ≤ r) (hr16 : 16 ≤ r)
    [NeZero ((l + 3) / b)] {β q θ : ℝ} (hβ16 : 16 ≤ β) (h2β_le_N : 2 * β ≤ (N : ℝ))
    (z : X d l) (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l)
    (hq : isQualHole b r hN1 β u cfg i) :
    let p : ℝ := β / (N : ℝ)
    let v_of (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex) : H0 ex → ℝ :=
      (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)
    let v_ext (ex : Exposure d l N) (j : X d l) : ℝ :=
      if hval : isValidExposure d l N ∅ ex then
        if hj : j ∈ expHoles ex 0 then v_of ex hval ⟨j, hj⟩ else 0
      else 0
    let w_u : X d l → ℝ :=
      physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
        p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l)
    let locE : ℝ :=
      locEnergy (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
        p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) i (D₀_src d b r)
    |v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - w_u (exitHole b r hN1 β u cfg i)| ≤
      (14 * Real.sqrt ((d : ℝ) * β) * (r : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / (8 * (d : ℝ)))) *
        (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) * Real.sqrt locE := by
  dsimp only
  let p : ℝ := β / (N : ℝ)
  let v_of (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex) : H0 ex → ℝ :=
    (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hp_pos : 0 < p := div_pos (by linarith) hNpos
  have hp12 : p ≤ 1 / 2 := by dsimp only [p]; rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
  obtain ⟨hD1, _, hDhi⟩ := D₀_src_bounds hd hb1 hr120
  have hspec := qualHole_exit_spec hd hb1 hN1 hL_200 u cfg hq
  dsimp only at hspec
  have hiH : i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 := hq.1
  have hrho_lo : ((r : ℝ) ^ d)⁻¹ ≤ rhoGap d l N i (D₀_src d b r + 1) u cfg.1 := hq.2.2.2.2.2
  have hrho_pos : 0 < rhoGap d l N i (D₀_src d b r + 1) u cfg.1 := lt_of_lt_of_le (by positivity) hrho_lo
  have hrho_le1 : rhoGap d l N i (D₀_src d b r + 1) u cfg.1 ≤ 1 :=
    (rhoGap_bounds d l N hN1 i (D₀_src d b r + 1) u cfg.1).2
  have hk_pos : 1 ≤ kMaxGap d l N i (D₀_src d b r + 1) u cfg.1 := by
    unfold rhoGap at hrho_pos
    have hk0 : (0 : ℝ) < (kMaxGap d l N i (D₀_src d b r + 1) u cfg.1 : ℝ) :=
      (div_pos_iff_of_pos_right hNpos).mp hrho_pos
    exact Nat.cast_pos.mp hk0
  have hnotgap := not_hasSmallGap_of_pos_kMaxGap hk_pos
  have hosc := realHolePath_multiPeriod_diff_le cfg.1 cfg.2 hp_pos (by linarith)
    (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) i hiH (D₀_src d b r)
    (kMaxGap d l N i (D₀_src d b r + 1) u cfg.1) (D₀_src d b r)
    (exitPeriod b r hN1 β u cfg i) hk_pos u hnotgap
    hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2.1
  rw [dif_pos (extractExposure_valid d l N ∅ cfg.1 cfg.2), dif_pos hiH]
  refine hosc.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hNp : (N : ℝ) * p = β := by dsimp only [p]; field_simp [hNpos.ne']
  have hkp : (kMaxGap d l N i (D₀_src d b r + 1) u cfg.1 : ℝ) * p =
      rhoGap d l N i (D₀_src d b r + 1) u cfg.1 * β := by
    unfold rhoGap; dsimp only [p]; field_simp [hNpos.ne']
  rw [show 4 * (d : ℝ) * (N : ℝ) * p = 4 * ((d : ℝ) * β) by rw [mul_assoc (4 * (d : ℝ)), hNp]; ring,
      show 2 * (d : ℝ) * (N : ℝ) * p = 2 * ((d : ℝ) * β) by rw [mul_assoc (2 * (d : ℝ)), hNp]; ring, hkp]
  have hdb1 : (1 : ℝ) ≤ Real.sqrt ((d : ℝ) * β) := by
    rw [Real.one_le_sqrt]; nlinarith
  have hinv_rho_ge1 : (1 : ℝ) ≤ 1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1) := by
    rw [one_le_div (Real.sqrt_pos.mpr hrho_pos)]; exact Real.sqrt_le_one.mpr hrho_le1
  have hD1R : (1 : ℝ) ≤ (D₀_src d b r : ℝ) := by exact_mod_cast hD1
  have hfac_inner : 1 + Real.sqrt (4 * ((d : ℝ) * β)) +
      (D₀_src d b r : ℝ) * (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1 * β) +
        2 * Real.sqrt (2 * ((d : ℝ) * β))) ≤
      7 * Real.sqrt ((d : ℝ) * β) * (D₀_src d b r : ℝ) *
        (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) := by
    have hsq4 : Real.sqrt (4 * ((d : ℝ) * β)) = 2 * Real.sqrt ((d : ℝ) * β) := by
      rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hinvβ : 1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1 * β) ≤
        1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1) := by
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hrho_pos)
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h1 : 1 + Real.sqrt (4 * ((d : ℝ) * β)) ≤ 3 * Real.sqrt ((d : ℝ) * β) := by linarith
    have h1' : 3 * Real.sqrt ((d : ℝ) * β) ≤ 3 * Real.sqrt ((d : ℝ) * β) * (D₀_src d b r : ℝ) *
        (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) := by
      have hDR : 1 ≤ (D₀_src d b r : ℝ) * (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) :=
        one_le_mul_of_one_le_of_one_le hD1R hinv_rho_ge1
      have hmul := mul_le_mul_of_nonneg_left hDR (show 0 ≤ 3 * Real.sqrt ((d : ℝ) * β) by positivity)
      linarith [show 3 * Real.sqrt ((d : ℝ) * β) * ((D₀_src d b r : ℝ) * (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1))) =
        3 * Real.sqrt ((d : ℝ) * β) * (D₀_src d b r : ℝ) * (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) by ring]
    have h2 : 1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1 * β) + 2 * Real.sqrt (2 * ((d : ℝ) * β)) ≤
        4 * Real.sqrt ((d : ℝ) * β) * (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) := by
      have h2a : 1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1 * β) ≤
          Real.sqrt ((d : ℝ) * β) * (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) :=
        hinvβ.trans (le_mul_of_one_le_left (by positivity) hdb1)
      have h2b' : 2 * Real.sqrt (2 * ((d : ℝ) * β)) ≤ 3 * Real.sqrt ((d : ℝ) * β) := by
        rw [Real.sqrt_mul (by norm_num), ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have h89 : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq h89 (by norm_num)
      have h2c : 3 * Real.sqrt ((d : ℝ) * β) ≤ 3 * Real.sqrt ((d : ℝ) * β) *
          (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) :=
        le_mul_of_one_le_right (by positivity) hinv_rho_ge1
      linarith
    have h2m := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (D₀_src d b r : ℝ) by positivity)
    linarith [show (D₀_src d b r : ℝ) * (4 * Real.sqrt ((d : ℝ) * β) *
        (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1))) =
      4 * Real.sqrt ((d : ℝ) * β) * (D₀_src d b r : ℝ) *
        (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) by ring]
  have hn_le : ((exitPeriod b r hN1 β u cfg i : ℝ) + 1) ≤ 2 * (r : ℝ) ^ ((1 : ℝ) / 4) := by
    have hk_le : exitPeriod b r hN1 β u cfg i + 1 ≤ n₀_src r := hspec.1
    have hcast : ((exitPeriod b r hN1 β u cfg i : ℝ) + 1) ≤ (n₀_src r : ℝ) := by exact_mod_cast hk_le
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hr_pos.le ((1 : ℝ) / 4))
    have h14 : (1 : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hr1 (by norm_num)
    change (n₀_src r : ℝ) < (r : ℝ) ^ ((1 : ℝ) / 4) + 1 at hceil
    linarith
  calc ((exitPeriod b r hN1 β u cfg i : ℝ) + 1) * (1 + Real.sqrt (4 * ((d : ℝ) * β)) +
          (D₀_src d b r : ℝ) * (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1 * β) +
            2 * Real.sqrt (2 * ((d : ℝ) * β))))
      ≤ (2 * (r : ℝ) ^ ((1 : ℝ) / 4)) * (7 * Real.sqrt ((d : ℝ) * β) * (D₀_src d b r : ℝ) *
          (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1))) :=
        mul_le_mul hn_le hfac_inner (by positivity) (by positivity)
    _ ≤ (2 * (r : ℝ) ^ ((1 : ℝ) / 4)) * (7 * Real.sqrt ((d : ℝ) * β) * (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) *
          (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hDhi (by positivity)
    _ = (14 * Real.sqrt ((d : ℝ) * β) * (r : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / (8 * (d : ℝ)))) *
          (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) := by
        rw [Real.rpow_add hr_pos]; ring

open Classical in
/-- Factor 1 bound for Term 1: weighted sum of `1 / rhoGap` over `box z_D s_D`. -/
private lemma term1_F1_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r s_D : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hrs : r ≤ s_D) (hs_hi : s_D ≤ l + 3)
    (hN_Q16 : N_Q16 d l β r ≤ N) (hN1 : 1 ≤ N) [NeZero ((l + 3) / b0_coarse d β)] (z_D : X d l) :
    let b := b0_coarse d β
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ i : X d l,
      (if i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D then
        (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
      (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) ^ 2 ≤
    (s_D : ℝ) ^ d * C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8) := by
  dsimp only
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  have hrew : ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ i : X d l,
      (if i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D then
        (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
      (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) ^ 2 =
      ∑ i ∈ box d l z_D s_D, (1 / (N : ℝ)) * ∑ u : Fin N,
        ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => isQualHole b r hN1 β u cfg i),
          jointWeight d l N p q cfg / rhoGap d l N i (D₀_src d b r + 1) u cfg.1 := by
    rw [Finset.sum_comm]
    trans ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ i : X d l, ∑ u : Fin N,
      (if i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D then
        (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
      (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) ^ 2
    · apply Finset.sum_congr rfl; intro cfg _; exact Finset.sum_comm
    rw [Finset.sum_comm]
    trans ∑ i ∈ box d l z_D s_D, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ u : Fin N,
      (if i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D then
        (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
      (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) ^ 2
    · symm; apply Finset.sum_subset (subset_univ _); intro i _ hiD
      apply Finset.sum_eq_zero; intro cfg _; apply Finset.sum_eq_zero; intro u _
      rw [if_neg (fun h => hiD (mem_inter.mp h).2), zero_mul]
    apply Finset.sum_congr rfl; intro i hiD
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro cfg _
    by_cases hq : isQualHole b r hN1 β u cfg i
    · have hmem : i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hq⟩, hiD⟩
      have hrho_nn : 0 ≤ rhoGap d l N i (D₀_src d b r + 1) u cfg.1 :=
        (rhoGap_bounds d l N hN1 i (D₀_src d b r + 1) u cfg.1).1
      rw [if_pos hmem, if_pos hq, one_div_pow, Real.sq_sqrt hrho_nn]; ring
    · have hnot : i ∉ qualSet b r hN1 β u cfg ∩ box d l z_D s_D := fun h =>
        hq (mem_filter.mp (mem_inter.mp h).1).2
      rw [if_neg hnot, if_neg hq, zero_mul, mul_zero]
  rw [hrew]
  have hD_card : ((box d l z_D s_D).card : ℝ) = (s_D : ℝ) ^ d := by
    rw [card_box d l z_D s_D hs_hi, Nat.cast_pow]
  calc ∑ i ∈ box d l z_D s_D, (1 / (N : ℝ)) * ∑ u : Fin N, _
      ≤ ∑ _i ∈ box d l z_D s_D, (C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8)) :=
        Finset.sum_le_sum fun i _ => expect_inv_rhoGap_Q17 hd hβ hL hr_lo (le_trans hrs hs_hi) hN_Q16 i
    _ = (s_D : ℝ) ^ d * C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8) := by
        rw [Finset.sum_const, nsmul_eq_mul, hD_card, mul_assoc]

open Classical in
/-- Factor 2 bound for Term 1: weighted sum of `locEnergy` bounded by `12 * 7^d * r^(1/8) * E_energy`. -/
private lemma term1_F2_le {d l N b r : ℕ} (hd : 3 ≤ d) (hb1 : 1 ≤ b) (hN1 : 1 ≤ N)
    (hr120 : (120 * b) ^ (8 * d) ≤ r) (hr16 : 16 ≤ r) [NeZero ((l + 3) / b)]
    {β q θ : ℝ} (hβ16 : 16 ≤ β) (h2β_le_N : 2 * β ≤ (N : ℝ)) (hq0 : 0 < q) (hq14 : q ≤ 1 / 4)
    (z z_D : X d l) (s_D : ℕ) :
    let p : ℝ := β / (N : ℝ)
    let v_of (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex) : H0 ex → ℝ :=
      (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)
    let locE (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) : ℝ :=
      locEnergy (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
        p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) i (D₀_src d b r)
    let E_energy : ℝ := ∑ ex : Exposure d l N,
      if hval : isValidExposure d l N ∅ ex then
        expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
      else 0
    ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ i : X d l,
      (if i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D then
        (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
      (Real.sqrt (locE cfg i)) ^ 2 ≤
    12 * (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) * E_energy := by
  dsimp only
  let p : ℝ := β / (N : ℝ)
  let v_of (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex) : H0 ex → ℝ :=
    (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)
  let locE (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) : ℝ :=
    locEnergy (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
      p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) i (D₀_src d b r)
  let E_energy : ℝ := ∑ ex : Exposure d l N,
    if hval : isValidExposure d l N ∅ ex then
      expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
    else 0
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos (by linarith) hNpos
  have hp12 : p ≤ 1 / 2 := by dsimp only [p]; rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
  have hw_nn := jointWeight_nonneg d l N hp_pos.le (by linarith) hq0.le (by linarith)
  obtain ⟨hD1, _, hDhi⟩ := D₀_src_bounds hd hb1 hr120
  have hle1 : ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ i : X d l,
      (if i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D then
        (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) * (Real.sqrt (locE cfg i)) ^ 2 ≤
      ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * ∑ i : X d l, locE cfg i := by
    have hper_u : ∀ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ i : X d l,
        (if i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D then
          (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) * (Real.sqrt (locE cfg i)) ^ 2 ≤
        (1 / (N : ℝ)) * ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * ∑ i : X d l, locE cfg i := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro cfg _
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
      have hloc_nn : 0 ≤ locE cfg i := locEnergy_nonneg _ _ hp_pos.le _ i _
      rw [Real.sq_sqrt hloc_nn]
      split_ifs
      · ring_nf; exact le_rfl
      · rw [zero_mul]; exact mul_nonneg (by positivity) (mul_nonneg (hw_nn cfg) hloc_nn)
    calc ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ i : X d l, _
        ≤ ∑ _u : Fin N, ((1 / (N : ℝ)) * ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            jointWeight d l N p q cfg * ∑ i : X d l, locE cfg i) := Finset.sum_le_sum fun u _ => hper_u u
      _ = _ := by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNpos.ne']
  have h2D5 : (2 * (D₀_src d b r : ℝ) + 5) ^ d ≤ (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) := by
    have hD1R : (1 : ℝ) ≤ (D₀_src d b r : ℝ) := by exact_mod_cast hD1
    have hbase : 2 * (D₀_src d b r : ℝ) + 5 ≤ 7 * (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) := by linarith
    calc (2 * (D₀_src d b r : ℝ) + 5) ^ d
        ≤ (7 * (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ)))) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ)))) d,
              ← Real.rpow_mul hr_pos.le]; congr 2; field_simp [hd_pos.ne']
  have hE_eq : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          dotProduct (fun j : H0 (extractExposure d l N ∅ cfg.1 cfg.2) =>
            f_src b r hN1 β p q θ z (extractExposure d l N ∅ cfg.1 cfg.2) j.1)
            (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) = E_energy := by
    have hgroup : ∀ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          dotProduct (fun j : H0 (extractExposure d l N ∅ cfg.1 cfg.2) =>
            f_src b r hN1 β p q θ z (extractExposure d l N ∅ cfg.1 cfg.2) j.1)
            (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) =
        ∑ ex : Exposure d l N,
          if hval : isValidExposure d l N ∅ ex then
            (if extractExposure d l N ∅ cfg.1 cfg.2 = ex then jointWeight d l N p q cfg else 0) *
              dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
          else 0 := by
      intro cfg; symm
      rw [Finset.sum_eq_single (extractExposure d l N ∅ cfg.1 cfg.2)]
      · rw [dif_pos (extractExposure_valid d l N ∅ cfg.1 cfg.2), if_pos rfl]
      · intro ex _ hne; by_cases hv : isValidExposure d l N ∅ ex
        · rw [dif_pos hv, if_neg (Ne.symm hne), zero_mul]
        · rw [dif_neg hv]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hgroup]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ex _
    by_cases hv : isValidExposure d l N ∅ ex
    · simp only [hv, ↓reduceDIte, expProb, Finset.sum_mul]
    · simp only [hv, ↓reduceDIte, Finset.sum_const_zero]
  refine hle1.trans ?_
  calc ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg * ∑ i : X d l, locE cfg i
      ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg *
          (12 * (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) *
            dotProduct (fun j : H0 (extractExposure d l N ∅ cfg.1 cfg.2) =>
              f_src b r hN1 β p q θ z (extractExposure d l N ∅ cfg.1 cfg.2) j.1)
              (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2))) := by
        apply Finset.sum_le_sum; intro cfg _
        apply mul_le_mul_of_nonneg_left _ (hw_nn cfg)
        have hloc := sum_locEnergy_le_Q19 (extractExposure d l N ∅ cfg.1 cfg.2)
          (extractExposure_valid d l N ∅ cfg.1 cfg.2) hp_pos.le hp12 hq0 (by linarith)
          (fun j => f_src b r hN1 β p q θ z (extractExposure d l N ∅ cfg.1 cfg.2) j.1) (D₀_src d b r)
        have hdot_nn : 0 ≤ dotProduct (fun j : H0 (extractExposure d l N ∅ cfg.1 cfg.2) =>
            f_src b r hN1 β p q θ z (extractExposure d l N ∅ cfg.1 cfg.2) j.1)
            (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) :=
          resolvent_dot_nonneg _ _ hp_pos.le (by linarith) hq0 (by linarith) _
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2D5 (by norm_num : (0 : ℝ) ≤ 12)) hdot_nn
        have hrew : 12 * ((7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8)) *
            dotProduct (fun j : H0 (extractExposure d l N ∅ cfg.1 cfg.2) =>
              f_src b r hN1 β p q θ z (extractExposure d l N ∅ cfg.1 cfg.2) j.1)
              (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) =
            12 * (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) *
            dotProduct (fun j : H0 (extractExposure d l N ∅ cfg.1 cfg.2) =>
              f_src b r hN1 β p q θ z (extractExposure d l N ∅ cfg.1 cfg.2) j.1)
              (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) := by ring
        rw [hrew] at hmul
        exact hloc.trans hmul
    _ = 12 * (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) * E_energy := by
        rw [← hE_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro cfg _; ring

open Classical in
/-- Term 1 bound on any box `D = box d l z_D s_D` (`r ≤ s_D ≤ l + 3`). -/
lemma region_term1_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r s_D : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hrs : r ≤ s_D) (hs_hi : s_D ≤ l + 3)
    (hN : N_Q21 d l β r ≤ N) (z z_D : X d l) :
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
    let v_ext (ex : Exposure d l N) (i : X d l) : ℝ :=
      if hval : isValidExposure d l N ∅ ex then
        if hi : i ∈ expHoles ex 0 then v_of ex hval ⟨i, hi⟩ else 0
      else 0
    let w_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : X d l → ℝ :=
      physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
        p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l)
    let E_energy : ℝ := ∑ ex : Exposure d l N,
      if hval : isValidExposure d l N ∅ ex then
        expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
      else 0
    (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        (if normOk b r hN1 β θ z u cfg then
          ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
            |v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i -
              w_u u cfg (exitHole b r hN1 β u cfg i)|
         else 0)) ≤
    C_T1 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * Real.sqrt E_energy := by
  dsimp only
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  let θ : ℝ := 1 - bL d l N p q
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have hN_Q16 : N_Q16 d l β r ≤ N := le_trans (le_max_left _ _) hN
  have hN_Q5 : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN_Q16
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_Q5
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  haveI : NeZero ((l + 3) / b) := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  obtain ⟨_, hr120, hr16, _, hq0, hq14, _, _, _⟩ := r_Q16_basic_bounds hd hβ hr_lo (le_trans hrs hs_hi)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hs_pos : (0 : ℝ) < (s_D : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2β_le_N : 2 * β ≤ (N : ℝ) := by
    have h1 : Nat.ceil (2 * β) + 1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_trans (Nat.le_succ _) h1))
  have hp_pos : 0 < p := div_pos (by linarith) hNpos
  have hp12 : p ≤ 1 / 2 := by dsimp only [p]; rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
  have hw_nn := jointWeight_nonneg d l N hp_pos.le (by linarith) hq0.le (by linarith)
  let v_of (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex) : H0 ex → ℝ :=
    (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)
  let v_ext (ex : Exposure d l N) (i : X d l) : ℝ :=
    if hval : isValidExposure d l N ∅ ex then
      if hi : i ∈ expHoles ex 0 then v_of ex hval ⟨i, hi⟩ else 0
    else 0
  let w_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : X d l → ℝ :=
    physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
      p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l)
  let E_energy : ℝ := ∑ ex : Exposure d l N,
    if hval : isValidExposure d l N ∅ ex then
      expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
    else 0
  let locE (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) : ℝ :=
    locEnergy (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
      p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) i (D₀_src d b r)
  let C_pre : ℝ := 14 * Real.sqrt ((d : ℝ) * β) * (r : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / (8 * (d : ℝ)))
  let Ω₃ := Fin N × ((SwitchCfg d l N × SoftCfg d l) × X d l)
  let W₃ (x : Ω₃) : ℝ :=
    if x.2.2 ∈ qualSet b r hN1 β x.1 x.2.1 ∩ box d l z_D s_D then
      (1 / (N : ℝ)) * jointWeight d l N p q x.2.1
    else 0
  let A₃ (x : Ω₃) : ℝ := 1 / Real.sqrt (rhoGap d l N x.2.2 (D₀_src d b r + 1) x.1 x.2.1.1)
  let B₃ (x : Ω₃) : ℝ := Real.sqrt (locE x.2.1 x.2.2)
  have hW₃_nn : ∀ x : Ω₃, 0 ≤ W₃ x := fun x => by
    dsimp only [W₃]; split_ifs <;> [exact mul_nonneg (by positivity) (hw_nn _); exact le_rfl]
  have hcs := weighted_cs_le (univ : Finset Ω₃) (w := W₃) (a := A₃) (b := B₃)
    (fun x _ => hW₃_nn x) (fun _ _ => by dsimp only [A₃]; positivity) (fun _ _ => Real.sqrt_nonneg _)
  have hsum_Ω₃ : ∀ F : Ω₃ → ℝ, ∑ x : Ω₃, F x =
      ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ i : X d l, F (u, (cfg, i)) := fun F => by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro u _
    exact Fintype.sum_prod_type _
  have hF1 : ∑ x : Ω₃, W₃ x * (A₃ x) ^ 2 ≤ (s_D : ℝ) ^ d * C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8) := by
    rw [hsum_Ω₃]
    exact term1_F1_le hd hβ hL hr_lo hrs hs_hi hN_Q16 hN1 z_D
  have hF2 : ∑ x : Ω₃, W₃ x * (B₃ x) ^ 2 ≤ 12 * (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) * E_energy := by
    rw [hsum_Ω₃]
    exact term1_F2_le hd hb1 hN1 hr120 hr16 hβ16 h2β_le_N hq0 hq14 z z_D s_D
  have hsum_bd : (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          (if normOk b r hN1 β θ z u cfg then
            ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
              |v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i -
                w_u u cfg (exitHole b r hN1 β u cfg i)|
           else 0) ≤
      C_pre * ∑ x : Ω₃, W₃ x * A₃ x * B₃ x := by
    rw [hsum_Ω₃, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro cfg _
    by_cases hok : normOk b r hN1 β θ z u cfg
    · rw [if_pos hok, Finset.mul_sum, Finset.mul_sum]
      calc ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
              (1 / (N : ℝ)) * (jointWeight d l N p q cfg *
                |v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - w_u u cfg (exitHole b r hN1 β u cfg i)|)
          = ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
              ((1 / (N : ℝ)) * jointWeight d l N p q cfg) *
                |v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - w_u u cfg (exitHole b r hN1 β u cfg i)| :=
            Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
              C_pre * (W₃ (u, (cfg, i)) * A₃ (u, (cfg, i)) * B₃ (u, (cfg, i))) := by
            apply Finset.sum_le_sum; intro i hi
            have hqi : isQualHole b r hN1 β u cfg i := (mem_filter.mp (mem_inter.mp hi).1).2
            dsimp only [W₃, A₃, B₃]; rw [if_pos hi]
            have hp := term1_ptwise_le hd hb1 hN1 hL_200 hr120 hr16 (q := q) (θ := θ) hβ16 h2β_le_N z u cfg i hqi
            have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)) (hw_nn cfg))
            have hrew : (1 / (N : ℝ)) * jointWeight d l N p q cfg *
                (C_pre * (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) * Real.sqrt (locE cfg i)) =
              C_pre * ((1 / (N : ℝ)) * jointWeight d l N p q cfg *
                (1 / Real.sqrt (rhoGap d l N i (D₀_src d b r + 1) u cfg.1)) * Real.sqrt (locE cfg i)) := by ring
            exact hm.trans (le_of_eq hrew)
        _ ≤ ∑ i : X d l, C_pre * (W₃ (u, (cfg, i)) * A₃ (u, (cfg, i)) * B₃ (u, (cfg, i))) :=
            Finset.sum_le_univ_sum_of_nonneg fun i =>
              mul_nonneg (by dsimp only [C_pre]; positivity)
                (mul_nonneg (mul_nonneg (hW₃_nn _) (by dsimp only [A₃]; positivity)) (Real.sqrt_nonneg _))
        _ = C_pre * ∑ i : X d l, W₃ (u, (cfg, i)) * A₃ (u, (cfg, i)) * B₃ (u, (cfg, i)) :=
            (Finset.mul_sum _ _ _).symm
    · rw [if_neg hok, mul_zero, mul_zero]
      exact mul_nonneg (by dsimp only [C_pre]; positivity)
        (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hW₃_nn _) (by dsimp only [A₃]; positivity)) (Real.sqrt_nonneg _))
  have hE_nn : 0 ≤ E_energy := Finset.sum_nonneg fun ex _ => by
    by_cases hv : isValidExposure d l N ∅ ex
    · rw [dif_pos hv]
      have hep_nn : 0 ≤ expProb d l N p q ∅ ex :=
        Finset.sum_nonneg fun cfg _ => by split_ifs; exact hw_nn cfg; exact le_rfl
      exact mul_nonneg hep_nn (resolvent_dot_nonneg ex hv hp_pos.le (by linarith) hq0 (by linarith) _)
    · rw [dif_neg hv]
  have hcs_prod : Real.sqrt (∑ x : Ω₃, W₃ x * (A₃ x) ^ 2) * Real.sqrt (∑ x : Ω₃, W₃ x * (B₃ x) ^ 2) ≤
      Real.sqrt ((s_D : ℝ) ^ d * C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8)) *
      Real.sqrt (12 * (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) * E_energy) :=
    mul_le_mul (Real.sqrt_le_sqrt hF1) (Real.sqrt_le_sqrt hF2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsqrt_simp : (4 / (s_D : ℝ) ^ d) * C_pre *
      (Real.sqrt ((s_D : ℝ) ^ d * C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8)) *
       Real.sqrt (12 * (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) * E_energy)) =
      C_T1 d β * ((s_D : ℝ) ^ (-(d : ℝ) / 2) * (r : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / (8 * (d : ℝ)))) * Real.sqrt E_energy := by
    have h1 : Real.sqrt ((s_D : ℝ) ^ d * C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8)) *
        Real.sqrt (12 * (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) * E_energy) =
        Real.sqrt (12 * (7 : ℝ) ^ d * C_Q17_rho d β) * Real.sqrt ((s_D : ℝ) ^ d) *
          (r : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt E_energy := by
      rw [← Real.sqrt_mul (by have := C_Q17_rho_pos (d := d) (β := β); positivity)]
      have hre : (s_D : ℝ) ^ d * C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8) *
          (12 * (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) * E_energy) =
          (12 * (7 : ℝ) ^ d * C_Q17_rho d β) * (s_D : ℝ) ^ d *
            ((r : ℝ) ^ ((3 : ℝ) / 8) * (r : ℝ) ^ ((1 : ℝ) / 8)) * E_energy := by ring
      rw [hre, ← Real.rpow_add hr_pos, show (3 : ℝ) / 8 + 1 / 8 = 1 / 2 by norm_num]
      rw [Real.sqrt_mul (by have := C_Q17_rho_pos (d := d) (β := β); positivity),
          Real.sqrt_mul (by have := C_Q17_rho_pos (d := d) (β := β); positivity),
          Real.sqrt_mul (by have := C_Q17_rho_pos (d := d) (β := β); positivity)]
      have hr14 : Real.sqrt ((r : ℝ) ^ ((1 : ℝ) / 2)) = (r : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le]; congr 1; norm_num
      rw [hr14]
    have h2 : Real.sqrt ((d : ℝ) * β) * Real.sqrt (12 * (7 : ℝ) ^ d * C_Q17_rho d β) =
        Real.sqrt (12 * (7 : ℝ) ^ d * (d : ℝ) * β * C_Q17_rho d β) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have h3 : Real.sqrt ((s_D : ℝ) ^ d) / (s_D : ℝ) ^ d = (s_D : ℝ) ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (s_D : ℝ) d, ← Real.rpow_mul hs_pos.le, ← Real.rpow_sub hs_pos]
      congr 1; ring
    have h4 : (r : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / (8 * (d : ℝ))) * (r : ℝ) ^ ((1 : ℝ) / 4) =
        (r : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / (8 * (d : ℝ))) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    rw [h1]; dsimp only [C_pre, C_T1]
    calc 4 / (s_D : ℝ) ^ d * (14 * Real.sqrt ((d : ℝ) * β) * (r : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / (8 * (d : ℝ)))) *
          (Real.sqrt (12 * (7 : ℝ) ^ d * C_Q17_rho d β) * Real.sqrt ((s_D : ℝ) ^ d) * (r : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt E_energy)
        = 56 * (Real.sqrt ((d : ℝ) * β) * Real.sqrt (12 * (7 : ℝ) ^ d * C_Q17_rho d β)) *
            ((Real.sqrt ((s_D : ℝ) ^ d) / (s_D : ℝ) ^ d) *
              ((r : ℝ) ^ ((1 : ℝ) / 4 + (1 : ℝ) / (8 * (d : ℝ))) * (r : ℝ) ^ ((1 : ℝ) / 4))) * Real.sqrt E_energy := by ring
      _ = _ := by rw [h2, h3, h4]
  have hexp_le : (s_D : ℝ) ^ (-(d : ℝ) / 2) * (r : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / (8 * (d : ℝ))) ≤
      (r : ℝ) ^ ((2 - (d : ℝ)) / 2) := by
    have hrsR : (r : ℝ) ≤ (s_D : ℝ) := by exact_mod_cast hrs
    have h1 : (s_D : ℝ) ^ (-(d : ℝ) / 2) ≤ (r : ℝ) ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hr_pos hrsR (by linarith)
    have h2 : (r : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / (8 * (d : ℝ))) ≤ (r : ℝ) ^ (1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hr1
      have h8d : (1 : ℝ) / (8 * (d : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    calc (s_D : ℝ) ^ (-(d : ℝ) / 2) * (r : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / (8 * (d : ℝ)))
        ≤ (r : ℝ) ^ (-(d : ℝ) / 2) * (r : ℝ) ^ (1 : ℝ) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg hr_pos.le _)
      _ = (r : ℝ) ^ ((2 - (d : ℝ)) / 2) := by rw [← Real.rpow_add hr_pos]; congr 1; ring
  calc (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, _)
      ≤ (4 / (s_D : ℝ) ^ d) * (C_pre * ∑ x : Ω₃, W₃ x * A₃ x * B₃ x) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ ≤ (4 / (s_D : ℝ) ^ d) * C_pre *
          (Real.sqrt ((s_D : ℝ) ^ d * C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8)) *
           Real.sqrt (12 * (7 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) * E_energy)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcs.trans hcs_prod) (by dsimp only [C_pre]; positivity)
    _ = C_T1 d β * ((s_D : ℝ) ^ (-(d : ℝ) / 2) * (r : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / (8 * (d : ℝ)))) * Real.sqrt E_energy :=
        hsqrt_simp
    _ ≤ C_T1 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * Real.sqrt E_energy :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (C_T1_nonneg d β)) (Real.sqrt_nonneg _)

end Term1

section Term2

open Classical in
/-- Group within-block discrepancies over `J ∩ box z_D s_D` by coarse exit block `z' ∈ Q_D`. -/
private lemma term2_group_z {d l N b r s_D : ℕ} (hd : 3 ≤ d) (hb1 : 1 ≤ b)
    (hbM : 6 * LatticeNash.M_star d ≤ b) (hN1 : 1 ≤ N) (hL_200 : 200 * b ≤ l + 3)
    (hr120 : (120 * b) ^ (8 * d) ≤ r) (hrs : r ≤ s_D) [NeZero ((l + 3) / b)]
    (β : ℝ) (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (z_D : X d l)
    (w_fn : (SwitchCfg d l N × SoftCfg d l) → X d l → ℝ) :
    let m := (l + 3) / b
    let Q_D := coarseBox d m (boxCoverCorner z_D s_D) (boxCoverSide l b s_D)
    let W_u := coarseExt d l N b (by omega) Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) w_fn cfg
    let mult (z' : TPt d m) : ℕ :=
      ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
    ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
      |w_fn cfg (exitHole b r hN1 β u cfg i) - W_u (exitBlock b r hN1 β u cfg i)| ≤
    ∑ z' ∈ Q_D, (mult z' : ℝ) *
      Real.sqrt (C_blk d b * fineHoleDirichletLocal d l b z' (B_empty u cfg) (w_fn cfg)) := by
  dsimp only
  let m := (l + 3) / b
  let Q_D := coarseBox d m (boxCoverCorner z_D s_D) (boxCoverSide l b s_D)
  let W_u := coarseExt d l N b (by omega) Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) w_fn cfg
  have hmaps : ∀ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D, exitBlock b r hN1 β u cfg i ∈ Q_D := fun i hi =>
    exitBlock_mem_coarseBox hd hb1 hN1 hL_200 hr120 hrs u cfg z_D (mem_inter.mp hi).2
      (mem_filter.mp (mem_inter.mp hi).1).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum; intro z' _
  calc ∑ i ∈ (qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z'),
          |w_fn cfg (exitHole b r hN1 β u cfg i) - W_u (exitBlock b r hN1 β u cfg i)|
      ≤ ∑ _i ∈ (qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z'),
          Real.sqrt (C_blk d b * fineHoleDirichletLocal d l b z' (B_empty u cfg) (w_fn cfg)) := by
        apply Finset.sum_le_sum; intro i hi
        have hqi : isQualHole b r hN1 β u cfg i := (mem_filter.mp (mem_inter.mp (mem_filter.mp hi).1).1).2
        have hzeq : exitBlock b r hN1 β u cfg i = z' := (mem_filter.mp hi).2
        have hspec := qualHole_exit_spec hd hb1 hN1 hL_200 u cfg hqi
        dsimp only at hspec
        rw [hzeq]
        have hW_eq : W_u z' = w_fn cfg (cleanBlockRep d l b (B_empty u cfg) z') := by
          dsimp only [W_u, coarseExt]; rw [if_pos hqi.2.1, ← hzeq, hspec.2.2.2.1, hzeq]
        rw [hW_eq]
        have hclean : ¬ isDirtyType1 d l b (B_empty u cfg) z' := hzeq ▸ hspec.2.2.1
        have hrep := cleanBlockRep_spec hd hbM hL_200 hclean
        have hdiff := same_block_hole_diff_le hd hbM hL_200 hclean
          (hzeq ▸ hspec.2.2.2.2.1) hrep.1 hspec.2.2.2.2.2.1 hrep.2 (w_fn cfg)
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdiff
    _ = (((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card : ℝ) *
          Real.sqrt (C_blk d b * fineHoleDirichletLocal d l b z' (B_empty u cfg) (w_fn cfg)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- Factor 1 bound for Term 2: second moment of fiber multiplicities summed over `Q_D`. -/
private lemma term2_F1_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r s_D : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hrs : r ≤ s_D) (hs_hi : s_D ≤ l + 3)
    (hN : N_Q21 d l β r ≤ N) (hN1 : 1 ≤ N) [NeZero ((l + 3) / b0_coarse d β)] (z z_D : X d l) :
    let b := b0_coarse d β
    let m := (l + 3) / b
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    let θ : ℝ := 1 - bL d l N p q
    let Q_D := coarseBox d m (boxCoverCorner z_D s_D) (boxCoverSide l b s_D)
    let mult (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (z' : TPt d m) : ℕ :=
      ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
    ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ z' : TPt d m,
      (if normOk b r hN1 β θ z u cfg ∧ z' ∈ Q_D then (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
        (mult u cfg z' : ℝ) ^ 2 ≤
    (9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d * (s_D : ℝ) ^ d *
      momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) := by
  dsimp only
  let b := b0_coarse d β
  let m := (l + 3) / b
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  let θ : ℝ := 1 - bL d l N p q
  let s_Q := boxCoverSide l b s_D
  let Q_D := coarseBox d m (boxCoverCorner z_D s_D) s_Q
  let mult (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (z' : TPt d m) : ℕ :=
    ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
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
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  obtain ⟨hr2b, _, _, _, hq0, hq14, hq_lo, _, _⟩ := r_Q16_basic_bounds hd hβ hr_lo (le_trans hrs hs_hi)
  have h2β_le_N : 2 * β ≤ (N : ℝ) := by
    have h1 : Nat.ceil (2 * β) + 1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_trans (Nat.le_succ _) h1))
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr (by linarith)
  have hw_nn := jointWeight_nonneg d l N hp0 hp1 hq0.le (by linarith)
  have hw_sum := sum_jointWeight_eq_one d l N p q
  have hmarg : ∀ τ : SwitchCfg d l N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => cfg.1 = τ),
        jointWeight d l N p q cfg = bernWeight d l N p τ :=
    BoxVarianceAvg.sum_jointWeight_filter_fst p q
  have hpeff_pos : 0 < p_eff d β := by
    unfold p_eff p_boot; exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  obtain ⟨_, hsQ_le_m, _, hsQ_le_9⟩ := boxCoverSide_bounds hb1 hL_200 (by omega : 2 * b ≤ s_D) hs_hi
  have hper_u : ∀ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ z' : TPt d m,
      (if normOk b r hN1 β θ z u cfg ∧ z' ∈ Q_D then (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
        (mult u cfg z' : ℝ) ^ 2 ≤
      (1 / (N : ℝ)) * ((Q_D.card : ℝ) * (6 * (b : ℝ)) ^ (2 * d) * momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d)) := by
    intro u
    have hsp : ∀ S : Finset (X d l),
        (∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
          DetourFlowEnergy.M0_sp d * (1 + (rad : ℝ)) ^ alpha_coarse) →
        ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          G_seam d l N β cfg ∧ S ⊆ B_empty u cfg), jointWeight d l N p q cfg ≤ (p_eff d β) ^ S.card :=
      fun S hS => sparsity_Gseam_expBlocked hd hβ_boot hL_boot hN_boot hq_lo (by linarith) ∅ u S hS
    rw [Finset.sum_comm]
    have hper_z : ∀ z' ∈ Q_D, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        (if normOk b r hN1 β θ z u cfg ∧ z' ∈ Q_D then (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
          (mult u cfg z' : ℝ) ^ 2 ≤
        (1 / (N : ℝ)) * ((6 * (b : ℝ)) ^ (2 * d) * momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d)) := by
      intro z' hz'
      have hmom := radius_moment_bound (d := d) (l := l) (N := N) (b := b)
        hd (by linarith) le_rfl hN_b hL_200 (le_max_left _ _) hpeff_pos.le
        (p_eff_le_p0_coarse_of_ge hd hβ) (jointWeight d l N p q) hw_nn hw_sum
        Prod.fst hmarg (G_seam d l N β) (uDirty hN1 u) (B_empty u) hsp (2 * d) z'
      have hle_filt : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          (if normOk b r hN1 β θ z u cfg ∧ z' ∈ Q_D then (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
            (mult u cfg z' : ℝ) ^ 2 ≤
          (1 / (N : ℝ)) * (6 * (b : ℝ)) ^ (2 * d) *
            ∑ cfg ∈ univ.filter (goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β)),
              jointWeight d l N p q cfg *
                (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z' : ℝ) ^ (2 * d) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_le_sum; intro cfg _
        by_cases hgood : goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg
        · rw [if_pos hgood]
          have hcard := card_exitBlock_fiber_le r hd hb1 hN1 hL_200 β u cfg (box d l z_D s_D) z'
          have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
          rw [mul_pow, ← pow_mul, ← pow_mul, show d * 2 = 2 * d by ring] at hsq
          split_ifs
          · calc (1 / (N : ℝ)) * jointWeight d l N p q cfg * (mult u cfg z' : ℝ) ^ 2
                ≤ (1 / (N : ℝ)) * jointWeight d l N p q cfg *
                    ((6 * (b : ℝ)) ^ (2 * d) *
                      (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z' : ℝ) ^ (2 * d)) :=
                  mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity) (hw_nn cfg))
              _ = _ := by ring
          · rw [zero_mul]; exact mul_nonneg (by positivity) (mul_nonneg (hw_nn cfg) (by positivity))
        · rw [if_neg hgood, mul_zero]
          have hm0 : mult u cfg z' = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hi; exfalso; exact hgood (mem_filter.mp (mem_inter.mp hi).1).2.2.1
          rw [hm0, Nat.cast_zero, zero_pow (by norm_num), mul_zero]
      refine hle_filt.trans ?_
      rw [mul_assoc (1 / (N : ℝ))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmom (by positivity)) (by positivity)
    have hsub_Q : ∑ z' : TPt d m, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        (if normOk b r hN1 β θ z u cfg ∧ z' ∈ Q_D then (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
          (mult u cfg z' : ℝ) ^ 2 =
        ∑ z' ∈ Q_D, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        (if normOk b r hN1 β θ z u cfg ∧ z' ∈ Q_D then (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
          (mult u cfg z' : ℝ) ^ 2 := by
      symm; apply Finset.sum_subset (subset_univ _); intro z' _ hz'
      apply Finset.sum_eq_zero; intro cfg _; rw [if_neg (fun h => hz' h.2), zero_mul]
    rw [hsub_Q]
    calc ∑ z' ∈ Q_D, ∑ cfg : SwitchCfg d l N × SoftCfg d l, _
        ≤ ∑ _z' ∈ Q_D, ((1 / (N : ℝ)) * ((6 * (b : ℝ)) ^ (2 * d) * momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d))) :=
          Finset.sum_le_sum hper_z
      _ = (1 / (N : ℝ)) * ((Q_D.card : ℝ) * (6 * (b : ℝ)) ^ (2 * d) * momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hQ_bound : (Q_D.card : ℝ) * (6 * (b : ℝ)) ^ (2 * d) ≤
      (9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d * (s_D : ℝ) ^ d := by
    have hQc : (Q_D.card : ℝ) = (s_Q : ℝ) ^ d := by rw [card_coarseBox _ hsQ_le_m, Nat.cast_pow]
    rw [hQc]
    have hsQ_pow : (s_Q : ℝ) ^ d ≤ (9 : ℝ) ^ d * (s_D : ℝ) ^ d / (b : ℝ) ^ d := by
      calc (s_Q : ℝ) ^ d ≤ (9 * ((s_D : ℝ) / (b : ℝ))) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hsQ_le_9 d
        _ = (9 : ℝ) ^ d * (s_D : ℝ) ^ d / (b : ℝ) ^ d := by rw [mul_pow, div_pow, mul_div_assoc]
    calc (s_Q : ℝ) ^ d * (6 * (b : ℝ)) ^ (2 * d)
        ≤ ((9 : ℝ) ^ d * (s_D : ℝ) ^ d / (b : ℝ) ^ d) * (6 * (b : ℝ)) ^ (2 * d) :=
          mul_le_mul_of_nonneg_right hsQ_pow (by positivity)
      _ = (9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d * (s_D : ℝ) ^ d := by
          rw [mul_pow, show 2 * d = d + d by omega, pow_add (b : ℝ)]
          have hb_ne : ((b : ℝ) ^ d) ≠ 0 := (pow_pos hb_pos d).ne'
          field_simp [hb_ne]
  have hM_nn : 0 ≤ momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) :=
    momentConst_nonneg_of_pos (C_7_pos d).le (c_7_pos d) (γ_7_pos d) (2 * d)
  calc ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ z' : TPt d m, _
      ≤ ∑ _u : Fin N, ((1 / (N : ℝ)) * ((Q_D.card : ℝ) * (6 * (b : ℝ)) ^ (2 * d) * momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d))) :=
        Finset.sum_le_sum fun u _ => hper_u u
    _ = (Q_D.card : ℝ) * (6 * (b : ℝ)) ^ (2 * d) * momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hQ_bound hM_nn

open Classical in
/-- Term 2 bound on any box `D = box d l z_D s_D` (`r ≤ s_D ≤ l + 3`). -/
lemma region_term2_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r s_D : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hrs : r ≤ s_D) (hs_hi : s_D ≤ l + 3)
    (hN : N_Q21 d l β r ≤ N) (z z_D : X d l) :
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
    let W_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : TPt d ((l + 3) / b) → ℝ :=
      coarseExt d l N b (by omega) Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) (w_u u) cfg
    let E_energy : ℝ := ∑ ex : Exposure d l N,
      if hval : isValidExposure d l N ∅ ex then
        expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
      else 0
    (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        (if normOk b r hN1 β θ z u cfg then
          ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
            |w_u u cfg (exitHole b r hN1 β u cfg i) - W_u u cfg (exitBlock b r hN1 β u cfg i)|
         else 0)) ≤
    C_T2 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) := by
  dsimp only
  let b := b0_coarse d β
  let m := (l + 3) / b
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  let θ : ℝ := 1 - bL d l N p q
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have hN_Q16 : N_Q16 d l β r ≤ N := le_trans (le_max_left _ _) hN
  have hN_Q5 : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN_Q16
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_Q5
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  haveI : NeZero m := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  obtain ⟨_, hr120, hr16, _, hq0, hq14, _, _, _⟩ := r_Q16_basic_bounds hd hβ hr_lo (le_trans hrs hs_hi)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hs_pos : (0 : ℝ) < (s_D : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2β_le_N : 2 * β ≤ (N : ℝ) := by
    have h1 : Nat.ceil (2 * β) + 1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_trans (Nat.le_succ _) h1))
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr (by linarith)
  have hw_nn := jointWeight_nonneg d l N hp0 hp1 hq0.le (by linarith)
  let v_of (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex) : H0 ex → ℝ :=
    (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)
  let w_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : X d l → ℝ :=
    physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
      p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l)
  let W_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : TPt d m → ℝ :=
    coarseExt d l N b (by omega) Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) (w_u u) cfg
  let E_energy : ℝ := ∑ ex : Exposure d l N,
    if hval : isValidExposure d l N ∅ ex then
      expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
    else 0
  let s_Q := boxCoverSide l b s_D
  let Q_D := coarseBox d m (boxCoverCorner z_D s_D) s_Q
  let mult (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (z' : TPt d m) : ℕ :=
    ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
  let Ω₃ := Fin N × ((SwitchCfg d l N × SoftCfg d l) × TPt d m)
  let W₃ (x : Ω₃) : ℝ :=
    if normOk b r hN1 β θ z x.1 x.2.1 ∧ x.2.2 ∈ Q_D then
      (1 / (N : ℝ)) * jointWeight d l N p q x.2.1
    else 0
  let A₃ (x : Ω₃) : ℝ := (mult x.1 x.2.1 x.2.2 : ℝ)
  let B₃ (x : Ω₃) : ℝ := Real.sqrt (C_blk d b * fineHoleDirichletLocal d l b x.2.2 (B_empty x.1 x.2.1) (w_u x.1 x.2.1))
  have hW₃_nn : ∀ x : Ω₃, 0 ≤ W₃ x := fun x => by
    dsimp only [W₃]; split_ifs <;> [exact mul_nonneg (by positivity) (hw_nn _); exact le_rfl]
  have hcs := weighted_cs_le (univ : Finset Ω₃) (w := W₃) (a := A₃) (b := B₃)
    (fun x _ => hW₃_nn x) (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
  have hsum_Ω₃ : ∀ F : Ω₃ → ℝ, ∑ x : Ω₃, F x =
      ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ z' : TPt d m, F (u, (cfg, z')) := fun F => by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro u _
    exact Fintype.sum_prod_type _
  have hF1 : ∑ x : Ω₃, W₃ x * (A₃ x) ^ 2 ≤
      (9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d * (s_D : ℝ) ^ d *
        momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) := by
    rw [hsum_Ω₃]
    exact term2_F1_le hd hβ hL hr_lo hrs hs_hi hN hN1 z z_D
  have hF2 : ∑ x : Ω₃, W₃ x * (B₃ x) ^ 2 ≤ C_blk d b * (5 : ℝ) ^ d * (E_energy + (r : ℝ) ^ (2 - (d : ℝ))) := by
    have hD_avg := dirichlet_avg_le_Q21 hd hβ hL hr_lo (le_trans hrs hs_hi) hN z
    rw [hsum_Ω₃]
    have hstep : ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ z' : TPt d m,
        W₃ (u, (cfg, z')) * (B₃ (u, (cfg, z'))) ^ 2 ≤
        C_blk d b * (5 : ℝ) ^ d * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            (if u ∈ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2)
             then fineHoleDirichlet d l (B_empty u cfg) (w_u u cfg) else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro u _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro cfg _
      have hdir_nn : 0 ≤ fineHoleDirichlet d l (B_empty u cfg) (w_u u cfg) := fineHoleDirichlet_nonneg _ _ _ _
      by_cases hok : normOk b r hN1 β θ z u cfg
      · have hqu : u ∈ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) := hok.1
        rw [if_pos hqu]
        have hloc_sum := sum_fineHoleDirichletLocal_le hd hbM hL_200 (B_empty u cfg) (w_u u cfg)
        calc ∑ z' : TPt d m, W₃ (u, (cfg, z')) * (B₃ (u, (cfg, z'))) ^ 2
            ≤ ∑ z' : TPt d m, ((1 / (N : ℝ)) * jointWeight d l N p q cfg) *
                (C_blk d b * fineHoleDirichletLocal d l b z' (B_empty u cfg) (w_u u cfg)) := by
              apply Finset.sum_le_sum; intro z' _
              have hfl_nn : 0 ≤ fineHoleDirichletLocal d l b z' (B_empty u cfg) (w_u u cfg) := by
                unfold fineHoleDirichletLocal
                exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
              dsimp only [W₃, B₃]
              rw [Real.sq_sqrt (mul_nonneg (C_blk_pos (by omega) b).le hfl_nn)]
              split_ifs
              · exact le_rfl
              · rw [zero_mul]; exact mul_nonneg (mul_nonneg (by positivity) (hw_nn cfg))
                  (mul_nonneg (C_blk_pos (by omega) b).le hfl_nn)
          _ = ((1 / (N : ℝ)) * jointWeight d l N p q cfg * C_blk d b) *
                ∑ z' : TPt d m, fineHoleDirichletLocal d l b z' (B_empty u cfg) (w_u u cfg) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z' _; ring
          _ ≤ ((1 / (N : ℝ)) * jointWeight d l N p q cfg * C_blk d b) *
                ((5 : ℝ) ^ d * fineHoleDirichlet d l (B_empty u cfg) (w_u u cfg)) :=
              mul_le_mul_of_nonneg_left hloc_sum (mul_nonneg (mul_nonneg (by positivity) (hw_nn cfg)) (C_blk_pos (by omega) b).le)
          _ = _ := by ring
      · have hz0 : ∑ z' : TPt d m, W₃ (u, (cfg, z')) * (B₃ (u, (cfg, z'))) ^ 2 = 0 :=
          Finset.sum_eq_zero fun z' _ => by dsimp only [W₃]; rw [if_neg (fun h => hok h.1), zero_mul]
        rw [hz0]
        split_ifs
        · exact mul_nonneg (mul_nonneg (C_blk_pos (by omega) b).le (by positivity))
            (mul_nonneg (by positivity) (mul_nonneg (hw_nn cfg) hdir_nn))
        · simp
    exact hstep.trans (mul_le_mul_of_nonneg_left hD_avg (mul_nonneg (C_blk_pos (by omega) b).le (by positivity)))
  have hsum_bd : (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          (if normOk b r hN1 β θ z u cfg then
            ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
              |w_u u cfg (exitHole b r hN1 β u cfg i) - W_u u cfg (exitBlock b r hN1 β u cfg i)|
           else 0) ≤
      ∑ x : Ω₃, W₃ x * A₃ x * B₃ x := by
    rw [hsum_Ω₃, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro cfg _
    by_cases hok : normOk b r hN1 β θ z u cfg
    · rw [if_pos hok]
      have hgz := term2_group_z hd hb1 hbM hN1 hL_200 hr120 hrs β u cfg z_D (w_u u)
      calc (1 / (N : ℝ)) * (jointWeight d l N p q cfg * ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D, _)
          ≤ ((1 / (N : ℝ)) * jointWeight d l N p q cfg) *
              ∑ z' ∈ Q_D, (mult u cfg z' : ℝ) *
                Real.sqrt (C_blk d b * fineHoleDirichletLocal d l b z' (B_empty u cfg) (w_u u cfg)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hgz (mul_nonneg (by positivity) (hw_nn cfg))
        _ = ∑ z' ∈ Q_D, W₃ (u, (cfg, z')) * A₃ (u, (cfg, z')) * B₃ (u, (cfg, z')) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z' hz'
            dsimp only [W₃, A₃, B₃]; rw [if_pos ⟨hok, hz'⟩]; ring
        _ ≤ ∑ z' : TPt d m, W₃ (u, (cfg, z')) * A₃ (u, (cfg, z')) * B₃ (u, (cfg, z')) :=
            Finset.sum_le_univ_sum_of_nonneg fun z' =>
              mul_nonneg (mul_nonneg (hW₃_nn _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
    · rw [if_neg hok, mul_zero, mul_zero]
      exact Finset.sum_nonneg fun z' _ => mul_nonneg (mul_nonneg (hW₃_nn _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hE_nn : 0 ≤ E_energy := Finset.sum_nonneg fun ex _ => by
    by_cases hv : isValidExposure d l N ∅ ex
    · rw [dif_pos hv]
      have hep_nn : 0 ≤ expProb d l N p q ∅ ex :=
        Finset.sum_nonneg fun cfg _ => by split_ifs; exact hw_nn cfg; exact le_rfl
      exact mul_nonneg hep_nn (resolvent_dot_nonneg ex hv hp0 hp1 hq0 (by linarith) _)
    · rw [dif_neg hv]
  have hsqrt_E : Real.sqrt (E_energy + (r : ℝ) ^ (2 - (d : ℝ))) ≤
      Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2) := by
    have hr_sq : Real.sqrt ((r : ℝ) ^ (2 - (d : ℝ))) = (r : ℝ) ^ ((2 - (d : ℝ)) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    rw [← hr_sq]; exact sqrt_add_le_sqrt_add_sqrt hE_nn (Real.rpow_nonneg hr_pos.le _)
  have hsd_le : Real.sqrt ((s_D : ℝ) ^ d) / (s_D : ℝ) ^ d ≤ (r : ℝ) ^ ((2 - (d : ℝ)) / 2) := by
    have h1 : Real.sqrt ((s_D : ℝ) ^ d) / (s_D : ℝ) ^ d = (s_D : ℝ) ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (s_D : ℝ) d, ← Real.rpow_mul hs_pos.le, ← Real.rpow_sub hs_pos]
      congr 1; ring
    rw [h1]
    have hrsR : (r : ℝ) ≤ (s_D : ℝ) := by exact_mod_cast hrs
    exact (Real.rpow_le_rpow_of_nonpos hr_pos hrsR (by linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity])).trans
      (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
  have hM_nn : 0 ≤ momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) :=
    momentConst_nonneg_of_pos (C_7_pos d).le (c_7_pos d) (γ_7_pos d) (2 * d)
  calc (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, _)
      ≤ (4 / (s_D : ℝ) ^ d) * (Real.sqrt ((9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d * (s_D : ℝ) ^ d *
          momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d)) *
        Real.sqrt (C_blk d b * (5 : ℝ) ^ d * (E_energy + (r : ℝ) ^ (2 - (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left (hsum_bd.trans (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hF1)
          (Real.sqrt_le_sqrt hF2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (by positivity)
    _ = C_T2 d β * (Real.sqrt ((s_D : ℝ) ^ d) / (s_D : ℝ) ^ d) * Real.sqrt (E_energy + (r : ℝ) ^ (2 - (d : ℝ))) := by
        dsimp only [C_T2, b]
        have hsq1 : Real.sqrt ((9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d * (s_D : ℝ) ^ d *
            momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d)) *
            Real.sqrt (C_blk d b * (5 : ℝ) ^ d * (E_energy + (r : ℝ) ^ (2 - (d : ℝ)))) =
            Real.sqrt ((9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d *
              momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) * C_blk d b * (5 : ℝ) ^ d) *
            Real.sqrt ((s_D : ℝ) ^ d) * Real.sqrt (E_energy + (r : ℝ) ^ (2 - (d : ℝ))) := by
          rw [← Real.sqrt_mul (by positivity)]
          have hre : (9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d * (s_D : ℝ) ^ d *
              momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) *
              (C_blk d b * (5 : ℝ) ^ d * (E_energy + (r : ℝ) ^ (2 - (d : ℝ)))) =
              ((9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d *
                momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) * C_blk d b * (5 : ℝ) ^ d) *
              (s_D : ℝ) ^ d * (E_energy + (r : ℝ) ^ (2 - (d : ℝ))) := by ring
          have hCblk_nn : 0 ≤ C_blk d b := (C_blk_pos (by omega) b).le
          have hP1 : 0 ≤ (9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d *
              momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) * C_blk d b * (5 : ℝ) ^ d := by positivity
          have hP2 : 0 ≤ ((9 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) * (b : ℝ) ^ d *
              momentConst (C_7 d) (c_7 d) (γ_7 d) (2 * d) * C_blk d b * (5 : ℝ) ^ d) * (s_D : ℝ) ^ d :=
            mul_nonneg hP1 (by positivity)
          rw [hre, Real.sqrt_mul hP2, Real.sqrt_mul hP1]
        rw [hsq1]; ring
    _ ≤ C_T2 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsd_le (C_T2_nonneg d β)) hsqrt_E
          (Real.sqrt_nonneg _) (mul_nonneg (C_T2_nonneg d β) (Real.rpow_nonneg hr_pos.le _))

end Term2

end Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyTerms
