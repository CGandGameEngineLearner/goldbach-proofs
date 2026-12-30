import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
import Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrapBase
import Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAvg
import Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceQ5
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyFejer
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGap
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyPath
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGeom

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancySource

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CyclicFourierFejer
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposureBase
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DiscreteExposure
open Conjectures.EdgePublic.TothArcDiscrepancyRate.PhysTrajBwd
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.SparsityBootstrap
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceAssign
open Conjectures.EdgePublic.TothArcDiscrepancyRate.BoxVarianceQ5
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyFejer
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGap
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyPath
open Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyGeom

/-!
# Section 15.8 Qualified-Hole Source `F_u`, Conditional Expectation `f`, and (Q17)

Pure Mathlib (finite sums only):
1. Polynomial scale parameters `R_cap`, `D₀_src`, `n₀_src`, and thresholds `r₀_Q16`, `N_Q16`.
2. Qualified holes `isQualHole`, `qualSet`, exit period/hole/block maps, `normOk`, `F_src`,
   and exposure-averaged source `f_src` with exact tower property and L1 Jensen bound.
3. `prob_qualFail_Q17` and `expect_inv_rhoGap_Q17` proving eq (Q17).
-/

section ParametersAndThresholds

/-- Coarse radius cap `R_cap(d, b, r) = ⌊r^(1/(8d)) / (12 * b)⌋`. -/
noncomputable def R_cap (d b r : ℕ) : ℕ :=
  Nat.floor ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / (12 * (b : ℝ)))

/-- Fine ball radius & per-period jump cap `D₀_src(d, b, r) = 2 * b * (R_cap + 4)`. -/
noncomputable def D₀_src (d b r : ℕ) : ℕ :=
  2 * b * (R_cap d b r + 4)

/-- Maximum period count `n₀_src(r) = ⌈r^(1/4)⌉`. -/
noncomputable def n₀_src (r : ℕ) : ℕ :=
  Nat.ceil ((r : ℝ) ^ ((1 : ℝ) / 4))

/-- Minimum box side length `r₀_Q16(d, β)` ensuring all polynomial scale inequalities hold. -/
noncomputable def r₀_Q16 (d : ℕ) (β : ℝ) : ℕ :=
  let b := b0_coarse d β
  max (max (2 * b) ((120 * b) ^ (8 * d)))
    (Nat.ceil ((B_boot d β * (k_boot d β : ℝ)) ^ 2) + 2)

/-- Minimum slice count `N_Q16(d, l, β, r)` covering `N_Q5`, `D₀_src`, `r^d`, and `1/N` error terms. -/
noncomputable def N_Q16 (d l : ℕ) (β : ℝ) (r : ℕ) : ℕ :=
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  max (N_Q5 d l β r q)
    (max (max (D₀_src d b r + 1) (r ^ d + 1))
      (Nat.ceil (3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ d +
        (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t +
        8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t) + 1))

lemma R_cap_bounds {d b r : ℕ} (hd : 3 ≤ d) (hb : 1 ≤ b) (hr : (120 * b) ^ (8 * d) ≤ r) :
    10 ≤ R_cap d b r ∧
    (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / (24 * (b : ℝ)) ≤ (R_cap d b r : ℝ) ∧
    (R_cap d b r : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / (12 * (b : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hr_ge_pow : ((120 * b : ℕ) : ℝ) ^ (8 * d) ≤ (r : ℝ) := by exact_mod_cast hr
  have h120b_pos : (0 : ℝ) < (120 * (b : ℝ)) := by positivity
  have hr_root_ge : 120 * (b : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) := by
    have h1 := Real.rpow_le_rpow (by positivity) hr_ge_pow (by positivity : (0 : ℝ) ≤ 1 / (8 * (d : ℝ)))
    rw [Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul h120b_pos.le] at h1
    have hexp : ((8 * d : ℕ) : ℝ) * (1 / (8 * (d : ℝ))) = 1 := by push_cast; field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_one] at h1
    exact h1
  set X : ℝ := (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / (12 * (b : ℝ))
  have hX10 : 10 ≤ X := by
    dsimp only [X]; rw [le_div_iff₀ (by positivity)]; linarith
  have hR10 : 10 ≤ R_cap d b r := Nat.le_floor hX10
  have hR_le : (R_cap d b r : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hR_ge : X / 2 ≤ (R_cap d b r : ℝ) := by
    have hlt := Nat.lt_floor_add_one X
    change X < (R_cap d b r : ℝ) + 1 at hlt
    linarith
  refine ⟨hR10, ?_, hR_le⟩
  simpa [X, div_div, show 12 * (b : ℝ) * 2 = 24 * (b : ℝ) by ring] using hR_ge

lemma D₀_src_bounds {d b r : ℕ} (hd : 3 ≤ d) (hb : 1 ≤ b) (hr : (120 * b) ^ (8 * d) ≤ r) :
    1 ≤ D₀_src d b r ∧
    (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / 12 ≤ (D₀_src d b r : ℝ) ∧
    (D₀_src d b r : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) := by
  obtain ⟨hR10, hRlo, hRhi⟩ := R_cap_bounds hd hb hr
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨by unfold D₀_src; exact Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
  · unfold D₀_src; push_cast
    have h1 : (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / 12 = 2 * (b : ℝ) * ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / (24 * (b : ℝ))) := by
      field_simp [hb_pos.ne']; ring
    rw [h1]
    have h2 : (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / (24 * (b : ℝ)) ≤ (R_cap d b r : ℝ) + 4 := by linarith
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · unfold D₀_src; push_cast
    have hR4 : (R_cap d b r : ℝ) + 4 ≤ 2 * (R_cap d b r : ℝ) := by
      have : (10 : ℝ) ≤ (R_cap d b r : ℝ) := by exact_mod_cast hR10
      linarith
    calc 2 * (b : ℝ) * ((R_cap d b r : ℝ) + 4)
        ≤ 2 * (b : ℝ) * (2 * (R_cap d b r : ℝ)) := mul_le_mul_of_nonneg_left hR4 (by positivity)
      _ = 4 * (b : ℝ) * (R_cap d b r : ℝ) := by ring
      _ ≤ 4 * (b : ℝ) * ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / (12 * (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hRhi (by positivity)
      _ = (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / 3 := by field_simp [hb_pos.ne']; ring
      _ ≤ (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) := by
          have hnn : 0 ≤ (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) := Real.rpow_nonneg (Nat.cast_nonneg r) _
          linarith

lemma pigeonhole_R_cap_lt_n₀ {d b r : ℕ} (hd : 3 ≤ d) (hb : 1 ≤ b) (hr : (120 * b) ^ (8 * d) ≤ r) :
    (6 * b * R_cap d b r) ^ d < n₀_src r := by
  obtain ⟨hR10, _, hRhi⟩ := R_cap_bounds hd hb hr
  have hr_ge16 : 16 ≤ r := by
    have h1 : 120 ≤ 120 * b := by omega
    have h2 : 120 ^ 1 ≤ (120 * b) ^ (8 * d) :=
      (Nat.pow_le_pow_left h1 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hreal : ((6 * b * R_cap d b r : ℕ) : ℝ) ^ d < (n₀_src r : ℝ) := by
    have h1 : 6 * (b : ℝ) * (R_cap d b r : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / 2 := by
      calc 6 * (b : ℝ) * (R_cap d b r : ℝ)
          ≤ 6 * (b : ℝ) * ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / (12 * (b : ℝ))) :=
            mul_le_mul_of_nonneg_left hRhi (by positivity)
        _ = (r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / 2 := by field_simp [hb_pos.ne']; ring
    have hpow : ((6 * b * R_cap d b r : ℕ) : ℝ) ^ d ≤ (r : ℝ) ^ ((1 : ℝ) / 8) / (2 : ℝ) ^ d := by
      push_cast
      calc (6 * (b : ℝ) * (R_cap d b r : ℝ)) ^ d
          ≤ ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / 2) ^ d :=
            pow_le_pow_left₀ (by positivity) h1 d
        _ = ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ)))) ^ d / (2 : ℝ) ^ d := div_pow _ _ _
        _ = (r : ℝ) ^ ((1 : ℝ) / 8) / (2 : ℝ) ^ d := by
            rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hr_pos.le]
            congr 2; field_simp [hd_pos.ne']
    have h2d : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
    have hr18_le : (r : ℝ) ^ ((1 : ℝ) / 8) ≤ (r : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    have hlt_div : (r : ℝ) ^ ((1 : ℝ) / 8) / (2 : ℝ) ^ d < (r : ℝ) ^ ((1 : ℝ) / 8) :=
      div_lt_self (Real.rpow_pos_of_pos hr_pos _) h2d
    have hceil : (r : ℝ) ^ ((1 : ℝ) / 4) ≤ (n₀_src r : ℝ) := Nat.le_ceil _
    linarith
  exact_mod_cast (by simpa [Nat.cast_pow] using hreal : (((6 * b * R_cap d b r) ^ d : ℕ) : ℝ) < (n₀_src r : ℝ))

lemma r_Q16_basic_bounds {d l : ℕ} {β : ℝ} (hd : 3 ≤ d) (hβ : β₀_Q5 d ≤ β)
    {r : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hr_hi : r ≤ l + 3) :
    let b := b0_coarse d β
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    2 * b ≤ r ∧ (120 * b) ^ (8 * d) ≤ r ∧ 16 ≤ r ∧
    1 ≤ t ∧ 0 < q ∧ q ≤ 1 / 4 ∧
    B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q ∧
    (r : ℝ) ^ (2 - (d : ℝ)) ≤ t⁻¹ ∧
    (r : ℝ) ^ (-(d : ℝ) / 2) ≤ t⁻¹ := by
  dsimp only
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hr2b : 2 * b ≤ r := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hr_lo
  have hr120 : (120 * b) ^ (8 * d) ≤ r := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hr_lo
  have hr16 : 16 ≤ r := by
    have h1 : 120 ≤ 120 * b := by omega
    have h2 : 120 ^ 1 ≤ (120 * b) ^ (8 * d) :=
      (Nat.pow_le_pow_left h1 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hrd_le_V : (r : ℝ) ^ d ≤ (V d l : ℝ) := by
    unfold V; exact_mod_cast Nat.pow_le_pow_left hr_hi d
  have ht1 : 1 ≤ t := Real.one_le_rpow hr1 (by linarith)
  have hq0 : 0 < q := div_pos (by linarith) hV_pos
  have hq14 : q ≤ 1 / 4 := by
    dsimp only [q]
    have h1 : t / (V d l : ℝ) ≤ t / (r : ℝ) ^ d :=
      div_le_div_of_nonneg_left (by linarith) (pow_pos hr_pos d) hrd_le_V
    have h2 : t / (r : ℝ) ^ d = (r : ℝ) ^ ((-(d : ℝ) - 2) / 2) := by
      dsimp only [t]; rw [← Real.rpow_natCast (r : ℝ) d, ← Real.rpow_sub hr_pos]; congr 1; ring
    have h3 : (r : ℝ) ^ ((-(d : ℝ) - 2) / 2) ≤ (r : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have h4 : (r : ℝ) ^ (-2 : ℝ) ≤ 1 / 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      rw [inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr16
      nlinarith
    linarith
  have hq_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q := by
    dsimp only [q]
    apply div_le_div_of_nonneg_right _ hV_pos.le
    have hceil : Nat.ceil ((B_boot d β * (k_boot d β : ℝ)) ^ 2) + 2 ≤ r :=
      le_trans (le_max_right _ _) hr_lo
    have hsq_le : (B_boot d β * (k_boot d β : ℝ)) ^ 2 ≤ (r : ℝ) := by
      have h1 := Nat.le_ceil ((B_boot d β * (k_boot d β : ℝ)) ^ 2)
      have h2 : (Nat.ceil ((B_boot d β * (k_boot d β : ℝ)) ^ 2) : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (show Nat.ceil _ ≤ r by omega)
      linarith
    have hBk_nn : 0 ≤ B_boot d β * (k_boot d β : ℝ) := by
      have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
      have hpb : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
      have hC0 : 0 ≤ C0_boot d := zero_le_one.trans (C0_boot_ge_one d)
      unfold B_boot; positivity
    have hBk_le_sqrt : B_boot d β * (k_boot d β : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hBk_nn]
      exact Real.sqrt_le_sqrt hsq_le
    exact hBk_le_sqrt.trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
  have ht_inv : t⁻¹ = (r : ℝ) ^ ((2 - (d : ℝ)) / 2) := by
    dsimp only [t]; rw [← Real.rpow_neg hr_pos.le]; congr 1; ring
  have hr2d_le : (r : ℝ) ^ (2 - (d : ℝ)) ≤ t⁻¹ := by
    rw [ht_inv]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hrd2_le : (r : ℝ) ^ (-(d : ℝ) / 2) ≤ t⁻¹ := by
    rw [ht_inv]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  exact ⟨hr2b, hr120, hr16, ht1, hq0, hq14, hq_lo, hr2d_le, hrd2_le⟩

end ParametersAndThresholds

section QualifiedHolesAndSource

/-- Slice-`u` blocked set under the `T = ∅` exposure. -/
noncomputable def B_empty {d l N : ℕ} (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : Finset (X d l) :=
  expBlocked (extractExposure d l N ∅ cfg.1 cfg.2) (u.val * K_edge d l)

/-- Qualified-hole predicate `isQualHole` at slice `u` for §15.8. -/
def isQualHole {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N) (β : ℝ)
    (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) : Prop :=
  let m := (l + 3) / b
  let D_u := dirtySet d l N b cfg.1 (uDirty hN u) (B_empty u cfg)
  let σ : Equiv.Perm (X d l) := permOf d l N cfg.1
  i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧
  goodGeom d l N b Prod.fst (uDirty hN u) (B_empty u) (G_seam d l N β) cfg ∧
  coarseRadius d m D_u (blockOf d l b i) ≤ R_cap d b r ∧
  (∃ k < n₀_src r, ¬ inFilled D_u (blockOf d l b
    (realWalkPos d l N cfg.1 ((σ : X d l → X d l)^[k] i) (u.val * K_edge d l)))) ∧
  (∀ y ∈ ballX d l i (D₀_src d b r), realWalkJumps d l N cfg.1 y < D₀_src d b r) ∧
  ((r : ℝ) ^ d)⁻¹ ≤ rhoGap d l N i (D₀_src d b r + 1) u cfg.1

open Classical in
/-- Finset `J_u` of qualified seam holes at slice `u`. -/
noncomputable def qualSet {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N) (β : ℝ)
    (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : Finset (X d l) :=
  univ.filter (isQualHole b r hN β u cfg)

open Classical in
lemma qualSet_subset_H0 {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N) (β : ℝ)
    (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) :
    qualSet b r hN β u cfg ⊆ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 := by
  intro i hi
  exact (mem_filter.mp hi).2.1

open Classical in
/-- First period index `k < n₀_src r` at which the real walk from `i` exits `inFilled D_u` at slice `u`. -/
noncomputable def exitPeriod {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N) (β : ℝ)
    (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) : ℕ :=
  let D_u := dirtySet d l N b cfg.1 (uDirty hN u) (B_empty u cfg)
  let σ : Equiv.Perm (X d l) := permOf d l N cfg.1
  if h : ∃ k : ℕ, ¬ inFilled D_u (blockOf d l b
      (realWalkPos d l N cfg.1 ((σ : X d l → X d l)^[k] i) (u.val * K_edge d l)))
  then Nat.find h else 0

open Classical in
/-- Exit fine vertex `y_end` at slice `u` for a qualified hole `i`. -/
noncomputable def exitHole {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N) (β : ℝ)
    (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) : X d l :=
  realWalkPos d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[exitPeriod b r hN β u cfg i] i)
    (u.val * K_edge d l)

open Classical in
/-- Exit clean coarse block `z_end = blockOf (exitHole i)`. -/
noncomputable def exitBlock {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N) (β : ℝ)
    (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) : TPt d ((l + 3) / b) :=
  blockOf d l b (exitHole b r hN β u cfg i)

open Classical in
/-- Complete bundle of deterministic properties satisfied by every qualified hole `i ∈ qualSet`. -/
theorem qualHole_exit_spec {d l N b r : ℕ} [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hb : 1 ≤ b) (hN : 1 ≤ N) (hL : 200 * b ≤ l + 3)
    {β : ℝ} (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) {i : X d l}
    (hq : isQualHole b r hN β u cfg i) :
    let m := (l + 3) / b
    let D_u := dirtySet d l N b cfg.1 (uDirty hN u) (B_empty u cfg)
    let k := exitPeriod b r hN β u cfg i
    let y_end := exitHole b r hN β u cfg i
    let z_end := exitBlock b r hN β u cfg i
    k < n₀_src r ∧
    z_end ∉ D_u ∧
    ¬ isDirtyType1 d l b (B_empty u cfg) z_end ∧
    coarseReroute d m (by omega) D_u z_end = z_end ∧
    y_end ∈ fineBlock d l b z_end ∧
    y_end ∉ B_empty u cfg ∧
    (∀ r' < k, ∀ step ≤ M_steps d l N,
      realWalkPos d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[r'] i) step ∈ ballX d l i (D₀_src d b r)) ∧
    (∀ step ≤ u.val * K_edge d l,
      realWalkPos d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[k] i) step ∈ ballX d l i (D₀_src d b r)) ∧
    (∀ r' ≤ k, realWalkJumps d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[r'] i) ≤ D₀_src d b r) ∧
    torusDist d m z_end (blockOf d l b i) ≤ coarseRadius d m D_u z_end := by
  dsimp only
  rcases hq with ⟨hiH, hgood, hRle, ⟨k0, hk0_lt, hk0_not⟩, hjumps, _⟩
  let m := (l + 3) / b
  let D_u := dirtySet d l N b cfg.1 (uDirty hN u) (B_empty u cfg)
  have hex : ∃ k : ℕ, ¬ inFilled D_u (blockOf d l b
      (realWalkPos d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[k] i) (u.val * K_edge d l))) :=
    ⟨k0, hk0_not⟩
  have hk_eq : exitPeriod b r hN β u cfg i = Nat.find hex := by
    unfold exitPeriod; rw [dif_pos hex]
  have hk_lt : exitPeriod b r hN β u cfg i < n₀_src r := by
    rw [hk_eq]; exact lt_of_le_of_lt (Nat.find_min' hex hk0_not) hk0_lt
  have hnot_k : ¬ inFilled D_u (blockOf d l b
      (realWalkPos d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[exitPeriod b r hN β u cfg i] i)
        (u.val * K_edge d l))) := by
    rw [hk_eq]; exact Nat.find_spec hex
  have hfill_lt : ∀ j < exitPeriod b r hN β u cfg i,
      inFilled D_u (blockOf d l b
        (realWalkPos d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[j] i) (u.val * K_edge d l))) := by
    intro j hj
    rw [hk_eq] at hj
    by_contra hnot
    exact Nat.find_min hex hj hnot
  have hgeom := (realWalk_exit_geometry (by omega) hb hN hL cfg.1 u (B_empty u cfg) hgood.2 i).2
    (exitPeriod b r hN β u cfg i) hfill_lt hnot_k
  have hball_mono : 2 * b * (coarseRadius d m D_u (blockOf d l b i) + 4) ≤ D₀_src d b r := by
    change coarseRadius d m D_u (blockOf d l b i) ≤ R_cap d b r at hRle
    unfold D₀_src; exact Nat.mul_le_mul_left (2 * b) (by omega)
  have hball_full : ∀ r' < exitPeriod b r hN β u cfg i, ∀ step ≤ M_steps d l N,
      realWalkPos d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[r'] i) step ∈ ballX d l i (D₀_src d b r) :=
    fun r' hr' step hstep => ballX_mono d l i hball_mono (hgeom.2.2.1 r' hr' step hstep)
  have hball_last : ∀ step ≤ u.val * K_edge d l,
      realWalkPos d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[exitPeriod b r hN β u cfg i] i) step ∈
        ballX d l i (D₀_src d b r) :=
    fun step hstep => ballX_mono d l i hball_mono (hgeom.2.2.2.1 step hstep)
  have hiter_mem_H0 : ∀ r' : ℕ,
      (permOf d l N cfg.1 : X d l → X d l)^[r'] i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 := by
    intro r'
    rw [mem_H0_extractExposure_empty_iff] at hiH ⊢
    rcases hiH with ⟨w, hwC, hwt⟩
    have hmem : (permOf d l N cfg.1 : X d l → X d l)^[r'] i ∈ cycleFinset (permOf d l N cfg.1) i :=
      (mem_cycleFinset_iff_exists_iterate _ _ _).mpr ⟨r', rfl⟩
    rw [cycleFinset_eq_of_mem _ hmem]
    exact ⟨w, hwC, hwt⟩
  have hy_notB : exitHole b r hN β u cfg i ∉ B_empty u cfg := by
    have hmemH := realWalkPos_mem_expHoles cfg.1 cfg.2 (hiter_mem_H0 (exitPeriod b r hN β u cfg i))
      (u.val * K_edge d l) (Nat.mul_le_mul_right (K_edge d l) u.isLt.le)
    intro hmemB
    exact (mem_sdiff.mp hmemH).2 hmemB
  refine ⟨hk_lt, hgeom.1, fun h1 => hgeom.1 (mem_dirtySet_iff.mpr (Or.inl h1)), hgeom.2.1,
    mem_filter.mpr ⟨mem_univ _, rfl⟩, hy_notB, hball_full, hball_last, ?_, hgeom.2.2.2.2⟩
  intro r' hr'
  have hy_in_ball : (permOf d l N cfg.1 : X d l → X d l)^[r'] i ∈ ballX d l i (D₀_src d b r) := by
    rcases lt_or_eq_of_le hr' with hlt | rfl
    · simpa [realWalkPos_zero] using hball_full r' hlt 0 (Nat.zero_le _)
    · simpa [realWalkPos_zero] using hball_last 0 (Nat.zero_le _)
  exact (hjumps _ hy_in_ball).le

open Classical in
/-- Normalization-valid event `normOk`: slice `u` is quiet (`u ∈ quietSlices ex`) and both
`B` and `univ` retain at least `θ/2` qualified density. -/
def normOk {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N) (β θ : ℝ)
    (z : X d l) (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : Prop :=
  let J := qualSet b r hN β u cfg
  u ∈ quietSlices (extractExposure d l N ∅ cfg.1 cfg.2) ∧
  θ / 2 ≤ ((J ∩ box d l z r).card : ℝ) / ((box d l z r).card : ℝ) ∧
  θ / 2 ≤ (J.card : ℝ) / (V d l : ℝ)

open Classical in
/-- Slice-`u` qualified-hole source `F_u` on `X d l`. -/
noncomputable def F_src {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N) (β θ : ℝ)
    (z : X d l) (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (i : X d l) : ℝ :=
  let J := qualSet b r hN β u cfg
  if normOk b r hN β θ z u cfg then
    (if i ∈ J ∩ box d l z r then 1 / ((J ∩ box d l z r).card : ℝ) else 0) -
    (if i ∈ J then 1 / (J.card : ℝ) else 0)
  else 0

open Classical in
lemma F_src_eq_zero_of_not_mem_H0 {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N)
    (β θ : ℝ) (z : X d l) (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) {i : X d l}
    (hi : i ∉ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0) :
    F_src b r hN β θ z u cfg i = 0 := by
  have hiJ : i ∉ qualSet b r hN β u cfg := fun h => hi (qualSet_subset_H0 b r hN β u cfg h)
  have hiJB : i ∉ qualSet b r hN β u cfg ∩ box d l z r := fun h => hiJ (mem_inter.mp h).1
  unfold F_src; dsimp only; split_ifs <;> simp [hiJ, hiJB]

open Classical in
/-- Exposure-measurable source `f = E[F_u | ex]` obtained by averaging `F_src` over all `(u, cfg)`
in the fiber of `extractExposure d l N ∅`. -/
noncomputable def f_src {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N)
    (β p q θ : ℝ) (z : X d l) (ex : Exposure d l N) (i : X d l) : ℝ :=
  if expProb d l N p q ∅ ex = 0 then 0
  else (1 / expProb d l N p q ∅ ex) *
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
        jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, F_src b r hN β θ z u cfg i)
      else 0

open Classical in
/-- Tower property of conditional expectation for `f_src`: for ANY exposure-measurable `g`,
`E[∑_i f_src(ex, i) * g(ex, i)] = (1/N) ∑_u E[∑_i F_src(u, cfg, i) * g(ex(cfg), i)]`! -/
theorem sum_f_src_mul_eq {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N)
    {β p q θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (z : X d l) (g : Exposure d l N → X d l → ℝ) :
    ∑ ex : Exposure d l N, expProb d l N p q ∅ ex * ∑ i : X d l, f_src b r hN β p q θ z ex i * g ex i =
      (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ∑ i : X d l, F_src b r hN β θ z u cfg i * g (extractExposure d l N ∅ cfg.1 cfg.2) i := by
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp0 hp1 hq0 hq1
  have hper_ex : ∀ ex : Exposure d l N,
      expProb d l N p q ∅ ex * ∑ i : X d l, f_src b r hN β p q θ z ex i * g ex i =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
          jointWeight d l N p q cfg *
            ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ i : X d l, F_src b r hN β θ z u cfg i * g ex i)
        else 0 := by
    intro ex
    by_cases h0 : expProb d l N p q ∅ ex = 0
    · rw [h0, zero_mul]
      symm
      apply Finset.sum_eq_zero; intro cfg _
      by_cases hcfg : extractExposure d l N ∅ cfg.1 cfg.2 = ex
      · rw [if_pos hcfg]
        have hterm0 : (if extractExposure d l N ∅ cfg.1 cfg.2 = ex then jointWeight d l N p q cfg else 0) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by
            by_cases hc : extractExposure d l N ∅ c.1 c.2 = ex
            · rw [if_pos hc]; exact hw_nn c
            · rw [if_neg hc])).mp h0 cfg (mem_univ cfg)
        rw [if_pos hcfg] at hterm0
        rw [hterm0, zero_mul]
      · rw [if_neg hcfg]
    · have hrew_i : ∀ i : X d l,
          expProb d l N p q ∅ ex * (f_src b r hN β p q θ z ex i * g ex i) =
          ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
              jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, F_src b r hN β θ z u cfg i * g ex i)
            else 0 := by
        intro i
        have hf_eq : expProb d l N p q ∅ ex * f_src b r hN β p q θ z ex i =
            ∑ cfg : SwitchCfg d l N × SoftCfg d l,
              if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
                jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, F_src b r hN β θ z u cfg i)
              else 0 := by
          unfold f_src; rw [if_neg h0, ← mul_assoc, mul_one_div_cancel h0, one_mul]
        rw [← mul_assoc, hf_eq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro cfg _
        by_cases hcfg : extractExposure d l N ∅ cfg.1 cfg.2 = ex
        · rw [if_pos hcfg, if_pos hcfg, mul_assoc, mul_assoc, Finset.sum_mul]
        · rw [if_neg hcfg, if_neg hcfg, zero_mul]
      rw [Finset.mul_sum]
      simp_rw [hrew_i]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro cfg _
      by_cases hcfg : extractExposure d l N ∅ cfg.1 cfg.2 = ex
      · rw [if_pos hcfg]
        have hc : (∑ i : X d l,
            if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
              jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, F_src b r hN β θ z u cfg i * g ex i)
            else 0) =
            ∑ i : X d l, jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, F_src b r hN β θ z u cfg i * g ex i) :=
          Finset.sum_congr rfl fun _ _ => if_pos hcfg
        rw [hc, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      · rw [if_neg hcfg]
        exact Finset.sum_eq_zero fun _ _ => if_neg hcfg
  simp_rw [hper_ex]
  rw [Finset.sum_comm]
  have hcollapse : (∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ ex : Exposure d l N,
        if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
          jointWeight d l N p q cfg *
            ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ i : X d l, F_src b r hN β θ z u cfg i * g ex i)
        else 0) =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ((1 / (N : ℝ)) * ∑ u : Fin N,
            ∑ i : X d l, F_src b r hN β θ z u cfg i * g (extractExposure d l N ∅ cfg.1 cfg.2) i) := by
    apply Finset.sum_congr rfl; intro cfg _
    rw [Finset.sum_ite_eq univ (extractExposure d l N ∅ cfg.1 cfg.2), if_pos (mem_univ _)]
  rw [hcollapse]
  calc ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            ((1 / (N : ℝ)) * ∑ u : Fin N,
              ∑ i : X d l, F_src b r hN β θ z u cfg i * g (extractExposure d l N ∅ cfg.1 cfg.2) i)
      = ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ u : Fin N,
          (1 / (N : ℝ)) * (jointWeight d l N p q cfg *
            ∑ i : X d l, F_src b r hN β θ z u cfg i * g (extractExposure d l N ∅ cfg.1 cfg.2) i) := by
        apply Finset.sum_congr rfl; intro cfg _; rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; ring
    _ = ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          (1 / (N : ℝ)) * (jointWeight d l N p q cfg *
            ∑ i : X d l, F_src b r hN β θ z u cfg i * g (extractExposure d l N ∅ cfg.1 cfg.2) i) :=
        Finset.sum_comm
    _ = (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            ∑ i : X d l, F_src b r hN β θ z u cfg i * g (extractExposure d l N ∅ cfg.1 cfg.2) i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]

open Classical in
/-- Jensen's L1 contraction for conditional expectation `f_src = E[F_u | ex]`:
`E[∑_{x ∈ H0} |f_src ex x - h ex x|] ≤ (1/N) ∑_u E[∑_{x ∈ H0} |F_src u cfg x - h ex x|]`! -/
theorem L1_f_src_le_F_src {d l N : ℕ} (b r : ℕ) [NeZero ((l + 3) / b)] (hN : 1 ≤ N)
    {β p q θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (z : X d l) (h : Exposure d l N → X d l → ℝ) :
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
          |f_src b r hN β p q θ z (extractExposure d l N ∅ cfg.1 cfg.2) x -
            h (extractExposure d l N ∅ cfg.1 cfg.2) x| ≤
    (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
          |F_src b r hN β θ z u cfg x - h (extractExposure d l N ∅ cfg.1 cfg.2) x| := by
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp0 hp1 hq0 hq1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Group LHS by `ex : Exposure d l N`!
  have hgroup : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
            |f_src b r hN β p q θ z (extractExposure d l N ∅ cfg.1 cfg.2) x -
              h (extractExposure d l N ∅ cfg.1 cfg.2) x|) =
      ∑ ex : Exposure d l N, expProb d l N p q ∅ ex *
        ∑ x ∈ expHoles ex 0, |f_src b r hN β p q θ z ex x - h ex x| := by
    unfold expProb
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro cfg _
    rw [Finset.sum_ite_eq univ (extractExposure d l N ∅ cfg.1 cfg.2), if_pos (mem_univ _)]
  rw [hgroup]
  -- Bound each fiber `ex` by triangle inequality!
  have hfiber : ∀ ex : Exposure d l N,
      expProb d l N p q ∅ ex * ∑ x ∈ expHoles ex 0, |f_src b r hN β p q θ z ex x - h ex x| ≤
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
          jointWeight d l N p q cfg *
            ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ x ∈ expHoles ex 0, |F_src b r hN β θ z u cfg x - h ex x|)
        else 0 := by
    intro ex
    by_cases h0 : expProb d l N p q ∅ ex = 0
    · rw [h0, zero_mul]
      exact Finset.sum_nonneg fun cfg _ => by
        split_ifs
        · exact mul_nonneg (hw_nn cfg) (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
        · exact le_rfl
    · have hep_pos : 0 < expProb d l N p q ∅ ex :=
        lt_of_le_of_ne (Finset.sum_nonneg fun cfg _ => by split_ifs; exact hw_nn cfg; exact le_rfl) (Ne.symm h0)
      have hper_x : ∀ x ∈ expHoles ex 0,
          expProb d l N p q ∅ ex * |f_src b r hN β p q θ z ex x - h ex x| ≤
          ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
              jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, |F_src b r hN β θ z u cfg x - h ex x|)
            else 0 := by
        intro x _
        have hdiff_eq : expProb d l N p q ∅ ex * (f_src b r hN β p q θ z ex x - h ex x) =
            ∑ cfg : SwitchCfg d l N × SoftCfg d l,
              if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
                jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, (F_src b r hN β θ z u cfg x - h ex x))
              else 0 := by
          rw [mul_sub]
          have h1 : expProb d l N p q ∅ ex * f_src b r hN β p q θ z ex x =
              ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
                  jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, F_src b r hN β θ z u cfg x)
                else 0 := by
            unfold f_src; rw [if_neg h0, ← mul_assoc, mul_one_div_cancel h0, one_mul]
          have h2 : expProb d l N p q ∅ ex * h ex x =
              ∑ cfg : SwitchCfg d l N × SoftCfg d l,
                if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
                  jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ _u : Fin N, h ex x)
                else 0 := by
            unfold expProb; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro cfg _
            split_ifs
            · rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hNpos.ne']
            · ring
          rw [h1, h2, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro cfg _
          split_ifs
          · rw [Finset.sum_sub_distrib]; ring
          · ring
        rw [← abs_of_pos hep_pos, ← abs_mul, hdiff_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun cfg _ => ?_)
        split_ifs
        · rw [abs_mul, abs_of_nonneg (hw_nn cfg), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)) (hw_nn cfg)
        · simp
      rw [Finset.mul_sum]
      calc ∑ x ∈ expHoles ex 0, expProb d l N p q ∅ ex * |f_src b r hN β p q θ z ex x - h ex x|
          ≤ ∑ x ∈ expHoles ex 0, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
              if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
                jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, |F_src b r hN β θ z u cfg x - h ex x|)
              else 0 := Finset.sum_le_sum hper_x
        _ = ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ x ∈ expHoles ex 0,
              if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
                jointWeight d l N p q cfg * ((1 / (N : ℝ)) * ∑ u : Fin N, |F_src b r hN β θ z u cfg x - h ex x|)
              else 0 := Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro cfg _
            split_ifs
            · rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
            · simp
  refine (Finset.sum_le_sum fun ex _ => hfiber ex).trans ?_
  rw [Finset.sum_comm]
  have hcoll : (∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ ex : Exposure d l N,
        if extractExposure d l N ∅ cfg.1 cfg.2 = ex then
          jointWeight d l N p q cfg *
            ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ x ∈ expHoles ex 0, |F_src b r hN β θ z u cfg x - h ex x|)
        else 0) =
      ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          ((1 / (N : ℝ)) * ∑ u : Fin N,
            ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
              |F_src b r hN β θ z u cfg x - h (extractExposure d l N ∅ cfg.1 cfg.2) x|) := by
    apply Finset.sum_congr rfl; intro cfg _
    rw [Finset.sum_ite_eq univ (extractExposure d l N ∅ cfg.1 cfg.2), if_pos (mem_univ _)]
  rw [hcoll]
  refine le_of_eq ?_
  calc ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            ((1 / (N : ℝ)) * ∑ u : Fin N,
              ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
                |F_src b r hN β θ z u cfg x - h (extractExposure d l N ∅ cfg.1 cfg.2) x|)
      = ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ u : Fin N,
          (1 / (N : ℝ)) * (jointWeight d l N p q cfg *
            ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
              |F_src b r hN β θ z u cfg x - h (extractExposure d l N ∅ cfg.1 cfg.2) x|) := by
        apply Finset.sum_congr rfl; intro cfg _; rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; ring
    _ = ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          (1 / (N : ℝ)) * (jointWeight d l N p q cfg *
            ∑ x ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0,
              |F_src b r hN β θ z u cfg x - h (extractExposure d l N ∅ cfg.1 cfg.2) x|) := Finset.sum_comm
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]

end QualifiedHolesAndSource

section BoundsQ17

/-- Marginal probability that a single soft pin `ξ y` is `true` equals `q`. -/
lemma sum_softWeight_true (d l : ℕ) (q : ℝ) (y : X d l) :
    ∑ ξ : SoftCfg d l, (if ξ y = true then softWeight d l q ξ else 0) = q := by
  have hrew : (∑ ξ : SoftCfg d l, if ξ y = true then softWeight d l q ξ else 0) =
      ∑ ξ : SoftCfg d l, ∏ x : X d l,
        if x = y then (if ξ x = true then q else 0) else (if ξ x = true then q else 1 - q) := by
    apply Finset.sum_congr rfl; intro ξ _
    by_cases hy : ξ y = true
    · rw [if_pos hy]; unfold softWeight
      apply Finset.prod_congr rfl; intro x _
      by_cases hxy : x = y
      · subst hxy; simp [hy]
      · simp [hxy]
    · rw [if_neg hy]; symm
      exact Finset.prod_eq_zero (mem_univ y) (by simp [hy])
  rw [hrew]
  let F : X d l → Bool → ℝ := fun x b =>
    if x = y then (if b = true then q else 0) else (if b = true then q else 1 - q)
  change (∑ ξ : X d l → Bool, ∏ x : X d l, F x (ξ x)) = q
  rw [← Fintype.prod_sum F]
  have hterm : ∀ x : X d l, (∑ b : Bool, F x b) = if x = y then q else 1 := by
    intro x; dsimp only [F]; by_cases hxy : x = y <;> simp [hxy, Fintype.sum_bool]
  simp_rw [hterm]
  rw [Finset.prod_ite_eq' univ y (fun _ => q), if_pos (mem_univ y)]

/-- Constant `C_Q17_fail d β` for `sup_i P(i ∈ H \ J_u) ≤ C_Q17_fail d β * t⁻¹`. -/
noncomputable def C_Q17_fail (d : ℕ) (β : ℝ) : ℝ :=
  let b := b0_coarse d β
  let C_geom : ℝ := (200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)
  4 / (9 * (p_boot β) ^ 2) + 1 + C_b d * C_geom +
    C_7 d * polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) * (24 * (b : ℝ)) ^ (4 * d ^ 2) +
    2 +
    (3 : ℝ) ^ d * polyExpConst (Real.log 2) 1 (d + 4 * d ^ 2) * (12 : ℝ) ^ (4 * d ^ 2) +
    2 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 + 1

lemma C_Q17_fail_pos {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < C_Q17_fail d β := by
  unfold C_Q17_fail; dsimp only
  have h1 : 0 < C_b d := C_b_pos d
  have h2 : 0 < polyExpConst (c_b d) (γ_b d) (2 * d - 2) := polyExpConst_pos _ _ _
  have h3 : 0 < C_7 d := C_7_pos d
  have h4 : 0 < polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) := polyExpConst_pos _ _ _
  have h5 : 0 < polyExpConst (Real.log 2) 1 (d + 4 * d ^ 2) := polyExpConst_pos _ _ _
  have h6 : 0 < p_boot β := by unfold p_boot; exact Real.rpow_pos_of_pos (by linarith) _
  positivity

/-- Constant `C_Q17_rho d β` for `sup_i E[1_{i ∈ J_u} / rhoGap_i] ≤ C_Q17_rho d β * r^(3/8)`. -/
noncomputable def C_Q17_rho (d : ℕ) (β : ℝ) : ℝ :=
  2 + 16 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (3 + 8 * (d : ℝ) / Real.log 2)

lemma C_Q17_rho_pos {d : ℕ} {β : ℝ} : 0 < C_Q17_rho d β := by
  unfold C_Q17_rho
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private lemma localEdges_card_Q17_le {d l b r : ℕ} (hd : 3 ≤ d) (hb : 4 ≤ b)
    (hr120 : (120 * b) ^ (8 * d) ≤ r) (i : X d l) :
    ((localEdges d l i (D₀_src d b r + 1)).card : ℝ) ≤
      2 * (d : ℝ) * (4 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) := by
  have hb1 : 1 ≤ b := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : 1 ≤ r := by
    have : 1 ≤ (120 * b) ^ (8 * d) := Nat.one_le_pow _ _ (by omega)
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  obtain ⟨_, _, hDhi⟩ := D₀_src_bounds hd hb1 hr120
  have h1 : ((localEdges d l i (D₀_src d b r + 1)).card : ℝ) ≤
      2 * (d : ℝ) * (2 * ((D₀_src d b r : ℝ) + 1) + 1) ^ d := by
    have hnat : ((localEdges d l i (D₀_src d b r + 1)).card : ℝ) ≤
        ((2 * d * (2 * (D₀_src d b r + 1) + 1) ^ d : ℕ) : ℝ) := by
      exact_mod_cast card_localEdges_le d l i (D₀_src d b r + 1)
    push_cast at hnat; exact hnat
  have h2 : 2 * ((D₀_src d b r : ℝ) + 1) + 1 ≤ 4 * (D₀_src d b r : ℝ) := by
    have hD_ge3 : (3 : ℝ) ≤ (D₀_src d b r : ℝ) := by
      unfold D₀_src; exact_mod_cast (show 3 ≤ 2 * b * (R_cap d b r + 4) by nlinarith)
    linarith
  have h3 : (4 * (D₀_src d b r : ℝ)) ^ d ≤ (4 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [mul_pow]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc (D₀_src d b r : ℝ) ^ d
        ≤ ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ)))) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hDhi d
      _ = (r : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ)))) d, ← Real.rpow_mul hr_pos.le]
          congr 1; field_simp [hd_pos.ne']
  calc ((localEdges d l i (D₀_src d b r + 1)).card : ℝ)
      ≤ 2 * (d : ℝ) * (4 * (D₀_src d b r : ℝ)) ^ d :=
        h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 d) (by positivity))
    _ ≤ 2 * (d : ℝ) * ((4 : ℝ) ^ d * (r : ℝ) ^ ((1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

private lemma one_add_localEdges_sq_le {d l b r : ℕ} (hd : 3 ≤ d) (hb : 4 ≤ b)
    (hr120 : (120 * b) ^ (8 * d) ≤ r) {β : ℝ} (hβ : 0 ≤ β) (i : X d l) :
    (1 + ((localEdges d l i (D₀_src d b r + 1)).card : ℝ) * β) ^ 2 ≤
      (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ ((1 : ℝ) / 4) := by
  have hr_ge1 : 1 ≤ r := by
    have : 1 ≤ (120 * b) ^ (8 * d) := Nat.one_le_pow _ _ (by omega)
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_ge1
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
  have hr18 : (1 : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hr1 (by norm_num)
  have hL := localEdges_card_Q17_le hd hb hr120 i
  have hbase : 1 + ((localEdges d l i (D₀_src d b r + 1)).card : ℝ) * β ≤
      (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) * (r : ℝ) ^ ((1 : ℝ) / 8) := by
    have hm := mul_le_mul_of_nonneg_right hL hβ
    nlinarith
  calc (1 + ((localEdges d l i (D₀_src d b r + 1)).card : ℝ) * β) ^ 2
      ≤ ((1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) * (r : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbase 2
    _ = (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * ((r : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := mul_pow _ _ _
    _ = (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast ((r : ℝ) ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hr_pos.le]
        congr 2; norm_num

private lemma p_eff_pos_of_ge {d : ℕ} {β : ℝ} (hβ : 1 ≤ β) : 0 < p_eff d β := by
  unfold p_eff p_boot
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)

open Classical in
/-- Event 4 helper for `prob_qualFail_Q17`: short-cycle probability bound. -/
private lemma prob_qual_E4_le {d l N r : ℕ} (hd : 3 ≤ d) (hr1 : 1 ≤ r) (hr_hi : r ≤ l + 3)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hq_eq : q = (r : ℝ) ^ (((d : ℝ) - 2) / 2) / (V d l : ℝ)) (i : X d l) :
    ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧
        (cycleFinset (permOf d l N cfg.1) i).card ≤ n₀_src r),
      jointWeight d l N p q cfg ≤
    2 * ((r : ℝ) ^ (((d : ℝ) - 2) / 2))⁻¹ := by
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hr_pos _
  have hper_ω : ∀ ω : SwitchCfg d l N, (cycleFinset (permOf d l N ω) i).card ≤ n₀_src r →
      ∑ ξ : SoftCfg d l,
        (if i ∈ expHoles (extractExposure d l N ∅ ω ξ) 0 then softWeight d l q ξ else 0) ≤
      (n₀_src r : ℝ) * q := by
    intro ω hcard
    have hpt : ∀ ξ : SoftCfg d l,
        (if i ∈ expHoles (extractExposure d l N ∅ ω ξ) 0 then softWeight d l q ξ else 0) ≤
        ∑ y ∈ cycleFinset (permOf d l N ω) i, if ξ y = true then softWeight d l q ξ else 0 := by
      intro ξ
      have hs_nn := softWeight_nonneg d l hq0.le hq1 ξ
      by_cases hH : i ∈ expHoles (extractExposure d l N ∅ ω ξ) 0
      · rw [if_pos hH]
        obtain ⟨y, hyC, hyt⟩ := (mem_H0_extractExposure_empty_iff d l N ω ξ i).mp hH
        calc softWeight d l q ξ
            = if ξ y = true then softWeight d l q ξ else 0 := by rw [if_pos hyt]
          _ ≤ _ := Finset.single_le_sum (f := fun y => if ξ y = true then softWeight d l q ξ else 0)
              (fun _ _ => by split_ifs; exact hs_nn; exact le_rfl) hyC
      · rw [if_neg hH]
        exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hs_nn; exact le_rfl
    calc ∑ ξ : SoftCfg d l, (if i ∈ expHoles (extractExposure d l N ∅ ω ξ) 0 then softWeight d l q ξ else 0)
        ≤ ∑ ξ : SoftCfg d l, ∑ y ∈ cycleFinset (permOf d l N ω) i,
            if ξ y = true then softWeight d l q ξ else 0 := Finset.sum_le_sum fun ξ _ => hpt ξ
      _ = ∑ y ∈ cycleFinset (permOf d l N ω) i, ∑ ξ : SoftCfg d l,
            if ξ y = true then softWeight d l q ξ else 0 := Finset.sum_comm
      _ = ∑ _y ∈ cycleFinset (permOf d l N ω) i, q := by
          apply Finset.sum_congr rfl; intro y _; exact sum_softWeight_true d l q y
      _ = ((cycleFinset (permOf d l N ω) i).card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n₀_src r : ℝ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hq0.le
  have hsum_eq : (∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧
        (cycleFinset (permOf d l N cfg.1) i).card ≤ n₀_src r), jointWeight d l N p q cfg) ≤
      (n₀_src r : ℝ) * q := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    calc ∑ ω : SwitchCfg d l N, ∑ ξ : SoftCfg d l,
          (if i ∈ expHoles (extractExposure d l N ∅ ω ξ) 0 ∧ (cycleFinset (permOf d l N ω) i).card ≤ n₀_src r
           then jointWeight d l N p q (ω, ξ) else 0)
        ≤ ∑ ω : SwitchCfg d l N, bernWeight d l N p ω * ((n₀_src r : ℝ) * q) := by
          apply Finset.sum_le_sum; intro ω _
          have hbw := bernWeight_nonneg d l N p hp0 hp1 ω
          by_cases hc : (cycleFinset (permOf d l N ω) i).card ≤ n₀_src r
          · have hrew : (∑ ξ : SoftCfg d l,
                if i ∈ expHoles (extractExposure d l N ∅ ω ξ) 0 ∧ (cycleFinset (permOf d l N ω) i).card ≤ n₀_src r
                then jointWeight d l N p q (ω, ξ) else 0) =
                bernWeight d l N p ω * ∑ ξ : SoftCfg d l,
                  if i ∈ expHoles (extractExposure d l N ∅ ω ξ) 0 then softWeight d l q ξ else 0 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ξ _
              unfold jointWeight
              by_cases hH : i ∈ expHoles (extractExposure d l N ∅ ω ξ) 0
              · rw [if_pos ⟨hH, hc⟩, if_pos hH]
              · rw [if_neg (fun h => hH h.1), if_neg hH, mul_zero]
            rw [hrew]; exact mul_le_mul_of_nonneg_left (hper_ω ω hc) hbw
          · have h0 : (∑ ξ : SoftCfg d l,
                if i ∈ expHoles (extractExposure d l N ∅ ω ξ) 0 ∧ (cycleFinset (permOf d l N ω) i).card ≤ n₀_src r
                then jointWeight d l N p q (ω, ξ) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro ξ _; rw [if_neg (fun h => hc h.2)]
            rw [h0]; exact mul_nonneg hbw (mul_nonneg (Nat.cast_nonneg _) hq0.le)
      _ = (n₀_src r : ℝ) * q := by rw [← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]
  have hn0_le : (n₀_src r : ℝ) ≤ 2 * (r : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hr_pos.le ((1 : ℝ) / 4))
    have h2 : (1 : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hr1R (by norm_num)
    change (n₀_src r : ℝ) < (r : ℝ) ^ ((1 : ℝ) / 4) + 1 at h1
    linarith
  have hrd_le_V : (r : ℝ) ^ d ≤ (V d l : ℝ) := by unfold V; exact_mod_cast Nat.pow_le_pow_left hr_hi d
  refine hsum_eq.trans ?_
  calc (n₀_src r : ℝ) * q
      ≤ (2 * (r : ℝ) ^ ((1 : ℝ) / 4)) * (t / (r : ℝ) ^ d) := by
        rw [hq_eq]
        exact mul_le_mul hn0_le (div_le_div_of_nonneg_left ht_pos.le (pow_pos hr_pos d) hrd_le_V)
          (div_nonneg ht_pos.le (Nat.cast_nonneg _)) (by positivity)
    _ = 2 * (r : ℝ) ^ ((1 : ℝ) / 4 + (((d : ℝ) - 2) / 2) - (d : ℝ)) := by
        dsimp only [t]; rw [← Real.rpow_natCast (r : ℝ) d, mul_assoc, ← mul_div_assoc,
          ← Real.rpow_add hr_pos, ← Real.rpow_sub hr_pos]
    _ ≤ 2 * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.rpow_le_rpow_of_exponent_le hr1R (by linarith)
    _ = 2 * t⁻¹ := by dsimp only [t]; rw [← Real.rpow_neg hr_pos.le]; congr 2; ring

open Classical in
/-- Event 5 helper for `prob_qualFail_Q17`: excess real-walk jumps probability bound. -/
private lemma prob_qual_E5_le {d l N b r : ℕ} (hd : 3 ≤ d) (hb : 4 ≤ b) (hN1 : 1 ≤ N)
    (hr120 : (120 * b) ^ (8 * d) ≤ r) (hD_le_N : D₀_src d b r ≤ N)
    {β p q : ℝ} (hβ1 : 1 ≤ β) (hβ_le_N : β ≤ (N : ℝ)) (hb_β : 24 * d * Nat.ceil β ≤ b)
    (hp_eq : p = β / (N : ℝ)) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hrd2_le : (r : ℝ) ^ (-(d : ℝ) / 2) ≤ ((r : ℝ) ^ (((d : ℝ) - 2) / 2))⁻¹) (i : X d l) :
    ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        ∃ y ∈ ballX d l i (D₀_src d b r), D₀_src d b r ≤ realWalkJumps d l N cfg.1 y),
      jointWeight d l N p q cfg ≤
    ((3 : ℝ) ^ d * polyExpConst (Real.log 2) 1 (d + 4 * d ^ 2) * (12 : ℝ) ^ (4 * d ^ 2)) *
      ((r : ℝ) ^ (((d : ℝ) - 2) / 2))⁻¹ := by
  have hb1 : 1 ≤ b := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hp0 : 0 ≤ p := by rw [hp_eq]; exact div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := by rw [hp_eq]; exact (div_le_one hNpos).mpr hβ_le_N
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp0 hp1 hq0 hq1
  have hr_ge1 : 1 ≤ r := by
    have : 1 ≤ (120 * b) ^ (8 * d) := Nat.one_le_pow _ _ (by omega)
    omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_ge1
  obtain ⟨hD1, hDlo, _⟩ := D₀_src_bounds hd hb1 hr120
  have hDpos : (0 : ℝ) < (D₀_src d b r : ℝ) := Nat.cast_pos.mpr hD1
  have hD_ge_8e : 8 * Real.exp 1 * (d : ℝ) * β ≤ (D₀_src d b r : ℝ) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (24 * (d : ℝ) * (Nat.ceil β : ℝ)) ≤ (b : ℝ) := by exact_mod_cast hb_β
    have h3 : 8 * (b : ℝ) ≤ (D₀_src d b r : ℝ) := by
      unfold D₀_src; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (R_cap d b r)]
    nlinarith [mul_nonneg hd_pos.le (by linarith : (0 : ℝ) ≤ β)]
  have hunion : (∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        ∃ y ∈ ballX d l i (D₀_src d b r), D₀_src d b r ≤ realWalkJumps d l N cfg.1 y),
      jointWeight d l N p q cfg) ≤
      ((ballX d l i (D₀_src d b r)).card : ℝ) * (1 / 2 : ℝ) ^ (D₀_src d b r) := by
    rw [Finset.sum_filter]
    calc ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          (if ∃ y ∈ ballX d l i (D₀_src d b r), D₀_src d b r ≤ realWalkJumps d l N cfg.1 y
           then jointWeight d l N p q cfg else 0)
        ≤ ∑ cfg : SwitchCfg d l N × SoftCfg d l, ∑ y ∈ ballX d l i (D₀_src d b r),
            if D₀_src d b r ≤ realWalkJumps d l N cfg.1 y then jointWeight d l N p q cfg else 0 := by
          apply Finset.sum_le_sum; intro cfg _
          by_cases hex : ∃ y ∈ ballX d l i (D₀_src d b r), D₀_src d b r ≤ realWalkJumps d l N cfg.1 y
          · rw [if_pos hex]; rcases hex with ⟨y, hyB, hyJ⟩
            calc jointWeight d l N p q cfg
                = if D₀_src d b r ≤ realWalkJumps d l N cfg.1 y then jointWeight d l N p q cfg else 0 := by rw [if_pos hyJ]
              _ ≤ _ := Finset.single_le_sum
                  (f := fun y => if D₀_src d b r ≤ realWalkJumps d l N cfg.1 y then jointWeight d l N p q cfg else 0)
                  (fun _ _ => by split_ifs; exact hw_nn cfg; exact le_rfl) hyB
          · rw [if_neg hex]
            exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn cfg; exact le_rfl
      _ = ∑ y ∈ ballX d l i (D₀_src d b r), ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            if D₀_src d b r ≤ realWalkJumps d l N cfg.1 y then jointWeight d l N p q cfg else 0 := Finset.sum_comm
      _ ≤ ∑ _y ∈ ballX d l i (D₀_src d b r), (1 / 2 : ℝ) ^ (D₀_src d b r) := by
          apply Finset.sum_le_sum; intro y _
          have hrew : (∑ cfg : SwitchCfg d l N × SoftCfg d l,
                if D₀_src d b r ≤ realWalkJumps d l N cfg.1 y then jointWeight d l N p q cfg else 0) =
              ∑ ω : SwitchCfg d l N, if D₀_src d b r ≤ realWalkJumps d l N ω y then bernWeight d l N p ω else 0 := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro ω _
            by_cases hJ : D₀_src d b r ≤ realWalkJumps d l N ω y
            · simp only [hJ, ↓reduceIte, jointWeight, ← Finset.mul_sum, sum_softWeight_eq_one, mul_one]
            · simp only [hJ, ↓reduceIte, Finset.sum_const_zero]
          rw [hrew, hp_eq]
          exact prob_realWalk_jumps_ge_le d l N (D₀_src d b r) hN1 hD_le_N (by linarith) hβ_le_N hD_ge_8e y
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((ballX d l i (D₀_src d b r)).card : ℝ) ≤ (3 : ℝ) ^ d * (D₀_src d b r : ℝ) ^ d := by
    have h1 : ((ballX d l i (D₀_src d b r)).card : ℝ) ≤ ((2 * D₀_src d b r + 1 : ℕ) : ℝ) ^ d := by
      exact_mod_cast card_ballX_le d l i (D₀_src d b r)
    have h2 : (2 * D₀_src d b r + 1 : ℕ) ≤ 3 * D₀_src d b r := by omega
    have h3 : ((2 * D₀_src d b r + 1 : ℕ) : ℝ) ^ d ≤ (3 * (D₀_src d b r : ℝ)) ^ d := by
      exact_mod_cast Nat.pow_le_pow_left h2 d
    rw [mul_pow] at h3; linarith
  have hhalf_eq : (1 / 2 : ℝ) ^ (D₀_src d b r) = Real.exp (-Real.log 2 * (D₀_src d b r : ℝ) ^ (1 : ℝ)) := by
    symm
    rw [Real.rpow_one, neg_mul, Real.exp_neg, mul_comm (Real.log 2), Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]
  have hpe := rpow_mul_exp_neg_le (Real.log_pos (by norm_num : (1 : ℝ) < 2)) zero_lt_one hDpos.le (d + 4 * d ^ 2)
  have hpow_ge : (r : ℝ) ^ ((d : ℝ) / 2) / (12 : ℝ) ^ (4 * d ^ 2) ≤ (D₀_src d b r : ℝ) ^ (4 * d ^ 2) := by
    calc (r : ℝ) ^ ((d : ℝ) / 2) / (12 : ℝ) ^ (4 * d ^ 2)
        = ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / 12) ^ (4 * d ^ 2) := by
          rw [div_pow, ← Real.rpow_natCast ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ)))) (4 * d ^ 2),
            ← Real.rpow_mul hr_pos.le]
          congr 2; push_cast; field_simp [hd_pos.ne']; ring
      _ ≤ (D₀_src d b r : ℝ) ^ (4 * d ^ 2) := pow_le_pow_left₀ (by positivity) hDlo _
  refine hunion.trans ?_
  calc ((ballX d l i (D₀_src d b r)).card : ℝ) * (1 / 2 : ℝ) ^ (D₀_src d b r)
      ≤ ((3 : ℝ) ^ d * (D₀_src d b r : ℝ) ^ d) * Real.exp (-Real.log 2 * (D₀_src d b r : ℝ) ^ (1 : ℝ)) := by
        rw [← hhalf_eq]; exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (3 : ℝ) ^ d * (((D₀_src d b r : ℝ) ^ (d + 4 * d ^ 2) *
          Real.exp (-Real.log 2 * (D₀_src d b r : ℝ) ^ (1 : ℝ))) / (D₀_src d b r : ℝ) ^ (4 * d ^ 2)) := by
        rw [pow_add]; field_simp [(pow_pos hDpos _).ne']
    _ ≤ (3 : ℝ) ^ d * (polyExpConst (Real.log 2) 1 (d + 4 * d ^ 2) / ((r : ℝ) ^ ((d : ℝ) / 2) / (12 : ℝ) ^ (4 * d ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_div_of_nonneg_right hpe (by positivity)).trans
          (div_le_div_of_nonneg_left (polyExpConst_pos _ _ _).le (by positivity) hpow_ge)
    _ = (3 : ℝ) ^ d * polyExpConst (Real.log 2) 1 (d + 4 * d ^ 2) * (12 : ℝ) ^ (4 * d ^ 2) * (r : ℝ) ^ (-(d : ℝ) / 2) := by
        rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le,
          show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrd2_le
        (mul_nonneg (mul_nonneg (by positivity) (polyExpConst_pos _ _ _).le) (by positivity))

private lemma sum_filter_le_six {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (P P1 P2 P3 P4 P5 P6 : α → Prop) [DecidablePred P]
    [DecidablePred P1] [DecidablePred P2] [DecidablePred P3]
    [DecidablePred P4] [DecidablePred P5] [DecidablePred P6]
    (hcov : ∀ x, P x → P1 x ∨ P2 x ∨ P3 x ∨ P4 x ∨ P5 x ∨ P6 x) :
    ∑ x ∈ univ.filter P, w x ≤
      (∑ x ∈ univ.filter P1, w x) + (∑ x ∈ univ.filter P2, w x) +
      (∑ x ∈ univ.filter P3, w x) + (∑ x ∈ univ.filter P4, w x) +
      (∑ x ∈ univ.filter P5, w x) + (∑ x ∈ univ.filter P6, w x) := by
  have hsub : univ.filter P ⊆
      (((((univ.filter P1 ∪ univ.filter P2) ∪ univ.filter P3) ∪ univ.filter P4) ∪ univ.filter P5) ∪ univ.filter P6) := by
    intro x hx
    rcases hcov x (mem_filter.mp hx).2 with h1 | h2 | h3 | h4 | h5 | h6
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h3⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h4⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h5⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h6⟩)
  have hu : ∀ s t : Finset α, ∑ x ∈ s ∪ t, w x ≤ (∑ x ∈ s, w x) + ∑ x ∈ t, w x := fun s t => by
    have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)
    have hnn : 0 ≤ ∑ x ∈ s ∩ t, w x := Finset.sum_nonneg fun x _ => hw x
    linarith
  calc ∑ x ∈ univ.filter P, w x
      ≤ ∑ x ∈ (((((univ.filter P1 ∪ univ.filter P2) ∪ univ.filter P3) ∪ univ.filter P4) ∪ univ.filter P5) ∪ univ.filter P6), w x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw x
    _ ≤ _ := by
        have h1 := hu (((((univ.filter P1 ∪ univ.filter P2) ∪ univ.filter P3) ∪ univ.filter P4) ∪ univ.filter P5)) (univ.filter P6)
        have h2 := hu ((((univ.filter P1 ∪ univ.filter P2) ∪ univ.filter P3) ∪ univ.filter P4)) (univ.filter P5)
        have h3 := hu (((univ.filter P1 ∪ univ.filter P2) ∪ univ.filter P3)) (univ.filter P4)
        have h4 := hu ((univ.filter P1 ∪ univ.filter P2)) (univ.filter P3)
        have h5 := hu (univ.filter P1) (univ.filter P2)
        linarith

open Classical in
/-- Section 15.8 eq (Q17) Part 1: uniform failure probability bound
`(1/N) * ∑ u, P(i ∈ H \ J_u) ≤ C_Q17_fail d β * t⁻¹`. -/
theorem prob_qualFail_Q17 {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hr_hi : r ≤ l + 3)
    (hN : N_Q16 d l β r ≤ N) (i : X d l) :
    let b := b0_coarse d β
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    have hN1 : 1 ≤ N := by
      have : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN
      have : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) this
      have := b0_coarse_ge_4 d β; omega
    haveI : NeZero ((l + 3) / b) := ⟨by
      have h1 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
      have := b0_coarse_ge_4 d β
      have := (Nat.le_div_iff_mul_le (by omega : 1 ≤ b)).mpr h1; omega⟩
    (1 / (N : ℝ)) * ∑ u : Fin N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg i),
        jointWeight d l N p q cfg ≤
      C_Q17_fail d β * t⁻¹ := by
  dsimp only
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hβ_boot : β₀_boot d ≤ β := le_trans (β₀_boot_le_β₀_Q5 d) hβ
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hL_boot : L₀_boot d β ≤ l + 3 := le_trans (le_max_left _ _) hL
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have hN_Q5 : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN
  have hN_boot : N₀_boot d l β ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_Q5
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_Q5
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  haveI : NeZero ((l + 3) / b) := ⟨by
    have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  obtain ⟨hr2b, hr120, hr16, ht1, hq0, hq14, hq_lo, hr2d_le, hrd2_le⟩ :=
    r_Q16_basic_bounds hd hβ hr_lo hr_hi
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have ht_pos : 0 < t := by linarith
  have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hβ_le_N : β ≤ (N : ℝ) := by
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil β ≤ N by nlinarith)
    linarith
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβ_le_N
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp0 hp1 hq0.le (by linarith)
  have hw_sum : ∑ cfg : SwitchCfg d l N × SoftCfg d l, jointWeight d l N p q cfg = 1 :=
    sum_jointWeight_eq_one d l N p q
  have hmarg : ∀ τ : SwitchCfg d l N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => cfg.1 = τ),
        jointWeight d l N p q cfg = bernWeight d l N p τ :=
    BoxVarianceAvg.sum_jointWeight_filter_fst p q
  have hpeff_pos : 0 < p_eff d β := p_eff_pos_of_ge hβ1
  -- Event 1: `¬ G_seam`
  have hE1 : ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => ¬ G_seam d l N β cfg),
      jointWeight d l N p q cfg ≤ (4 / (9 * (p_boot β) ^ 2) + 1) * t⁻¹ := by
    have h1 := prob_not_Gseam_le_inv_t hd hβ_boot hL_boot hN_boot hq_lo (by linarith)
    have hqV : q * (V d l : ℝ) = t := div_mul_cancel₀ t hV_pos.ne'
    rw [hqV] at h1
    have hN_err : (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 / (N : ℝ) ≤ t⁻¹ := by
      set E_big : ℝ := 3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ d +
        (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t +
        8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t
      have hEN : Nat.ceil E_big + 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
      have hE_le_N : E_big ≤ (N : ℝ) :=
        (Nat.le_ceil E_big).trans (by exact_mod_cast (le_trans (Nat.le_succ _) hEN))
      have hpart : (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t ≤ (N : ℝ) := by
        have hnn1 : 0 ≤ 3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ d := by positivity
        have hnn2 : 0 ≤ 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t := by positivity
        dsimp only [E_big] at hE_le_N; linarith
      rw [div_le_iff₀ hNpos, inv_mul_eq_div, le_div_iff₀ ht_pos]; exact hpart
    linarith
  -- Event 2 (per slice `u`): `G_seam ∧ ¬ goodGeom`
  have hE2 : ∀ u : Fin N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        G_seam d l N β cfg ∧ ¬ goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg),
        jointWeight d l N p q cfg ≤
      (C_b d * ((200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2))) * t⁻¹ := by
    intro u
    have hsp : ∀ S : Finset (X d l),
        (∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
          M0_sp d * (1 + (rad : ℝ)) ^ alpha_coarse) →
        ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          G_seam d l N β cfg ∧ S ⊆ B_empty u cfg), jointWeight d l N p q cfg ≤ (p_eff d β) ^ S.card :=
      fun S hS => sparsity_Gseam_expBlocked hd hβ_boot hL_boot hN_boot hq_lo (by linarith) ∅ u S hS
    have hpg := prob_not_goodGeom_le (d := d) (l := l) (N := N) (b := b)
      hd hβ1 le_rfl hN_b hL_200 (le_max_left _ _) hpeff_pos.le
      (p_eff_le_p0_coarse_of_ge hd hβ) (jointWeight d l N p q) hw_nn hw_sum
      Prod.fst hmarg (G_seam d l N β) (uDirty hN1 u) (B_empty u) hsp
    have hbad := coarse_badGeom_term_le hd hb1 hL_200 (by omega : 1 ≤ r) hr_hi
    calc _ ≤ C_b d * (((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d)) := hpg
      _ = C_b d * ((((l + 3) / b : ℕ) : ℝ) ^ d * Real.exp (-c_b d * ((((l + 3) / b) / 100 : ℕ) : ℝ) ^ (γ_b d))) := by ring
      _ ≤ C_b d * (((200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2)) *
            (r : ℝ) ^ (2 - (d : ℝ))) := mul_le_mul_of_nonneg_left hbad (C_b_pos d).le
      _ ≤ (C_b d * ((200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2))) * t⁻¹ := by
          rw [← mul_assoc]; apply mul_le_mul_of_nonneg_left hr2d_le
          have := (C_b_pos d).le; have := (polyExpConst_pos (c_b d) (γ_b d) (2 * d - 2)).le; positivity
  -- Event 3 (per slice `u`): `goodGeom ∧ R_cap < coarseRadius`
  have hE3 : ∀ u : Fin N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg ∧
        R_cap d b r < coarseRadius d ((l + 3) / b) (dirtySet d l N b cfg.1 (uDirty hN1 u) (B_empty u cfg)) (blockOf d l b i)),
        jointWeight d l N p q cfg ≤
      (C_7 d * polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) * (24 * (b : ℝ)) ^ (4 * d ^ 2)) * t⁻¹ := by
    intro u
    have hsp : ∀ S : Finset (X d l),
        (∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
          M0_sp d * (1 + (rad : ℝ)) ^ alpha_coarse) →
        ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          G_seam d l N β cfg ∧ S ⊆ B_empty u cfg), jointWeight d l N p q cfg ≤ (p_eff d β) ^ S.card :=
      fun S hS => sparsity_Gseam_expBlocked hd hβ_boot hL_boot hN_boot hq_lo (by linarith) ∅ u S hS
    have htail := radius_tail_Q7 (d := d) (l := l) (N := N) (b := b)
      hd hβ1 le_rfl hN_b hL_200 (le_max_left _ _) hpeff_pos.le
      (p_eff_le_p0_coarse_of_ge hd hβ) (jointWeight d l N p q) hw_nn hw_sum
      Prod.fst hmarg (G_seam d l N β) (uDirty hN1 u) (B_empty u) hsp
      (blockOf d l b i) (R_cap d b r : ℝ) (Nat.cast_nonneg _)
    have hfilt_eq : univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg ∧
          R_cap d b r < coarseRadius d ((l + 3) / b) (dirtySet d l N b cfg.1 (uDirty hN1 u) (B_empty u cfg)) (blockOf d l b i)) =
        univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg ∧
          (R_cap d b r : ℝ) < (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg (blockOf d l b i) : ℝ)) := by
      ext cfg; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hg, hlt⟩; refine ⟨hg, ?_⟩; unfold radiusR; rw [if_pos hg]; exact_mod_cast hlt
      · rintro ⟨hg, hlt⟩; unfold radiusR at hlt; rw [if_pos hg] at hlt; exact ⟨hg, by exact_mod_cast hlt⟩
    rw [hfilt_eq]
    obtain ⟨hR10, hRlo, _⟩ := R_cap_bounds hd hb1 hr120
    have hRpos : (0 : ℝ) < (R_cap d b r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpe := rpow_mul_exp_neg_le (c_7_pos d) (γ_7_pos d) hRpos.le (4 * d ^ 2)
    have hpow_ge : (r : ℝ) ^ ((d : ℝ) / 2) / (24 * (b : ℝ)) ^ (4 * d ^ 2) ≤ (R_cap d b r : ℝ) ^ (4 * d ^ 2) := by
      calc (r : ℝ) ^ ((d : ℝ) / 2) / (24 * (b : ℝ)) ^ (4 * d ^ 2)
          = ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ))) / (24 * (b : ℝ))) ^ (4 * d ^ 2) := by
            rw [div_pow, ← Real.rpow_natCast ((r : ℝ) ^ ((1 : ℝ) / (8 * (d : ℝ)))) (4 * d ^ 2),
              ← Real.rpow_mul hr_pos.le]
            congr 2; push_cast; field_simp [hd_pos.ne']; ring
        _ ≤ (R_cap d b r : ℝ) ^ (4 * d ^ 2) := pow_le_pow_left₀ (by positivity) hRlo _
    have hexp_le : Real.exp (-c_7 d * (R_cap d b r : ℝ) ^ (γ_7 d)) ≤
        polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) * (24 * (b : ℝ)) ^ (4 * d ^ 2) * t⁻¹ := by
      have h1 : Real.exp (-c_7 d * (R_cap d b r : ℝ) ^ (γ_7 d)) ≤
          polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) / (R_cap d b r : ℝ) ^ (4 * d ^ 2) :=
        (le_div_iff₀' (pow_pos hRpos _)).mpr hpe
      have h2 : polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) / (R_cap d b r : ℝ) ^ (4 * d ^ 2) ≤
          polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) / ((r : ℝ) ^ ((d : ℝ) / 2) / (24 * (b : ℝ)) ^ (4 * d ^ 2)) :=
        div_le_div_of_nonneg_left (polyExpConst_pos _ _ _).le (by positivity) hpow_ge
      have h3 : polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) / ((r : ℝ) ^ ((d : ℝ) / 2) / (24 * (b : ℝ)) ^ (4 * d ^ 2)) =
          polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) * (24 * (b : ℝ)) ^ (4 * d ^ 2) * (r : ℝ) ^ (-(d : ℝ) / 2) := by
        rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hr_pos.le, show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring]
      exact (h1.trans (h2.trans (le_of_eq h3))).trans
        (mul_le_mul_of_nonneg_left hrd2_le (mul_nonneg (polyExpConst_pos _ _ _).le (by positivity)))
    exact htail.trans ((mul_le_mul_of_nonneg_left hexp_le (C_7_pos d).le).trans (le_of_eq (by ring)))
  -- Event 4: short cycle
  have hE4 : ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧
        (cycleFinset (permOf d l N cfg.1) i).card ≤ n₀_src r),
      jointWeight d l N p q cfg ≤ 2 * t⁻¹ :=
    prob_qual_E4_le hd (by omega) hr_hi hp0 hp1 hq0 (by linarith) rfl i
  -- Event 5: excess real-walk jumps
  have hE5 : ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        ∃ y ∈ ballX d l i (D₀_src d b r), D₀_src d b r ≤ realWalkJumps d l N cfg.1 y),
      jointWeight d l N p q cfg ≤
      ((3 : ℝ) ^ d * polyExpConst (Real.log 2) 1 (d + 4 * d ^ 2) * (12 : ℝ) ^ (4 * d ^ 2)) * t⁻¹ := by
    have hD_le_N : D₀_src d b r ≤ N := by
      have h1 : D₀_src d b r + 1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
      omega
    exact prob_qual_E5_le hd hb4 hN1 hr120 hD_le_N hβ1 hβ_le_N hb_β rfl hq0.le (by linarith) hrd2_le i
  -- Event 6 (averaged over `u`): `rhoGap < ((r : ℝ)^d)⁻¹`
  have hE6 : (1 / (N : ℝ)) * ∑ u : Fin N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        rhoGap d l N i (D₀_src d b r + 1) u cfg.1 < ((r : ℝ) ^ d)⁻¹),
        jointWeight d l N p q cfg ≤
      (2 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 + 1) * t⁻¹ := by
    have hs1 : ((r : ℝ) ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr1)
    have hgap := prob_rhoGap_lt_le d l N hN1 i (D₀_src d b r + 1) (by linarith) hβ_le_N (by positivity) hs1
    have hrew : (1 / (N : ℝ)) * ∑ u : Fin N,
        ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
          rhoGap d l N i (D₀_src d b r + 1) u cfg.1 < ((r : ℝ) ^ d)⁻¹), jointWeight d l N p q cfg =
        (1 / (N : ℝ)) * ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
          if rhoGap d l N i (D₀_src d b r + 1) u ω < ((r : ℝ) ^ d)⁻¹ then bernWeight d l N p ω else 0 := by
      congr 1; apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro ω _
      by_cases hlt : rhoGap d l N i (D₀_src d b r + 1) u ω < ((r : ℝ) ^ d)⁻¹
      · simp only [hlt, ↓reduceIte, jointWeight, ← Finset.mul_sum, sum_softWeight_eq_one, mul_one]
      · simp only [hlt, ↓reduceIte, Finset.sum_const_zero]
    rw [hrew]
    have h1L_le := one_add_localEdges_sq_le hd hb4 hr120 (by linarith : (0 : ℝ) ≤ β) i
    have hterm1 : 2 * ((r : ℝ) ^ d)⁻¹ * ((1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ ((1 : ℝ) / 4)) ≤
        2 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * t⁻¹ := by
      have hpow : ((r : ℝ) ^ d)⁻¹ * (r : ℝ) ^ ((1 : ℝ) / 4) ≤ t⁻¹ := by
        rw [← Real.rpow_natCast (r : ℝ) d, ← Real.rpow_neg hr_pos.le, ← Real.rpow_add hr_pos]
        dsimp only [t]; rw [← Real.rpow_neg hr_pos.le]
        apply Real.rpow_le_rpow_of_exponent_le hr1
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 by positivity)
      linarith
    have hterm2 : 3 / (N : ℝ) * ((1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ ((1 : ℝ) / 4)) ≤ t⁻¹ := by
      set E_big : ℝ := 3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ d +
        (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t +
        8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t
      have hEN : Nat.ceil E_big + 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
      have hE_le_N : E_big ≤ (N : ℝ) :=
        (Nat.le_ceil E_big).trans (by exact_mod_cast (le_trans (Nat.le_succ _) hEN))
      have hpart : 3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ d ≤ (N : ℝ) := by
        have hnn1 : 0 ≤ (8 / (9 * (p_boot β) ^ 2)) * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t := by positivity
        have hnn2 : 0 ≤ 8 * ((d : ℝ) * (V d l : ℝ) * β) ^ 2 * t := by positivity
        dsimp only [E_big] at hE_le_N; linarith
      have hr_pow : (r : ℝ) ^ ((1 : ℝ) / 4) * t ≤ (r : ℝ) ^ d := by
        dsimp only [t]; rw [← Real.rpow_add hr_pos, ← Real.rpow_natCast (r : ℝ) d]
        apply Real.rpow_le_rpow_of_exponent_le hr1
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos, inv_mul_eq_div, le_div_iff₀ ht_pos]
      calc 3 * ((1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ ((1 : ℝ) / 4)) * t
          = 3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * ((r : ℝ) ^ ((1 : ℝ) / 4) * t) := by ring
        _ ≤ 3 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left hr_pow (by positivity)
        _ ≤ (N : ℝ) := hpart
    refine hgap.trans ?_
    calc (2 * ((r : ℝ) ^ d)⁻¹ + 3 / (N : ℝ)) * (1 + ((localEdges d l i (D₀_src d b r + 1)).card : ℝ) * β) ^ 2
        ≤ (2 * ((r : ℝ) ^ d)⁻¹ + 3 / (N : ℝ)) * ((1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left h1L_le (by positivity)
      _ = 2 * ((r : ℝ) ^ d)⁻¹ * ((1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ ((1 : ℝ) / 4)) +
          3 / (N : ℝ) * ((1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ _ := by linarith
  -- Pointwise union bound: `i ∈ H0 ∧ ¬ isQualHole` implies one of Events 1..6!
  have hcover : ∀ (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l),
      (i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg i) →
      (¬ G_seam d l N β cfg) ∨
      (G_seam d l N β cfg ∧ ¬ goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg) ∨
      (goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg ∧
        R_cap d b r < coarseRadius d ((l + 3) / b) (dirtySet d l N b cfg.1 (uDirty hN1 u) (B_empty u cfg)) (blockOf d l b i)) ∨
      (i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ (cycleFinset (permOf d l N cfg.1) i).card ≤ n₀_src r) ∨
      (∃ y ∈ ballX d l i (D₀_src d b r), D₀_src d b r ≤ realWalkJumps d l N cfg.1 y) ∨
      (rhoGap d l N i (D₀_src d b r + 1) u cfg.1 < ((r : ℝ) ^ d)⁻¹) := by
    intro u cfg ⟨hiH, hnotq⟩
    by_cases hG : G_seam d l N β cfg
    · by_cases hgood : goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg
      · by_cases hR : coarseRadius d ((l + 3) / b) (dirtySet d l N b cfg.1 (uDirty hN1 u) (B_empty u cfg)) (blockOf d l b i) ≤ R_cap d b r
        · by_cases hex : ∃ k < n₀_src r, ¬ inFilled (dirtySet d l N b cfg.1 (uDirty hN1 u) (B_empty u cfg))
              (blockOf d l b (realWalkPos d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[k] i) (u.val * K_edge d l)))
          · by_cases hj : ∀ y ∈ ballX d l i (D₀_src d b r), realWalkJumps d l N cfg.1 y < D₀_src d b r
            · right; right; right; right; right
              by_contra hge; push Not at hge
              exact hnotq ⟨hiH, hgood, hR, hex, hj, hge⟩
            · right; right; right; right; left
              push Not at hj; exact hj
          · right; right; right; left
            refine ⟨hiH, ?_⟩
            have hfill : ∀ k < n₀_src r, inFilled (dirtySet d l N b cfg.1 (uDirty hN1 u) (B_empty u cfg))
                (blockOf d l b (realWalkPos d l N cfg.1 ((permOf d l N cfg.1 : X d l → X d l)^[k] i) (u.val * K_edge d l))) := by
              intro k hk; by_contra hnot; exact hex ⟨k, hk, hnot⟩
            have hpig : (6 * b * coarseRadius d ((l + 3) / b)
                (dirtySet d l N b cfg.1 (uDirty hN1 u) (B_empty u cfg)) (blockOf d l b i)) ^ d < n₀_src r :=
              lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left (6 * b) hR) d)
                (pigeonhole_R_cap_lt_n₀ hd hb1 hr120)
            exact (realWalk_exit_geometry (by omega) hb1 hN1 hL_200 cfg.1 u (B_empty u cfg) hgood.2 i).1
              (n₀_src r) hpig hfill
        · right; right; left; exact ⟨hgood, by omega⟩
      · right; left; exact ⟨hG, hgood⟩
    · left; exact hG
  -- Sum the 6 bounds and average over `u : Fin N`!
  have hper_u : ∀ u : Fin N,
      (∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg i),
        jointWeight d l N p q cfg) ≤
      (4 / (9 * (p_boot β) ^ 2) + 1) * t⁻¹ +
      (C_b d * ((200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2))) * t⁻¹ +
      (C_7 d * polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) * (24 * (b : ℝ)) ^ (4 * d ^ 2)) * t⁻¹ +
      2 * t⁻¹ +
      ((3 : ℝ) ^ d * polyExpConst (Real.log 2) 1 (d + 4 * d ^ 2) * (12 : ℝ) ^ (4 * d ^ 2)) * t⁻¹ +
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        rhoGap d l N i (D₀_src d b r + 1) u cfg.1 < ((r : ℝ) ^ d)⁻¹), jointWeight d l N p q cfg := by
    intro u
    have hsix := sum_filter_le_six hw_nn
      (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ ¬ isQualHole b r hN1 β u cfg i)
      (fun cfg => ¬ G_seam d l N β cfg)
      (fun cfg => G_seam d l N β cfg ∧ ¬ goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg)
      (fun cfg => goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg ∧
        R_cap d b r < coarseRadius d ((l + 3) / b) (dirtySet d l N b cfg.1 (uDirty hN1 u) (B_empty u cfg)) (blockOf d l b i))
      (fun cfg => i ∈ expHoles (extractExposure d l N ∅ cfg.1 cfg.2) 0 ∧ (cycleFinset (permOf d l N cfg.1) i).card ≤ n₀_src r)
      (fun cfg => ∃ y ∈ ballX d l i (D₀_src d b r), D₀_src d b r ≤ realWalkJumps d l N cfg.1 y)
      (fun cfg => rhoGap d l N i (D₀_src d b r + 1) u cfg.1 < ((r : ℝ) ^ d)⁻¹)
      (hcover u)
    exact hsix.trans
      (add_le_add
        (add_le_add (add_le_add (add_le_add (add_le_add hE1 (hE2 u)) (hE3 u)) hE4) hE5)
        le_rfl)
  set S_const : ℝ := (4 / (9 * (p_boot β) ^ 2) + 1) * t⁻¹ +
    (C_b d * ((200 : ℝ) ^ (2 * d - 2) * polyExpConst (c_b d) (γ_b d) (2 * d - 2) * (2 * (b : ℝ)) ^ (d - 2))) * t⁻¹ +
    (C_7 d * polyExpConst (c_7 d) (γ_7 d) (4 * d ^ 2) * (24 * (b : ℝ)) ^ (4 * d ^ 2)) * t⁻¹ +
    2 * t⁻¹ +
    ((3 : ℝ) ^ d * polyExpConst (Real.log 2) 1 (d + 4 * d ^ 2) * (12 : ℝ) ^ (4 * d ^ 2)) * t⁻¹
  calc (1 / (N : ℝ)) * ∑ u : Fin N, _
      ≤ (1 / (N : ℝ)) * ∑ u : Fin N, (S_const +
          ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
            rhoGap d l N i (D₀_src d b r + 1) u cfg.1 < ((r : ℝ) ^ d)⁻¹), jointWeight d l N p q cfg) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hper_u u) (by positivity)
    _ = S_const + (1 / (N : ℝ)) * ∑ u : Fin N,
          ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
            rhoGap d l N i (D₀_src d b r + 1) u cfg.1 < ((r : ℝ) ^ d)⁻¹), jointWeight d l N p q cfg := by
        rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1; field_simp [hNpos.ne']
    _ ≤ S_const + (2 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 + 1) * t⁻¹ := add_le_add le_rfl hE6
    _ = C_Q17_fail d β * t⁻¹ := by dsimp only [S_const, C_Q17_fail, b]; ring

open Classical in
/-- Section 15.8 eq (Q17) Part 2: uniform truncated inverse-gap expectation bound
`(1/N) * ∑ u, E[1_{i ∈ J_u} / rhoGap_i] ≤ C_Q17_rho d β * r^(3/8)`. -/
theorem expect_inv_rhoGap_Q17 {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hr_hi : r ≤ l + 3)
    (hN : N_Q16 d l β r ≤ N) (i : X d l) :
    let b := b0_coarse d β
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    have hN1 : 1 ≤ N := by
      have : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN
      have : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) this
      have := b0_coarse_ge_4 d β; omega
    haveI : NeZero ((l + 3) / b) := ⟨by
      have h1 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
      have := b0_coarse_ge_4 d β
      have := (Nat.le_div_iff_mul_le (by omega : 1 ≤ b)).mpr h1; omega⟩
    (1 / (N : ℝ)) * ∑ u : Fin N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => isQualHole b r hN1 β u cfg i),
        jointWeight d l N p q cfg / rhoGap d l N i (D₀_src d b r + 1) u cfg.1 ≤
      C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8) := by
  dsimp only
  let b := b0_coarse d β
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hL_200 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
  have hN_Q5 : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_Q5
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  haveI : NeZero ((l + 3) / b) := ⟨by
    have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  obtain ⟨_, hr120, hr16, _, hq0, hq14, _, _, _⟩ := r_Q16_basic_bounds hd hβ hr_lo hr_hi
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hβ_le_N : β ≤ (N : ℝ) := by
    have hb_β : 24 * d * Nat.ceil β ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    have h2 : (Nat.ceil β : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil β ≤ N by nlinarith)
    linarith
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr hβ_le_N
  have hw_nn : ∀ cfg, 0 ≤ jointWeight d l N p q cfg := jointWeight_nonneg d l N hp0 hp1 hq0.le (by linarith)
  have hrd_le_N : (r : ℝ) ^ d ≤ (N : ℝ) := by
    have h1 : r ^ d + 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
    exact_mod_cast (show r ^ d ≤ N by omega)
  have hNs : 1 / (N : ℝ) ≤ ((r : ℝ) ^ d)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (pow_pos hr_pos d) hrd_le_N
  have hinv := expect_inv_rhoGap_le d l N hN1 i (D₀_src d b r + 1) (by linarith) hβ_le_N
    (by positivity : 0 < ((r : ℝ) ^ d)⁻¹) (inv_le_one_of_one_le₀ (one_le_pow₀ hr1)) hNs
  have hstep1 : (1 / (N : ℝ)) * ∑ u : Fin N,
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => isQualHole b r hN1 β u cfg i),
        jointWeight d l N p q cfg / rhoGap d l N i (D₀_src d b r + 1) u cfg.1 ≤
      (1 / (N : ℝ)) * ∑ u : Fin N, ∑ ω : SwitchCfg d l N,
        if ((r : ℝ) ^ d)⁻¹ ≤ rhoGap d l N i (D₀_src d b r + 1) u ω
        then bernWeight d l N p ω / rhoGap d l N i (D₀_src d b r + 1) u ω else 0 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro u _
    have hsub : univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => isQualHole b r hN1 β u cfg i) ⊆
        univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l => ((r : ℝ) ^ d)⁻¹ ≤ rhoGap d l N i (D₀_src d b r + 1) u cfg.1) := by
      intro cfg hcfg; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcfg).2.2.2.2.2.2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun cfg _ _ =>
      div_nonneg (hw_nn cfg) (rhoGap_bounds d l N hN1 i _ u cfg.1).1).trans (le_of_eq ?_)
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ω _
    by_cases hge : ((r : ℝ) ^ d)⁻¹ ≤ rhoGap d l N i (D₀_src d b r + 1) u ω
    · simp only [hge, ↓reduceIte, jointWeight, mul_div_assoc, ← Finset.mul_sum]
      rw [← Finset.sum_div, sum_softWeight_eq_one, mul_one_div]
    · simp only [hge, ↓reduceIte, Finset.sum_const_zero]
  have h1L_le := one_add_localEdges_sq_le hd hb4 hr120 (by linarith : (0 : ℝ) ≤ β) i
  have hlog_le : Real.log (2 / ((r : ℝ) ^ d)⁻¹) / Real.log 2 + 2 ≤
      (3 + 8 * (d : ℝ) / Real.log 2) * (r : ℝ) ^ ((1 : ℝ) / 8) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_r18 : Real.log ((r : ℝ) ^ ((1 : ℝ) / 8)) ≤ (r : ℝ) ^ ((1 : ℝ) / 8) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr_pos ((1 : ℝ) / 8)); linarith
    have hlog_r : Real.log (r : ℝ) ≤ 8 * (r : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [Real.log_rpow hr_pos] at hlog_r18; linarith
    have hlog_eq : Real.log (2 / ((r : ℝ) ^ d)⁻¹) = Real.log 2 + (d : ℝ) * Real.log (r : ℝ) := by
      rw [div_inv_eq_mul, Real.log_mul (by norm_num) (pow_pos hr_pos d).ne', Real.log_pow]
    rw [hlog_eq, add_div, div_self hlog2_pos.ne']
    have hr18 : (1 : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hr1 (by norm_num)
    have hterm : (d : ℝ) * Real.log (r : ℝ) / Real.log 2 ≤ (8 * (d : ℝ) / Real.log 2) * (r : ℝ) ^ ((1 : ℝ) / 8) := by
      calc (d : ℝ) * Real.log (r : ℝ) / Real.log 2
          ≤ (d : ℝ) * (8 * (r : ℝ) ^ ((1 : ℝ) / 8)) / Real.log 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_r hd_pos.le) hlog2_pos.le
        _ = (8 * (d : ℝ) / Real.log 2) * (r : ℝ) ^ ((1 : ℝ) / 8) := by ring
    linarith
  have hr38 : (1 : ℝ) ≤ (r : ℝ) ^ ((3 : ℝ) / 8) := Real.one_le_rpow hr1 (by norm_num)
  have hprod_r : (r : ℝ) ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((1 : ℝ) / 8) = (r : ℝ) ^ ((3 : ℝ) / 8) := by
    rw [← Real.rpow_add hr_pos]; congr 1; norm_num
  refine (hstep1.trans hinv).trans ?_
  have hlog_nn : 0 ≤ Real.log (2 / ((r : ℝ) ^ d)⁻¹) / Real.log 2 + 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hge1 : 1 ≤ 2 / ((r : ℝ) ^ d)⁻¹ := by
      rw [div_inv_eq_mul]; have : (1 : ℝ) ≤ (r : ℝ) ^ d := one_le_pow₀ hr1; linarith
    have := Real.log_nonneg hge1; positivity
  calc 2 + 16 * (1 + ((localEdges d l i (D₀_src d b r + 1)).card : ℝ) * β) ^ 2 *
          (Real.log (2 / ((r : ℝ) ^ d)⁻¹) / Real.log 2 + 2)
      ≤ 2 * (r : ℝ) ^ ((3 : ℝ) / 8) +
        16 * ((1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ ((1 : ℝ) / 4)) *
          ((3 + 8 * (d : ℝ) / Real.log 2) * (r : ℝ) ^ ((1 : ℝ) / 8)) := by
        apply add_le_add (by linarith)
        rw [mul_assoc, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul h1L_le hlog_le hlog_nn (by positivity)
    _ = C_Q17_rho d β * (r : ℝ) ^ ((3 : ℝ) / 8) := by
        unfold C_Q17_rho
        calc 2 * (r : ℝ) ^ ((3 : ℝ) / 8) +
              16 * ((1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (r : ℝ) ^ ((1 : ℝ) / 4)) *
                ((3 + 8 * (d : ℝ) / Real.log 2) * (r : ℝ) ^ ((1 : ℝ) / 8))
            = 2 * (r : ℝ) ^ ((3 : ℝ) / 8) +
              16 * (1 + 2 * (d : ℝ) * (4 : ℝ) ^ d * β) ^ 2 * (3 + 8 * (d : ℝ) / Real.log 2) *
                ((r : ℝ) ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((1 : ℝ) / 8)) := by ring
          _ = _ := by rw [hprod_r]; ring

end BoundsQ17

end Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancySource
