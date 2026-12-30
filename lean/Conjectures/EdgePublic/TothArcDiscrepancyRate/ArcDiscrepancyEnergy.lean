import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyDirichlet
import Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyTerms

/-!
# Arc Discrepancy Resolvent Energy Bound (Section 15.8, eq Q21)

Completes Section 15.8 eq (Q21):
1. Term 3 bound on any box `box z_D s_D` (`r ≤ s_D ≤ l + 3`), via `coarse_flow_energy_Q9`,
   `triple_moment_bound`, `riesz_conv_torus`, and `sum_riesz_coarseBox_le`.
2. Unified single-box bound `region_energy_bound_Q21` combining Terms 1, 2, 3.
3. Quadratic closure `source_energy_Q21`: `E[⟨f_src, (1 - (1 - q) P₀)⁻¹ f_src⟩] ≤ C_Q21 d β * r^(2 - d)`.
-/

noncomputable section

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyEnergy

open Finset BigOperators
open scoped Matrix
open TorusModel DiscreteExposureBase DiscreteExposure
open LatticeNash LatticeNashFlows
open PhysTrajBwd CoarseDirtyTail CoarseGeometry CoarseDetours CoarseCapacity
open SparsityBootstrapBase SparsityBootstrap BoxVariancePrep BoxVarianceAssign BoxVarianceAvg BoxVarianceQ5
open ArcDiscrepancyFejer ArcDiscrepancyGap ArcDiscrepancyPath ArcDiscrepancyGeom ArcDiscrepancySource
open ArcDiscrepancyDirichlet ArcDiscrepancyTerms

section Term3

open Classical in
/-- Pointwise Term 3 coarse-flow energy pairing bound for a single `(u, cfg)`. -/
private lemma term3_ptwise_le {d l N b r s_D : ℕ} (hd : 3 ≤ d) (hb1 : 1 ≤ b)
    (hbM : 6 * LatticeNash.M_star d ≤ b) (hN1 : 1 ≤ N) (hL_200 : 200 * b ≤ l + 3)
    (hr120 : (120 * b) ^ (8 * d) ≤ r) (hrs : r ≤ s_D) [NeZero ((l + 3) / b)]
    (β : ℝ) (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (z_D : X d l)
    (w_fn : (SwitchCfg d l N × SoftCfg d l) → X d l → ℝ) :
    let m := (l + 3) / b
    let Q_D := coarseBox d m (boxCoverCorner z_D s_D) (boxCoverSide l b s_D)
    let W_u := coarseExt d l N b (by omega) Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) w_fn cfg
    let mult (z' : TPt d m) : ℕ :=
      ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
    let J_flow (e : TPt d m × Fin d) : ℝ := ∑ z' ∈ Q_D, (mult z' : ℝ) * torusUnitFlow d m z' e
    |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
      (W_u (exitBlock b r hN1 β u cfg i) - coarseMean d m W_u)| ≤
    Real.sqrt (fineHoleDirichlet d l (B_empty u cfg) (w_fn cfg)) *
      Real.sqrt (∑ e : TPt d m × Fin d,
        (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e : ℝ) *
          (J_flow e) ^ 2) := by
  dsimp only
  let m := (l + 3) / b
  let Q_D := coarseBox d m (boxCoverCorner z_D s_D) (boxCoverSide l b s_D)
  let W_u := coarseExt d l N b (by omega) Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) w_fn cfg
  let mult (z' : TPt d m) : ℕ :=
    ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
  let J_flow (e : TPt d m × Fin d) : ℝ := ∑ z' ∈ Q_D, (mult z' : ℝ) * torusUnitFlow d m z' e
  by_cases hne : (qualSet b r hN1 β u cfg ∩ box d l z_D s_D).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    have hgood : goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg :=
      (mem_filter.mp (mem_inter.mp hi₀).1).2.2.1
    have hmaps : ∀ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D, exitBlock b r hN1 β u cfg i ∈ Q_D := fun i hi =>
      exitBlock_mem_coarseBox hd hb1 hN1 hL_200 hr120 hrs u cfg z_D (mem_inter.mp hi).2
        (mem_filter.mp (mem_inter.mp hi).1).2
    have hdiv_eq : ∑ x : TPt d m, divTorus d m J_flow x * W_u x =
        ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
          (W_u (exitBlock b r hN1 β u cfg i) - coarseMean d m W_u) := by
      have hdiv_x : ∀ x : TPt d m, divTorus d m J_flow x =
          ∑ z' ∈ Q_D, (mult z' : ℝ) * divTorus d m (torusUnitFlow d m z') x := by
        intro x; unfold divTorus J_flow
        simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro z' _; rw [← Finset.mul_sum]
      simp_rw [hdiv_x, Finset.sum_mul]; rw [Finset.sum_comm]
      have hper_z' : ∀ z' ∈ Q_D, ∑ x : TPt d m, (mult z' : ℝ) * divTorus d m (torusUnitFlow d m z') x * W_u x =
          (mult z' : ℝ) * (W_u z' - coarseMean d m W_u) := by
        intro z' _
        calc ∑ x : TPt d m, (mult z' : ℝ) * divTorus d m (torusUnitFlow d m z') x * W_u x
            = (mult z' : ℝ) * ∑ x : TPt d m, divTorus d m (torusUnitFlow d m z') x * W_u x := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
          _ = (mult z' : ℝ) * (W_u z' - coarseMean d m W_u) := by
              congr 1; simp_rw [divTorus_torusUnitFlow, sub_mul, Finset.sum_sub_distrib]
              congr 1
              · rw [Finset.sum_eq_single z']
                · simp
                · intro x _ hne; simp [hne]
                · intro h; exact absurd (mem_univ _) h
              · unfold coarseMean; rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl hper_z', ← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl; intro z' _
      have hcongr : ∑ i ∈ (qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z'),
            (W_u (exitBlock b r hN1 β u cfg i) - coarseMean d m W_u) =
          ∑ _i ∈ (qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z'),
            (W_u z' - coarseMean d m W_u) :=
        Finset.sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hq9 := coarse_flow_energy_Q9 hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u)
      (G_seam d l N β) w_fn hgood J_flow
    dsimp only at hq9
    rw [hdiv_eq] at hq9
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (fineHoleDirichlet_nonneg _ _ _ _)]
    exact Real.sqrt_le_sqrt hq9
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

open Classical in
/-- Pointwise squared-flow bound for Term 3 on a single `(u, cfg, e)`. -/
private lemma term3_Jsq_le {d l N b r s_D : ℕ} (hd : 3 ≤ d) (hb1 : 1 ≤ b) (hN1 : 1 ≤ N)
    (hL_200 : 200 * b ≤ l + 3) [NeZero ((l + 3) / b)]
    (β : ℝ) (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (z_D : X d l)
    (e : TPt d ((l + 3) / b) × Fin d) :
    let m := (l + 3) / b
    let Q_D := coarseBox d m (boxCoverCorner z_D s_D) (boxCoverSide l b s_D)
    let mult (z' : TPt d m) : ℕ :=
      ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
    let J_flow : ℝ := ∑ z' ∈ Q_D, (mult z' : ℝ) * torusUnitFlow d m z' e
    J_flow ^ 2 ≤ (6 * (b : ℝ)) ^ (2 * d) * (C_tflow d) ^ 2 *
      ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D,
        (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₁ : ℝ) ^ d *
        (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₂ : ℝ) ^ d *
        ((1 + (torusDist d m e.1 z₁ : ℝ)) ^ (1 - (d : ℝ)) * (1 + (torusDist d m e.1 z₂ : ℝ)) ^ (1 - (d : ℝ))) := by
  dsimp only
  let m := (l + 3) / b
  let Q_D := coarseBox d m (boxCoverCorner z_D s_D) (boxCoverSide l b s_D)
  let mult (z' : TPt d m) : ℕ :=
    ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
  let J_flow : ℝ := ∑ z' ∈ Q_D, (mult z' : ℝ) * torusUnitFlow d m z' e
  have habs : |J_flow| ≤ (6 * (b : ℝ)) ^ d * C_tflow d *
      ∑ z' ∈ Q_D, (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z' : ℝ) ^ d *
        (1 + (torusDist d m e.1 z' : ℝ)) ^ (1 - (d : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro z' _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := card_exitBlock_fiber_le r hd hb1 hN1 hL_200 β u cfg (box d l z_D s_D) z'
    have h2 := abs_torusUnitFlow_le hd z' e
    have hm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hrew : (6 * (b : ℝ)) ^ d *
        (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z' : ℝ) ^ d *
        (C_tflow d * (1 + (torusDist d m e.1 z' : ℝ)) ^ (1 - (d : ℝ))) =
      (6 * (b : ℝ)) ^ d * C_tflow d *
        ((radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z' : ℝ) ^ d *
          (1 + (torusDist d m e.1 z' : ℝ)) ^ (1 - (d : ℝ))) := by ring
    exact hm.trans (le_of_eq hrew)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq
  refine hsq.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, ← pow_mul, show d * 2 = 2 * d by ring,
      sq (∑ z' ∈ Q_D, _), Finset.sum_mul]
  congr 1; apply Finset.sum_congr rfl; intro z₁ _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z₂ _; ring

open Classical in
/-- Per-`u` Factor 2 bound for Term 3: triple moment + Riesz convolution over `Q_D`. -/
private lemma term3_per_u_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r s_D : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hrs : r ≤ s_D) (hs_hi : s_D ≤ l + 3)
    (hN : N_Q21 d l β r ≤ N) (hN1 : 1 ≤ N)
    (hbM : 6 * LatticeNash.M_star d ≤ b0_coarse d β) (hL_200 : 200 * b0_coarse d β ≤ l + 3)
    [NeZero ((l + 3) / b0_coarse d β)] (z z_D : X d l) (u : Fin N) :
    let b := b0_coarse d β
    let m := (l + 3) / b
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    let θ : ℝ := 1 - bL d l N p q
    let s_Q := boxCoverSide l b s_D
    let Q_D := coarseBox d m (boxCoverCorner z_D s_D) s_Q
    let mult (cfg : SwitchCfg d l N × SoftCfg d l) (z' : TPt d m) : ℕ :=
      ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
    let J_flow (cfg : SwitchCfg d l N × SoftCfg d l) (e : TPt d m × Fin d) : ℝ :=
      ∑ z' ∈ Q_D, (mult cfg z' : ℝ) * torusUnitFlow d m z' e
    let M_trip : ℝ := Real.sqrt (momentConst (C_8 d) (c_8 d b) (ξ_8 d) 2) *
      Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d))
    ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      (if normOk b r hN1 β θ z u cfg then (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
        (Real.sqrt (∑ e : TPt d m × Fin d,
          (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e : ℝ) *
            (J_flow cfg e) ^ 2)) ^ 2 ≤
    (1 / (N : ℝ)) * ((6 * (b : ℝ)) ^ (2 * d) * (C_tflow d) ^ 2 * (d : ℝ) * C_conv d *
      (4 + (d : ℝ)) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ (d + 2) * M_trip) := by
  dsimp only
  let b := b0_coarse d β
  let m := (l + 3) / b
  let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
  let q : ℝ := t / (V d l : ℝ)
  let p : ℝ := β / (N : ℝ)
  let θ : ℝ := 1 - bL d l N p q
  let s_Q := boxCoverSide l b s_D
  let Q_D := coarseBox d m (boxCoverCorner z_D s_D) s_Q
  let mult (cfg : SwitchCfg d l N × SoftCfg d l) (z' : TPt d m) : ℕ :=
    ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
  let J_flow (cfg : SwitchCfg d l N × SoftCfg d l) (e : TPt d m × Fin d) : ℝ :=
    ∑ z' ∈ Q_D, (mult cfg z' : ℝ) * torusUnitFlow d m z' e
  let M_trip : ℝ := Real.sqrt (momentConst (C_8 d) (c_8 d b) (ξ_8 d) 2) *
    Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d))
  let K_R (e : TPt d m × Fin d) (z₁ z₂ : TPt d m) : ℝ :=
    (1 + (torusDist d m e.1 z₁ : ℝ)) ^ (1 - (d : ℝ)) * (1 + (torusDist d m e.1 z₂ : ℝ)) ^ (1 - (d : ℝ))
  have hb4 : 4 ≤ b := b0_coarse_ge_4 d β
  have hb1 : 1 ≤ b := by omega
  have hβ_boot : β₀_boot d ≤ β := le_trans (β₀_boot_le_β₀_Q5 d) hβ
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hL_boot : L₀_boot d β ≤ l + 3 := le_trans (le_max_left _ _) hL
  have hN_Q16 : N_Q16 d l β r ≤ N := le_trans (le_max_left _ _) hN
  have hN_Q5 : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) hN_Q16
  have hN_boot : N₀_boot d l β ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_Q5
  have hN_b : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_Q5
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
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
  obtain ⟨hsQ_ge1, hsQ_le_m, _, _⟩ := boxCoverSide_bounds hb1 hL_200 (by omega : 2 * b ≤ s_D) hs_hi
  have hsp : ∀ S : Finset (X d l),
      (∀ (x₀ : X d l) (rad : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ rad)).card : ℝ) ≤
        DetourFlowEnergy.M0_sp d * (1 + (rad : ℝ)) ^ alpha_coarse) →
      ∑ cfg ∈ univ.filter (fun cfg : SwitchCfg d l N × SoftCfg d l =>
        G_seam d l N β cfg ∧ S ⊆ B_empty u cfg), jointWeight d l N p q cfg ≤ (p_eff d β) ^ S.card :=
    fun S hS => sparsity_Gseam_expBlocked hd hβ_boot hL_boot hN_boot hq_lo (by linarith) ∅ u S hS
  let S_g := univ.filter (goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β))
  have hstep1 : ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      (if normOk b r hN1 β θ z u cfg then (1 / (N : ℝ)) * jointWeight d l N p q cfg else 0) *
        (Real.sqrt (∑ e : TPt d m × Fin d,
          (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e : ℝ) *
            (J_flow cfg e) ^ 2)) ^ 2 ≤
      ∑ cfg ∈ S_g, ((1 / (N : ℝ)) * jointWeight d l N p q cfg) *
        ∑ e : TPt d m × Fin d,
          (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e : ℝ) *
            ((6 * (b : ℝ)) ^ (2 * d) * (C_tflow d) ^ 2 *
              ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D,
                (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₁ : ℝ) ^ d *
                (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₂ : ℝ) ^ d *
                K_R e z₁ z₂) := by
    rw [Finset.sum_filter]; apply Finset.sum_le_sum; intro cfg _
    have hsum_nn : 0 ≤ ∑ e : TPt d m × Fin d,
        (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e : ℝ) *
          (J_flow cfg e) ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [Real.sq_sqrt hsum_nn]
    by_cases hgood : goodGeom d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg
    · rw [if_pos hgood]
      split_ifs
      · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (hw_nn cfg))
        exact Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (term3_Jsq_le hd hb1 hN1 hL_200 β u cfg z_D e) (Nat.cast_nonneg _)
      · rw [zero_mul]
        exact mul_nonneg (mul_nonneg (by positivity) (hw_nn cfg))
          (Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (by dsimp only [K_R]; positivity))))
    · rw [if_neg hgood]
      have hload0 : ∀ e : TPt d m × Fin d,
          coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e = 0 :=
        fun e => by unfold coarseLoad; rw [if_neg hgood]
      have hz : ∑ e : TPt d m × Fin d,
          (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e : ℝ) *
            (J_flow cfg e) ^ 2 = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [hload0 e, Nat.cast_zero, zero_mul]
      rw [hz, mul_zero]
  let T_term (cfg : SwitchCfg d l N × SoftCfg d l) (e : TPt d m × Fin d) (z₁ z₂ : TPt d m) : ℝ :=
    K_R e z₁ z₂ * (jointWeight d l N p q cfg *
      (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e : ℝ) *
      (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₁ : ℝ) ^ d *
      (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₂ : ℝ) ^ d)
  have hLHS_rew : (∑ cfg ∈ S_g, ((1 / (N : ℝ)) * jointWeight d l N p q cfg) *
        ∑ e : TPt d m × Fin d,
          (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e : ℝ) *
            ((6 * (b : ℝ)) ^ (2 * d) * (C_tflow d) ^ 2 *
              ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D,
                (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₁ : ℝ) ^ d *
                (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₂ : ℝ) ^ d *
                K_R e z₁ z₂)) =
      (1 / (N : ℝ)) * (6 * (b : ℝ)) ^ (2 * d) * (C_tflow d) ^ 2 *
        ∑ cfg ∈ S_g, ∑ e : TPt d m × Fin d, ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, T_term cfg e z₁ z₂ := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro cfg _
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro z₁ _
    apply Finset.sum_congr rfl; intro z₂ _
    dsimp only [T_term]; ring
  have hswap : ∑ cfg ∈ S_g, ∑ e : TPt d m × Fin d, ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, T_term cfg e z₁ z₂ =
      ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, ∑ e : TPt d m × Fin d,
        K_R e z₁ z₂ *
          ∑ cfg ∈ S_g, jointWeight d l N p q cfg *
            (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e : ℝ) *
            (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₁ : ℝ) ^ d *
            (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₂ : ℝ) ^ d := by
    calc ∑ cfg ∈ S_g, ∑ e : TPt d m × Fin d, ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, T_term cfg e z₁ z₂
        = ∑ e : TPt d m × Fin d, ∑ cfg ∈ S_g, ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, T_term cfg e z₁ z₂ := Finset.sum_comm
      _ = ∑ e : TPt d m × Fin d, ∑ z₁ ∈ Q_D, ∑ cfg ∈ S_g, ∑ z₂ ∈ Q_D, T_term cfg e z₁ z₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e : TPt d m × Fin d, ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, ∑ cfg ∈ S_g, T_term cfg e z₁ z₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z₁ ∈ Q_D, ∑ e : TPt d m × Fin d, ∑ z₂ ∈ Q_D, ∑ cfg ∈ S_g, T_term cfg e z₁ z₂ := Finset.sum_comm
      _ = ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, ∑ e : TPt d m × Fin d, ∑ cfg ∈ S_g, T_term cfg e z₁ z₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro z₁ _
          apply Finset.sum_congr rfl; intro z₂ _
          apply Finset.sum_congr rfl; intro e _
          dsimp only [T_term]; rw [← Finset.mul_sum]
  have hconv_sum : ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, ∑ e : TPt d m × Fin d,
        K_R e z₁ z₂ *
          ∑ cfg ∈ S_g, jointWeight d l N p q cfg *
            (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg e : ℝ) *
            (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₁ : ℝ) ^ d *
            (radiusR d l N b Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) cfg z₂ : ℝ) ^ d ≤
      (d : ℝ) * C_conv d * ((4 + (d : ℝ)) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ (d + 2)) * M_trip := by
    calc _ ≤ ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, ∑ e : TPt d m × Fin d, K_R e z₁ z₂ * M_trip := by
          apply Finset.sum_le_sum; intro z₁ _
          apply Finset.sum_le_sum; intro z₂ _
          apply Finset.sum_le_sum; intro e _
          apply mul_le_mul_of_nonneg_left _ (by dsimp only [K_R]; positivity)
          exact triple_moment_bound (d := d) (l := l) (N := N) (b := b)
            hd (by linarith) le_rfl hN_b hL_200 (le_max_left _ _) hpeff_pos.le
            (p_eff_le_p0_coarse_of_ge hd hβ) (jointWeight d l N p q) hw_nn hw_sum
            Prod.fst hmarg (G_seam d l N β) (uDirty hN1 u) (B_empty u) hsp e z₁ z₂
      _ = M_trip * ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, ∑ e : TPt d m × Fin d, K_R e z₁ z₂ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z₁ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z₂ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
      _ ≤ M_trip * ((d : ℝ) * C_conv d * ∑ z₁ ∈ Q_D, ∑ z₂ ∈ Q_D, (1 + (torusDist d m z₁ z₂ : ℝ)) ^ (2 - (d : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by dsimp only [M_trip]; positivity)
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro z₁ _
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro z₂ _
          rw [Fintype.sum_prod_type]
          dsimp only [K_R]
          simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (riesz_conv_torus hd z₁ z₂) (Nat.cast_nonneg d)
      _ ≤ M_trip * ((d : ℝ) * C_conv d * ((4 + (d : ℝ)) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ (d + 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by dsimp only [M_trip]; positivity)
          exact mul_le_mul_of_nonneg_left (sum_riesz_coarseBox_le hd (boxCoverCorner z_D s_D) hsQ_ge1 hsQ_le_m)
            (mul_nonneg (Nat.cast_nonneg d) (C_conv_pos d).le)
      _ = _ := by ring
  refine hstep1.trans ?_
  rw [hLHS_rew, hswap]
  calc (1 / (N : ℝ)) * (6 * (b : ℝ)) ^ (2 * d) * (C_tflow d) ^ 2 * _
      ≤ (1 / (N : ℝ)) * (6 * (b : ℝ)) ^ (2 * d) * (C_tflow d) ^ 2 *
          ((d : ℝ) * C_conv d * ((4 + (d : ℝ)) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ (d + 2)) * M_trip) :=
        mul_le_mul_of_nonneg_left hconv_sum (by positivity)
    _ = _ := by ring

open Classical in
/-- Term 3 bound on any box `D = box d l z_D s_D` (`r ≤ s_D ≤ l + 3`). -/
private lemma region_term3_le {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r s_D : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hrs : r ≤ s_D) (hs_hi : s_D ≤ l + 3)
    (hN : N_Q21 d l β r ≤ N) (z z_D : X d l) :
    let b := b0_coarse d β
    let m := (l + 3) / b
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    let θ : ℝ := 1 - bL d l N p q
    have hN1 : 1 ≤ N := by
      have : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
      have : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) this
      have := b0_coarse_ge_4 d β; omega
    haveI : NeZero m := ⟨by
      have h1 : 200 * b ≤ l + 3 := le_trans (le_max_right _ _) hL
      have := b0_coarse_ge_4 d β
      have := (Nat.le_div_iff_mul_le (by omega : 1 ≤ b)).mpr h1; omega⟩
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
    (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        (if normOk b r hN1 β θ z u cfg then
          |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
            (W_u u cfg (exitBlock b r hN1 β u cfg i) - coarseMean d m (W_u u cfg))|
         else 0)) ≤
    C_T3 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) := by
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
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  haveI : NeZero m := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  obtain ⟨hr2b, hr120, hr16, _, hq0, hq14, _, _, _⟩ := r_Q16_basic_bounds hd hβ hr_lo (le_trans hrs hs_hi)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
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
  obtain ⟨_, _, _, hsQ_le_9⟩ := boxCoverSide_bounds hb1 hL_200 (by omega : 2 * b ≤ s_D) hs_hi
  let mult (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (z' : TPt d m) : ℕ :=
    ((qualSet b r hN1 β u cfg ∩ box d l z_D s_D).filter (fun i => exitBlock b r hN1 β u cfg i = z')).card
  let J_flow (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (e : TPt d m × Fin d) : ℝ :=
    ∑ z' ∈ Q_D, (mult u cfg z' : ℝ) * torusUnitFlow d m z' e
  let Ω₂ := Fin N × (SwitchCfg d l N × SoftCfg d l)
  let W₂ (x : Ω₂) : ℝ := if normOk b r hN1 β θ z x.1 x.2 then (1 / (N : ℝ)) * jointWeight d l N p q x.2 else 0
  let A₂ (x : Ω₂) : ℝ := Real.sqrt (fineHoleDirichlet d l (B_empty x.1 x.2) (w_u x.1 x.2))
  let B₂ (x : Ω₂) : ℝ := Real.sqrt (∑ e : TPt d m × Fin d,
    (coarseLoad d l N b hd hbM hL_200 Prod.fst (uDirty hN1 x.1) (B_empty x.1) (G_seam d l N β) x.2 e : ℝ) *
      (J_flow x.1 x.2 e) ^ 2)
  have hW₂_nn : ∀ x : Ω₂, 0 ≤ W₂ x := fun x => by
    dsimp only [W₂]; split_ifs <;> [exact mul_nonneg (by positivity) (hw_nn _); exact le_rfl]
  have hcs := weighted_cs_le (univ : Finset Ω₂) (w := W₂) (a := A₂) (b := B₂)
    (fun x _ => hW₂_nn x) (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
  have hF1 : ∑ x : Ω₂, W₂ x * (A₂ x) ^ 2 ≤ E_energy + (r : ℝ) ^ (2 - (d : ℝ)) := by
    have hD_avg := dirichlet_avg_le_Q21 hd hβ hL hr_lo (le_trans hrs hs_hi) hN z
    dsimp only at hD_avg
    refine le_trans ?_ hD_avg
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro cfg _
    have hd_nn := fineHoleDirichlet_nonneg d l (B_empty u cfg) (w_u u cfg)
    dsimp only [W₂, A₂]; rw [Real.sq_sqrt hd_nn]
    by_cases hok : normOk b r hN1 β θ z u cfg
    · rw [if_pos hok, if_pos hok.1]
      exact le_of_eq (mul_assoc (1 / (N : ℝ)) (jointWeight d l N p q cfg) _)
    · rw [if_neg hok, zero_mul]
      split_ifs <;> [exact mul_nonneg (by positivity) (mul_nonneg (hw_nn cfg) hd_nn); simp]
  let M_trip : ℝ := Real.sqrt (momentConst (C_8 d) (c_8 d b) (ξ_8 d) 2) *
    Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d))
  have hF2 : ∑ x : Ω₂, W₂ x * (B₂ x) ^ 2 ≤
      (6 : ℝ) ^ (2 * d) * (9 : ℝ) ^ (d + 2) * (b : ℝ) ^ (d - 2) *
      (C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (4 + (d : ℝ)) * (3 : ℝ) ^ d * M_trip * (s_D : ℝ) ^ (d + 2) := by
    have hsQ_pow : (6 * (b : ℝ)) ^ (2 * d) * (s_Q : ℝ) ^ (d + 2) ≤
        (6 : ℝ) ^ (2 * d) * (9 : ℝ) ^ (d + 2) * (b : ℝ) ^ (d - 2) * (s_D : ℝ) ^ (d + 2) := by
      have h1 : (s_Q : ℝ) ^ (d + 2) ≤ (9 : ℝ) ^ (d + 2) * (s_D : ℝ) ^ (d + 2) / (b : ℝ) ^ (d + 2) := by
        calc (s_Q : ℝ) ^ (d + 2) ≤ (9 * ((s_D : ℝ) / (b : ℝ))) ^ (d + 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hsQ_le_9 (d + 2)
          _ = (9 : ℝ) ^ (d + 2) * (s_D : ℝ) ^ (d + 2) / (b : ℝ) ^ (d + 2) := by rw [mul_pow, div_pow, mul_div_assoc]
      calc (6 * (b : ℝ)) ^ (2 * d) * (s_Q : ℝ) ^ (d + 2)
          ≤ (6 * (b : ℝ)) ^ (2 * d) * ((9 : ℝ) ^ (d + 2) * (s_D : ℝ) ^ (d + 2) / (b : ℝ) ^ (d + 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (6 : ℝ) ^ (2 * d) * (9 : ℝ) ^ (d + 2) * (b : ℝ) ^ (d - 2) * (s_D : ℝ) ^ (d + 2) := by
            rw [mul_pow, show 2 * d = (d - 2) + (d + 2) by omega, pow_add (b : ℝ)]
            have hb_ne : ((b : ℝ) ^ (d + 2)) ≠ 0 := (pow_pos hb_pos (d + 2)).ne'
            field_simp [hb_ne]
    rw [Fintype.sum_prod_type]
    calc ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, W₂ (u, cfg) * (B₂ (u, cfg)) ^ 2
        ≤ ∑ _u : Fin N, ((1 / (N : ℝ)) * ((6 * (b : ℝ)) ^ (2 * d) * (C_tflow d) ^ 2 * (d : ℝ) * C_conv d *
            (4 + (d : ℝ)) * (3 : ℝ) ^ d * (s_Q : ℝ) ^ (d + 2) * M_trip)) :=
          Finset.sum_le_sum fun u _ => term3_per_u_le hd hβ hL hr_lo hrs hs_hi hN hN1 hbM hL_200 z z_D u
      _ = ((6 * (b : ℝ)) ^ (2 * d) * (s_Q : ℝ) ^ (d + 2)) *
            ((C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (4 + (d : ℝ)) * (3 : ℝ) ^ d * M_trip) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
          field_simp [hN_ne]
      _ ≤ ((6 : ℝ) ^ (2 * d) * (9 : ℝ) ^ (d + 2) * (b : ℝ) ^ (d - 2) * (s_D : ℝ) ^ (d + 2)) *
            ((C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (4 + (d : ℝ)) * (3 : ℝ) ^ d * M_trip) :=
          mul_le_mul_of_nonneg_right hsQ_pow (by have := (C_conv_pos d).le; dsimp only [M_trip]; positivity)
      _ = _ := by ring
  have hsum_bd : (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          (if normOk b r hN1 β θ z u cfg then
            |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
              (W_u u cfg (exitBlock b r hN1 β u cfg i) - coarseMean d m (W_u u cfg))|
           else 0) ≤
      ∑ x : Ω₂, W₂ x * A₂ x * B₂ x := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro cfg _
    dsimp only [W₂, A₂, B₂]
    by_cases hok : normOk b r hN1 β θ z u cfg
    · rw [if_pos hok, if_pos hok, ← mul_assoc, mul_assoc ((1 / (N : ℝ)) * jointWeight d l N p q cfg)]
      exact mul_le_mul_of_nonneg_left
        (term3_ptwise_le hd hb1 hbM hN1 hL_200 hr120 hrs β u cfg z_D (w_u u))
        (mul_nonneg (by positivity) (hw_nn cfg))
    · rw [if_neg hok, if_neg hok, mul_zero, mul_zero, zero_mul, zero_mul]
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
  have hsd_le : Real.sqrt ((s_D : ℝ) ^ (d + 2)) / (s_D : ℝ) ^ d ≤ (r : ℝ) ^ ((2 - (d : ℝ)) / 2) := by
    have h1 : Real.sqrt ((s_D : ℝ) ^ (d + 2)) / (s_D : ℝ) ^ d = (s_D : ℝ) ^ ((2 - (d : ℝ)) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (s_D : ℝ) (d + 2), ← Real.rpow_natCast (s_D : ℝ) d,
          ← Real.rpow_mul hs_pos.le, ← Real.rpow_sub hs_pos]
      congr 1; push_cast; ring
    rw [h1]
    have hrsR : (r : ℝ) ≤ (s_D : ℝ) := by exact_mod_cast hrs
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact Real.rpow_le_rpow_of_nonpos hr_pos hrsR (by linarith)
  calc (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l, _)
      ≤ (4 / (s_D : ℝ) ^ d) * (Real.sqrt (E_energy + (r : ℝ) ^ (2 - (d : ℝ))) *
          Real.sqrt ((6 : ℝ) ^ (2 * d) * (9 : ℝ) ^ (d + 2) * (b : ℝ) ^ (d - 2) *
            (C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (4 + (d : ℝ)) * (3 : ℝ) ^ d * M_trip * (s_D : ℝ) ^ (d + 2))) :=
        mul_le_mul_of_nonneg_left (hsum_bd.trans (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hF1)
          (Real.sqrt_le_sqrt hF2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (by positivity)
    _ = C_T3 d β * (Real.sqrt ((s_D : ℝ) ^ (d + 2)) / (s_D : ℝ) ^ d) * Real.sqrt (E_energy + (r : ℝ) ^ (2 - (d : ℝ))) := by
        dsimp only [C_T3, M_trip, b]
        have hnn : 0 ≤ (6 : ℝ) ^ (2 * d) * (9 : ℝ) ^ (d + 2) * (b0_coarse d β : ℝ) ^ (d - 2) *
            (C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (4 + (d : ℝ)) * (3 : ℝ) ^ d *
            Real.sqrt (momentConst (C_8 d) (c_8 d (b0_coarse d β)) (ξ_8 d) 2) *
            Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d)) := by
          have := (C_conv_pos d).le; positivity
        rw [show (6 : ℝ) ^ (2 * d) * (9 : ℝ) ^ (d + 2) * (b0_coarse d β : ℝ) ^ (d - 2) *
              (C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (4 + (d : ℝ)) * (3 : ℝ) ^ d *
              (Real.sqrt (momentConst (C_8 d) (c_8 d (b0_coarse d β)) (ξ_8 d) 2) *
               Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d))) * (s_D : ℝ) ^ (d + 2) =
            ((6 : ℝ) ^ (2 * d) * (9 : ℝ) ^ (d + 2) * (b0_coarse d β : ℝ) ^ (d - 2) *
              (C_tflow d) ^ 2 * (d : ℝ) * C_conv d * (4 + (d : ℝ)) * (3 : ℝ) ^ d *
              Real.sqrt (momentConst (C_8 d) (c_8 d (b0_coarse d β)) (ξ_8 d) 2) *
              Real.sqrt (momentConst (C_7 d) (c_7 d) (γ_7 d) (4 * d))) * (s_D : ℝ) ^ (d + 2) by ring,
          Real.sqrt_mul hnn]
        ring
    _ ≤ C_T3 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsd_le (C_T3_nonneg d β)) hsqrt_E
          (Real.sqrt_nonneg _) (mul_nonneg (C_T3_nonneg d β) (Real.rpow_nonneg hr_pos.le _))

end Term3

section SourceEnergyQ21

open Classical in
/-- Unified single-region bound combining Terms 1, 2, and 3 for ANY box `box d l z_D s_D`
with `r ≤ s_D ≤ l + 3`. -/
private lemma region_energy_bound_Q21 {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l + 3) {r s_D : ℕ} (hr_lo : r₀_Q16 d β ≤ r) (hrs : r ≤ s_D) (hs_hi : s_D ≤ l + 3)
    (hN : N_Q21 d l β r ≤ N) (z z_D : X d l) :
    let b := b0_coarse d β
    let m := (l + 3) / b
    let t : ℝ := (r : ℝ) ^ (((d : ℝ) - 2) / 2)
    let q : ℝ := t / (V d l : ℝ)
    let p : ℝ := β / (N : ℝ)
    let θ : ℝ := 1 - bL d l N p q
    have hN1 : 1 ≤ N := by
      have : N_Q5 d l β r q ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
      have : b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) this
      have := b0_coarse_ge_4 d β; omega
    haveI : NeZero m := ⟨by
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
    let W_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : TPt d m → ℝ :=
      coarseExt d l N b (by omega) Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) (w_u u) cfg
    let E_energy : ℝ := ∑ ex : Exposure d l N,
      if hval : isValidExposure d l N ∅ ex then
        expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
      else 0
    (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        (if normOk b r hN1 β θ z u cfg then
          |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
            (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))|
         else 0)) ≤
    (C_T1 d β + C_T2 d β + C_T3 d β) * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) *
      (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) := by
  dsimp only
  let b := b0_coarse d β
  let m := (l + 3) / b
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
  haveI : NeZero m := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
  obtain ⟨_, _, hr16, _, hq0, hq14, _, _, _⟩ := r_Q16_basic_bounds hd hβ hr_lo (le_trans hrs hs_hi)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2β_le_N : 2 * β ≤ (N : ℝ) := by
    have h1 : Nat.ceil (2 * β) + 1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil (2 * β)).trans (by exact_mod_cast (le_trans (Nat.le_succ _) h1))
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hNpos.le
  have hp1 : p ≤ 1 := (div_le_one hNpos).mpr (by linarith)
  have hw_nn := jointWeight_nonneg d l N hp0 hp1 hq0.le (by linarith)
  let v_of (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex) : H0 ex → ℝ :=
    (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)
  let v_ext (ex : Exposure d l N) (i : X d l) : ℝ :=
    if hval : isValidExposure d l N ∅ ex then
      if hi : i ∈ expHoles ex 0 then v_of ex hval ⟨i, hi⟩ else 0
    else 0
  let w_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : X d l → ℝ :=
    physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
      p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l)
  let W_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : TPt d m → ℝ :=
    coarseExt d l N b (by omega) Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) (w_u u) cfg
  let E_energy : ℝ := ∑ ex : Exposure d l N,
    if hval : isValidExposure d l N ∅ ex then
      expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
    else 0
  have h1 := region_term1_le hd hβ hL hr_lo hrs hs_hi hN z z_D
  have h2 := region_term2_le hd hβ hL hr_lo hrs hs_hi hN z z_D
  have h3 := region_term3_le hd hβ hL hr_lo hrs hs_hi hN z z_D
  dsimp only at h1 h2 h3
  have hsplit : ∀ (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l),
      (if normOk b r hN1 β θ z u cfg then
        |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
          (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))|
       else 0) ≤
      (if normOk b r hN1 β θ z u cfg then
        ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
          |v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - w_u u cfg (exitHole b r hN1 β u cfg i)|
       else 0) +
      (if normOk b r hN1 β θ z u cfg then
        ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
          |w_u u cfg (exitHole b r hN1 β u cfg i) - W_u u cfg (exitBlock b r hN1 β u cfg i)|
       else 0) +
      (if normOk b r hN1 β θ z u cfg then
        |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
          (W_u u cfg (exitBlock b r hN1 β u cfg i) - coarseMean d m (W_u u cfg))|
       else 0) := by
    intro u cfg
    by_cases hok : normOk b r hN1 β θ z u cfg
    · rw [if_pos hok, if_pos hok, if_pos hok, if_pos hok]
      set S := qualSet b r hN1 β u cfg ∩ box d l z_D s_D
      have htel : ∀ (f1 f2 f3 f4 : X d l → ℝ),
          |∑ i ∈ S, (f1 i - f4 i)| ≤
            (∑ i ∈ S, |f1 i - f2 i|) + (∑ i ∈ S, |f2 i - f3 i|) + |∑ i ∈ S, (f3 i - f4 i)| := by
        intro f1 f2 f3 f4
        have hid : ∑ i ∈ S, (f1 i - f4 i) =
            (∑ i ∈ S, (f1 i - f2 i)) + (∑ i ∈ S, (f2 i - f3 i)) + (∑ i ∈ S, (f3 i - f4 i)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hid]
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))) le_rfl)
      exact htel
        (fun i => v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i)
        (fun i => w_u u cfg (exitHole b r hN1 β u cfg i))
        (fun i => W_u u cfg (exitBlock b r hN1 β u cfg i))
        (fun _ => coarseMean d m (W_u u cfg))
    · rw [if_neg hok, if_neg hok, if_neg hok, if_neg hok]; norm_num
  have hsum_tri : (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          (if normOk b r hN1 β θ z u cfg then
            |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
              (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))|
           else 0)) ≤
      (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          (if normOk b r hN1 β θ z u cfg then
            ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
              |v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - w_u u cfg (exitHole b r hN1 β u cfg i)|
           else 0)) +
      (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          (if normOk b r hN1 β θ z u cfg then
            ∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
              |w_u u cfg (exitHole b r hN1 β u cfg i) - W_u u cfg (exitBlock b r hN1 β u cfg i)|
           else 0)) +
      (4 / (s_D : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
        jointWeight d l N p q cfg *
          (if normOk b r hN1 β θ z u cfg then
            |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z_D s_D,
              (W_u u cfg (exitBlock b r hN1 β u cfg i) - coarseMean d m (W_u u cfg))|
           else 0)) := by
    have hle := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin N))) =>
      Finset.sum_le_sum fun cfg (_ : cfg ∈ (univ : Finset (SwitchCfg d l N × SoftCfg d l))) =>
        mul_le_mul_of_nonneg_left (hsplit u cfg) (hw_nn cfg)
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (4 / (s_D : ℝ) ^ d) * (1 / (N : ℝ)) by positivity)
    rw [mul_assoc] at hmul
    refine hmul.trans (le_of_eq ?_)
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  have h1' : C_T1 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * Real.sqrt E_energy ≤
      C_T1 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hr_pos.le _))
      (mul_nonneg (C_T1_nonneg d β) (Real.rpow_nonneg hr_pos.le _))
  have hadd : (C_T1 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2))) +
      (C_T2 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2))) +
      (C_T3 d β * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) * (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2))) =
      (C_T1 d β + C_T2 d β + C_T3 d β) * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) *
        (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) := by ring
  linarith only [hsum_tri, h1, h1', h2, h3, hadd]

/-- The full torus `univ : Finset (X d l)` equals `box d l 0 (l + 3)`. -/
lemma box_zero_full_eq_univ (d l : ℕ) : box d l 0 (l + 3) = univ := by
  apply Finset.eq_univ_of_card
  rw [card_box d l 0 (l + 3) le_rfl, card_X d l]

open Classical in
/-- Pointwise cancellation of any constant `Wb` against the mean-zero source `F_src`. -/
private lemma source_cancel_Wbar {d l N b r : ℕ} (hN1 : 1 ≤ N) [NeZero ((l + 3) / b)]
    (hr_pos : 1 ≤ r) (hr_hi : r ≤ l + 3) (β θ : ℝ) (hθ_ge : 1 / 2 ≤ θ) (z : X d l)
    (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) (v_fn : X d l → ℝ) (Wb : ℝ) :
    ∑ i : X d l, F_src b r hN1 β θ z u cfg i * v_fn i ≤
    (4 / (r : ℝ) ^ d) * (if normOk b r hN1 β θ z u cfg then
      |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z r, (v_fn i - Wb)| else 0) +
    (4 / ((l + 3 : ℕ) : ℝ) ^ d) * (if normOk b r hN1 β θ z u cfg then
      |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l 0 (l + 3), (v_fn i - Wb)| else 0) := by
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  by_cases hok : normOk b r hN1 β θ z u cfg
  · rw [if_pos hok, if_pos hok]
    let J := qualSet b r hN1 β u cfg
    let B := box d l z r
    have hB_card : (B.card : ℝ) = (r : ℝ) ^ d := by rw [card_box d l z r hr_hi, Nat.cast_pow]
    have hJB_ge : (r : ℝ) ^ d / 4 ≤ ((J ∩ B).card : ℝ) := by
      have h1 := hok.2.1; rw [hB_card, le_div_iff₀ (pow_pos hr_posR d)] at h1; nlinarith [pow_pos hr_posR d]
    have hJB_pos : (0 : ℝ) < ((J ∩ B).card : ℝ) := by linarith [pow_pos hr_posR d]
    have hJ_ge : (V d l : ℝ) / 4 ≤ (J.card : ℝ) := by
      have h1 := hok.2.2; rw [le_div_iff₀ hV_pos] at h1; nlinarith [hV_pos]
    have hJ_pos : (0 : ℝ) < (J.card : ℝ) := by linarith [hV_pos]
    have hsum_F0 : ∑ i : X d l, F_src b r hN1 β θ z u cfg i = 0 := by
      have hrew : ∀ i : X d l, F_src b r hN1 β θ z u cfg i =
          (if i ∈ J ∩ B then 1 / ((J ∩ B).card : ℝ) else 0) -
          (if i ∈ J then 1 / (J.card : ℝ) else 0) := fun i => by unfold F_src; rw [if_pos hok]
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_filter]
      have hf1 : univ.filter (fun i : X d l => i ∈ J ∩ B) = J ∩ B := by ext i; simp
      have hf2 : univ.filter (fun i : X d l => i ∈ J) = J := by ext i; simp
      rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          mul_one_div_cancel hJB_pos.ne', mul_one_div_cancel hJ_pos.ne', sub_self]
    have hsub_Wb : ∑ i : X d l, F_src b r hN1 β θ z u cfg i * v_fn i =
        (1 / ((J ∩ B).card : ℝ)) * ∑ i ∈ J ∩ B, (v_fn i - Wb) -
        (1 / (J.card : ℝ)) * ∑ i ∈ J, (v_fn i - Wb) := by
      have hshift : ∑ i : X d l, F_src b r hN1 β θ z u cfg i * v_fn i =
          ∑ i : X d l, F_src b r hN1 β θ z u cfg i * (v_fn i - Wb) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_F0, zero_mul, sub_zero]
      rw [hshift]
      have hrew : ∀ i : X d l, F_src b r hN1 β θ z u cfg i * (v_fn i - Wb) =
          (if i ∈ J ∩ B then (1 / ((J ∩ B).card : ℝ)) * (v_fn i - Wb) else 0) -
          (if i ∈ J then (1 / (J.card : ℝ)) * (v_fn i - Wb) else 0) := by
        intro i; unfold F_src; rw [if_pos hok]; split_ifs <;> ring
      have hf1 : univ.filter (fun i : X d l => i ∈ J ∩ B) = J ∩ B := by ext i; simp
      have hf2 : univ.filter (fun i : X d l => i ∈ J) = J := by ext i; simp
      rw [Finset.sum_congr rfl fun i _ => hrew i, Finset.sum_sub_distrib,
          ← Finset.sum_filter, ← Finset.sum_filter, hf1, hf2, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsub_Wb, box_zero_full_eq_univ, Finset.inter_univ]
    have hinvB : 1 / ((J ∩ B).card : ℝ) ≤ 4 / (r : ℝ) ^ d := by
      rw [div_le_div_iff₀ hJB_pos (pow_pos hr_posR d)]; linarith
    have hinvV : 1 / (J.card : ℝ) ≤ 4 / ((l + 3 : ℕ) : ℝ) ^ d := by
      have hV_eq : (V d l : ℝ) = ((l + 3 : ℕ) : ℝ) ^ d := by unfold V; rw [Nat.cast_pow]
      rw [← hV_eq, div_le_div_iff₀ hJ_pos hV_pos]; linarith
    have h1 : (1 / ((J ∩ B).card : ℝ)) * ∑ i ∈ J ∩ B, (v_fn i - Wb) ≤
        (4 / (r : ℝ) ^ d) * |∑ i ∈ J ∩ B, (v_fn i - Wb)| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hinvB (abs_nonneg _))
    have h2 : -((1 / (J.card : ℝ)) * ∑ i ∈ J, (v_fn i - Wb)) ≤
        (4 / ((l + 3 : ℕ) : ℝ) ^ d) * |∑ i ∈ J, (v_fn i - Wb)| := by
      rw [← mul_neg]
      exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hinvV (abs_nonneg _))
    linarith only [h1, h2]
  · rw [if_neg hok, if_neg hok, mul_zero, mul_zero, add_zero]
    have hz : ∑ i : X d l, F_src b r hN1 β θ z u cfg i * v_fn i = 0 :=
      Finset.sum_eq_zero fun i _ => by unfold F_src; rw [if_neg hok, zero_mul]
    rw [hz]

/-- Constant `C_Q21 d β` for Section 15.8 eq (Q21): `E[⟨f_src, v⟩] ≤ C_Q21 d β * r^(2 - d)`. -/
noncomputable def C_Q21 (d : ℕ) (β : ℝ) : ℝ :=
  let K := 2 * (C_T1 d β + C_T2 d β + C_T3 d β)
  K ^ 2 + 2 * K

lemma C_Q21_pos {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) : 0 < C_Q21 d β := by
  unfold C_Q21; dsimp only
  have h1 := C_T1_pos hd hβ
  have h2 := C_T2_nonneg d β
  have h3 := C_T3_nonneg d β
  positivity

open Classical in
/-- Section 15.8 eq (Q21): expected resolvent energy bound
`E[⟨f_src, (1 - (1 - q) P₀)⁻¹ f_src⟩] ≤ C_Q21 d β * r^(2 - d)`. -/
theorem source_energy_Q21 {d l N : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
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
    ∑ ex : Exposure d l N,
      (if hval : isValidExposure d l N ∅ ex then
        expProb d l N p q ∅ ex *
          ∑ i : H0 ex, f_src b r hN1 β p q θ z ex i.1 *
            ((1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ
              (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)) i
       else 0) ≤
    C_Q21 d β * (r : ℝ) ^ (2 - (d : ℝ)) := by
  dsimp only
  let b := b0_coarse d β
  let m := (l + 3) / b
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
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  haveI : NeZero m := ⟨by have := (Nat.le_div_iff_mul_le hb1).mpr hL_200; omega⟩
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
  let v_of (ex : Exposure d l N) (hval : isValidExposure d l N ∅ ex) : H0 ex → ℝ :=
    (1 - (1 - q) • expKernel ex hval p)⁻¹ *ᵥ (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1)
  let v_ext (ex : Exposure d l N) (i : X d l) : ℝ :=
    if hval : isValidExposure d l N ∅ ex then
      if hi : i ∈ expHoles ex 0 then v_of ex hval ⟨i, hi⟩ else 0
    else 0
  let w_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : X d l → ℝ :=
    physTrajBwd (extractExposure d l N ∅ cfg.1 cfg.2) (extractExposure_valid d l N ∅ cfg.1 cfg.2)
      p (v_of _ (extractExposure_valid d l N ∅ cfg.1 cfg.2)) (u.val * K_edge d l)
  let W_u (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l) : TPt d m → ℝ :=
    coarseExt d l N b (by omega) Prod.fst (uDirty hN1 u) (B_empty u) (G_seam d l N β) (w_u u) cfg
  let E_energy : ℝ := ∑ ex : Exposure d l N,
    if hval : isValidExposure d l N ∅ ex then
      expProb d l N p q ∅ ex * dotProduct (fun j : H0 ex => f_src b r hN1 β p q θ z ex j.1) (v_of ex hval)
    else 0
  have htower : E_energy = (1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
      jointWeight d l N p q cfg *
        ∑ i : X d l, F_src b r hN1 β θ z u cfg i * v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i := by
    have hL : E_energy = ∑ ex : Exposure d l N, expProb d l N p q ∅ ex *
        ∑ i : X d l, f_src b r hN1 β p q θ z ex i * v_ext ex i := by
      apply Finset.sum_congr rfl; intro ex _
      by_cases hv : isValidExposure d l N ∅ ex
      · rw [dif_pos hv]; congr 1
        dsimp only [dotProduct]
        symm
        trans ∑ i ∈ expHoles ex 0, f_src b r hN1 β p q θ z ex i * v_ext ex i
        · symm; apply Finset.sum_subset (subset_univ _); intro i _ hi
          dsimp only [v_ext]; rw [dif_pos hv, dif_neg hi, mul_zero]
        · rw [← Finset.sum_attach (expHoles ex 0)]
          refine Finset.sum_bij (fun x _ => x) (fun _ _ => mem_univ _) (fun _ _ _ _ h => h)
            (fun x _ => ⟨x, mem_attach _ _, rfl⟩) (fun x _ => ?_)
          dsimp only [v_ext]; rw [dif_pos hv, dif_pos x.2]
      · rw [dif_neg hv]
        have hz : ∑ i : X d l, f_src b r hN1 β p q θ z ex i * v_ext ex i = 0 :=
          Finset.sum_eq_zero fun i _ => by dsimp only [v_ext]; rw [dif_neg hv, mul_zero]
        rw [hz, mul_zero]
    rw [hL]
    exact sum_f_src_mul_eq b r hN1 hp0 hp1 hq0.le (by linarith) z v_ext
  have hB_bd := region_energy_bound_Q21 hd hβ hL hr_lo le_rfl hr_hi hN z z
  have hU_bd := region_energy_bound_Q21 hd hβ hL hr_lo hr_hi le_rfl hN z 0
  dsimp only at hB_bd hU_bd
  have hquad : E_energy ≤
      2 * (C_T1 d β + C_T2 d β + C_T3 d β) * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) *
        (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) := by
    have hsum_le : E_energy ≤
        (4 / (r : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg * (if normOk b r hN1 β θ z u cfg then
            |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z r,
              (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))| else 0)) +
        (4 / ((l + 3 : ℕ) : ℝ) ^ d) * ((1 / (N : ℝ)) * ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg * (if normOk b r hN1 β θ z u cfg then
            |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l 0 (l + 3),
              (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))| else 0)) := by
      rw [htower]
      have hle := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin N))) =>
        Finset.sum_le_sum fun cfg (_ : cfg ∈ (univ : Finset (SwitchCfg d l N × SoftCfg d l))) =>
          mul_le_mul_of_nonneg_left
            (source_cancel_Wbar (b := b) (r := r) hN1 (by omega) hr_hi β θ hθ_ge z u cfg
              (v_ext (extractExposure d l N ∅ cfg.1 cfg.2)) (coarseMean d m (W_u u cfg)))
            (hw_nn cfg)
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1 / (N : ℝ) by positivity)
      refine hmul.trans (le_of_eq ?_)
      have hrew_in : ∀ (u : Fin N) (cfg : SwitchCfg d l N × SoftCfg d l),
          jointWeight d l N p q cfg *
            ((4 / (r : ℝ) ^ d) * (if normOk b r hN1 β θ z u cfg then
                |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z r,
                  (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))| else 0) +
             (4 / ((l + 3 : ℕ) : ℝ) ^ d) * (if normOk b r hN1 β θ z u cfg then
                |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l 0 (l + 3),
                  (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))| else 0)) =
          (4 / (r : ℝ) ^ d) * (jointWeight d l N p q cfg * (if normOk b r hN1 β θ z u cfg then
                |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z r,
                  (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))| else 0)) +
          (4 / ((l + 3 : ℕ) : ℝ) ^ d) * (jointWeight d l N p q cfg * (if normOk b r hN1 β θ z u cfg then
                |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l 0 (l + 3),
                  (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))| else 0)) :=
        fun _ _ => by ring
      rw [show (∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
          jointWeight d l N p q cfg *
            ((4 / (r : ℝ) ^ d) * (if normOk b r hN1 β θ z u cfg then
                |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z r,
                  (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))| else 0) +
             (4 / ((l + 3 : ℕ) : ℝ) ^ d) * (if normOk b r hN1 β θ z u cfg then
                |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l 0 (l + 3),
                  (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))| else 0))) =
          ∑ u : Fin N, ∑ cfg : SwitchCfg d l N × SoftCfg d l,
            ((4 / (r : ℝ) ^ d) * (jointWeight d l N p q cfg * (if normOk b r hN1 β θ z u cfg then
                  |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l z r,
                    (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))| else 0)) +
             (4 / ((l + 3 : ℕ) : ℝ) ^ d) * (jointWeight d l N p q cfg * (if normOk b r hN1 β θ z u cfg then
                  |∑ i ∈ qualSet b r hN1 β u cfg ∩ box d l 0 (l + 3),
                    (v_ext (extractExposure d l N ∅ cfg.1 cfg.2) i - coarseMean d m (W_u u cfg))| else 0))) from
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun cfg _ => hrew_in u cfg]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
      ring
    have h2eq : (C_T1 d β + C_T2 d β + C_T3 d β) * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) *
          (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) +
        (C_T1 d β + C_T2 d β + C_T3 d β) * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) *
          (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) =
        2 * (C_T1 d β + C_T2 d β + C_T3 d β) * (r : ℝ) ^ ((2 - (d : ℝ)) / 2) *
          (Real.sqrt E_energy + (r : ℝ) ^ ((2 - (d : ℝ)) / 2)) := by ring
    linarith only [hsum_le, hB_bd, hU_bd, h2eq]
  have hE_nn : 0 ≤ E_energy := Finset.sum_nonneg fun ex _ => by
    by_cases hv : isValidExposure d l N ∅ ex
    · rw [dif_pos hv]
      have hep_nn : 0 ≤ expProb d l N p q ∅ ex :=
        Finset.sum_nonneg fun cfg _ => by split_ifs; exact hw_nn cfg; exact le_rfl
      exact mul_nonneg hep_nn (resolvent_dot_nonneg ex hv hp0 hp1 hq0 (by linarith) _)
    · rw [dif_neg hv]
  set K : ℝ := 2 * (C_T1 d β + C_T2 d β + C_T3 d β)
  set R_half : ℝ := (r : ℝ) ^ ((2 - (d : ℝ)) / 2)
  have hR_sq : R_half ^ 2 = (r : ℝ) ^ (2 - (d : ℝ)) := by
    dsimp only [R_half]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; congr 1; ring
  have hamgm : K * R_half * Real.sqrt E_energy ≤ E_energy / 2 + (K ^ 2 / 2) * R_half ^ 2 := by
    have hsq := sq_nonneg (K * R_half - Real.sqrt E_energy)
    rw [sub_sq, Real.sq_sqrt hE_nn, mul_pow] at hsq
    linarith
  have hclose : E_energy ≤ (K ^ 2 + 2 * K) * R_half ^ 2 := by
    have h1 : E_energy ≤ K * R_half * Real.sqrt E_energy + K * R_half ^ 2 := by
      linarith only [hquad]
    linarith only [h1, hamgm]
  rw [hR_sq] at hclose
  exact hclose

end SourceEnergyQ21

end Conjectures.EdgePublic.TothArcDiscrepancyRate.ArcDiscrepancyEnergy
