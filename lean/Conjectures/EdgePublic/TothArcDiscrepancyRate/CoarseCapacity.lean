import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
import Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
import Conjectures.EdgePublic.TothArcDiscrepancyRate.HoleDetour
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNash
import Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
import Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseCapacity

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDirtyTail
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseGeometry
open Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseDetours

/-!
# Fine Detour Load (Q8), Flow-Energy (Q9), Coarse-Mean Tail (Q10), and Multi-Source Capacity (Q11-Q12)

Pure Mathlib (finite sums only, no MeasureTheory):
1. Detour load stretched-exponential tail `detour_load_tail_Q8`, uniform moments `detour_load_moment_bound`,
   and flow-energy inequality `coarse_flow_energy_Q9`.
2. Coarse-mean tail bound `coarse_mean_tail_Q10`.
3. Multi-source capacity random variable `K_Q` with uniform moments and capacity/density bounds
   `K_Q_moment_bound_Q11`, `multiSource_weighted_energy_Q11`, `coarse_density_bound_Q12`, `multiSource_capacity_Q11_Q12`.
-/

/-! ## Section 1: Detour Load Tail (Q8), Uniform Moments, and Flow-Energy Inequality (Q9) -/

def L_coeff (d b : ℕ) : ℝ := (d : ℝ) ^ 2 * (30 * (b : ℝ)) ^ d
noncomputable def ξ_8 (d : ℕ) : ℝ := γ_7 d / (2 * (d : ℝ))
noncomputable def c_8 (d b : ℕ) : ℝ :=
  (c_7 d / (2 * (4 : ℝ) ^ (γ_7 d))) * (L_coeff d b) ^ (-ξ_8 d)
noncomputable def C_8 (d : ℕ) : ℝ :=
  max (Real.exp (c_7 d / 2)) (C_7 d * (1 + (18 : ℝ) ^ d * dyadicExpConst d (c_7 d) (γ_7 d)))

lemma L_coeff_pos {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) : 0 < L_coeff d b := by unfold L_coeff; positivity
lemma ξ_8_pos {d : ℕ} (hd : 1 ≤ d) : 0 < ξ_8 d := div_pos (γ_7_pos d) (by positivity)
lemma c_8_pos {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) : 0 < c_8 d b := by
  unfold c_8
  have h1 := c_7_pos d
  have h2 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (γ_7 d)
  have h3 := Real.rpow_pos_of_pos (L_coeff_pos hd hb) (-ξ_8 d)
  positivity
lemma C_8_pos (d : ℕ) : 0 < C_8 d := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)

open Classical in
theorem detour_load_tail_Q8 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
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
    (e : TPt d ((l + 3) / b) × Fin d) (s : ℝ) (hs : 0 ≤ s) :
    have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
    ∑ ω ∈ univ.filter (fun ω : Ω => goodGeom d l N b cfg u B_u G ω ∧
        s < (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ)), w ω ≤
      C_8 d * Real.exp (-c_8 d b * s ^ (ξ_8 d)) := by
  intro hbM
  let m := (l + 3) / b
  let gG := goodGeom d l N b cfg u B_u G
  let cL := coarseLoad d l N b hd hbM hL cfg u B_u G
  let rad := radiusR d l N b cfg u B_u G
  let fL := fineEdgeLoad d l N b hd hbM hL cfg u B_u G
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hb1 : 1 ≤ b := by omega
  have hLb : b ≤ l + 3 := by omega
  have hLc_pos : 0 < L_coeff d b := L_coeff_pos (by omega) hb1
  have hξ_pos : 0 < ξ_8 d := ξ_8_pos (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let s_thr : ℝ := L_coeff d b * (4 : ℝ) ^ (2 * d)
  by_cases hsmall_s : s < s_thr
  · have h1 : ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ s < (cL ω e : ℝ)), w ω ≤ 1 := by
      rw [← hw_sum]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hw_nn ω)
    have hspow : s ^ (ξ_8 d) ≤ s_thr ^ (ξ_8 d) := Real.rpow_le_rpow hs (le_of_lt hsmall_s) (le_of_lt hξ_pos)
    have hcancel : c_8 d b * s_thr ^ (ξ_8 d) = c_7 d / 2 := by
      dsimp only [c_8, s_thr]
      rw [Real.mul_rpow (le_of_lt hLc_pos) (by positivity), ← Real.rpow_natCast (4 : ℝ) (2 * d),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show ((2 * d : ℕ) : ℝ) * ξ_8 d = γ_7 d by unfold ξ_8; push_cast; field_simp [ne_of_gt hd_pos],
        mul_assoc, ← mul_assoc ((L_coeff d b) ^ (-ξ_8 d)), ← Real.rpow_add hLc_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have h4pos : (4 : ℝ) ^ (γ_7 d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
      field_simp [h4pos]
    have h2 : 1 ≤ Real.exp (c_7 d / 2) * Real.exp (-c_8 d b * s ^ (ξ_8 d)) := by
      rw [← Real.exp_add]
      have hmul := mul_le_mul_of_nonneg_left hspow (le_of_lt (c_8_pos (d := d) (b := b) (by omega) hb1))
      exact Real.one_le_exp (by linarith)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _))))
  · push Not at hsmall_s
    let r : ℕ := Nat.floor ((s / L_coeff d b) ^ ((1 : ℝ) / (2 * (d : ℝ))))
    have hr4 : 4 ≤ r := Nat.le_floor (by
      have hle : (4 : ℝ) ^ (2 * d) ≤ s / L_coeff d b := (le_div_iff₀ hLc_pos).mpr (by
        dsimp only [s_thr] at hsmall_s; linarith [mul_comm (L_coeff d b) ((4 : ℝ) ^ (2 * d))])
      have hp := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)))
      rw [← Real.rpow_natCast (4 : ℝ) (2 * d), ← Real.rpow_mul (by norm_num),
        show ((2 * d : ℕ) : ℝ) * (1 / (2 * (d : ℝ))) = 1 by push_cast; field_simp [ne_of_gt hd_pos], Real.rpow_one] at hp
      exact hp)
    have hr_pow_le : L_coeff d b * (r : ℝ) ^ (2 * d) ≤ s := by
      have hfl : (r : ℝ) ≤ (s / L_coeff d b) ^ ((1 : ℝ) / (2 * (d : ℝ))) := Nat.floor_le (Real.rpow_nonneg (div_nonneg hs (le_of_lt hLc_pos)) _)
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg r) hfl (2 * d)
      rw [← Real.rpow_natCast ((s / L_coeff d b) ^ ((1 : ℝ) / (2 * (d : ℝ)))) (2 * d),
        ← Real.rpow_mul (div_nonneg hs (le_of_lt hLc_pos)),
        show (1 : ℝ) / (2 * (d : ℝ)) * ((2 * d : ℕ) : ℝ) = 1 by push_cast; field_simp [ne_of_gt hd_pos], Real.rpow_one] at hp
      have hle' := (le_div_iff₀ hLc_pos).mp hp
      linarith [mul_comm (L_coeff d b) ((r : ℝ) ^ (2 * d))]
    have hr_ge_half : (1 / 2 : ℝ) * (s / L_coeff d b) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ (r : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((s / L_coeff d b) ^ ((1 : ℝ) / (2 * (d : ℝ))))
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      linarith
    have hdet : ∀ ω : Ω, gG ω → s < (cL ω e : ℝ) →
        ((r : ℝ) / 2 < (rad ω e.1 : ℝ)) ∨
        ∃ k ∈ range (Nat.log 2 m + 1), ∃ u' : TPt d m,
          torusDist d m e.1 u' ≤ 4 * (r * 2 ^ k) ∧ ((r : ℝ) / 2 * (2 : ℝ) ^ k < (rad ω u' : ℝ)) := by
      intro ω hgood hgt
      by_contra hnone; push Not at hnone
      obtain ⟨hself, hfar⟩ := hnone
      have hR_self : rad ω e.1 + 2 ≤ r := by
        have h1 : (rad ω e.1 : ℝ) ≤ (r : ℝ) / 2 := hself
        have h2 : 2 * rad ω e.1 ≤ r := by exact_mod_cast (by linarith : (2 * rad ω e.1 : ℝ) ≤ (r : ℝ))
        omega
      have hsp := fineDetourPath_spec hd hbM hL hgood e
      let E := pathFineEdges d l (by omega) (fineDetourPath d l N b hd hbM hL cfg u B_u G ω e)
      have hE_near : ∀ a ∈ E, torusDist d m e.1 (blockOf d l b a.1) ≤ r := fun a ha => by
        have hm := pathFineEdges_mem_spec (by omega) hsp.2.2.2.2.2 ha
        exact le_trans (hsp.2.2.2.2.1 a.1 hm.1) hR_self
      have hE_card : E.card ≤ d * (2 * b) ^ d * (3 * r) ^ d := by
        let Bblk := univ.filter (fun z : TPt d m => torusDist d m z e.1 ≤ r)
        have hsub : E ⊆ (Bblk.biUnion (fineBlock d l b)) ×ˢ (univ : Finset (Fin d)) := fun a ha =>
          mem_product.mpr ⟨mem_biUnion.mpr ⟨blockOf d l b a.1,
            mem_filter.mpr ⟨mem_univ _, by rw [torusDist_comm]; exact hE_near a ha⟩,
            mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, mem_univ _⟩
        calc E.card ≤ ((Bblk.biUnion (fineBlock d l b)) ×ˢ (univ : Finset (Fin d))).card := card_le_card hsub
          _ = (Bblk.biUnion (fineBlock d l b)).card * d := by rw [card_product, card_univ, Fintype.card_fin]
          _ ≤ (∑ z ∈ Bblk, (fineBlock d l b z).card) * d := Nat.mul_le_mul_right d card_biUnion_le
          _ ≤ (∑ _z ∈ Bblk, (2 * b) ^ d) * d := Nat.mul_le_mul_right d (sum_le_sum (fun z _ => (fineBlock_card_bounds hb1 hLb z).2))
          _ = d * (2 * b) ^ d * Bblk.card := by rw [sum_const, smul_eq_mul]; ring
          _ ≤ d * (2 * b) ^ d * (3 * r) ^ d := Nat.mul_le_mul_left _ ((card_torusBall_le d m e.1 r).trans (Nat.pow_le_pow_left (by omega) d))
      have hload_le : ∀ a ∈ E, fL ω a ≤ d * (5 * r) ^ d := fun a ha => by
        let B2 := univ.filter (fun u' : TPt d m => torusDist d m u' e.1 ≤ 2 * r)
        have hsub : univ.filter (fun e' : TPt d m × Fin d =>
            a ∈ pathFineEdges d l (by omega) (fineDetourPath d l N b hd hbM hL cfg u B_u G ω e')) ⊆
            B2 ×ˢ (univ : Finset (Fin d)) := fun e' he' => by
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
          by_contra hfar_e'; push Not at hfar_e'
          rw [torusDist_comm] at hfar_e'
          have hsp' := fineDetourPath_spec hd hbM hL hgood e'
          have hm' := pathFineEdges_mem_spec (by omega) hsp'.2.2.2.2.2 (mem_filter.mp he').2
          have hdist_u' := hsp'.2.2.2.2.1 a.1 hm'.1
          have htri := torusDist_triangle d m e.1 (blockOf d l b a.1) e'.1
          rw [torusDist_comm d m (blockOf d l b a.1) e'.1] at htri
          have hdist_a := hE_near a ha
          have hD_le : torusDist d m e.1 e'.1 ≤ m := by
            unfold torusDist; rw [Finset.sup_le_iff]; intro i _
            unfold zmodDist; exact le_trans (min_le_left _ _) (le_of_lt (ZMod.val_lt _))
          let k := Nat.log 2 (torusDist d m e.1 e'.1 / (2 * r))
          have hq_pos : 1 ≤ torusDist d m e.1 e'.1 / (2 * r) := Nat.div_pos (by omega) (by omega)
          have hk_lo : 2 * r * 2 ^ k ≤ torusDist d m e.1 e'.1 :=
            (Nat.mul_le_mul_left (2 * r) (Nat.pow_log_le_self 2 (by omega))).trans (Nat.mul_div_le _ _)
          have hk_hi : torusDist d m e.1 e'.1 < 2 * r * 2 ^ (k + 1) := by
            have h1 : torusDist d m e.1 e'.1 / (2 * r) < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
            have h2 := Nat.lt_div_mul_add (a := torusDist d m e.1 e'.1) (b := 2 * r) (by omega)
            have h3 := Nat.mul_le_mul_left (2 * r) (show torusDist d m e.1 e'.1 / (2 * r) + 1 ≤ 2 ^ (k + 1) by omega)
            nlinarith
          have hk_lt : k < Nat.log 2 m + 1 := by
            by_contra hge
            have h1 : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
            have h3 : 2 ^ k ≤ 2 * r * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
            have hle_m : 2 * r * 2 ^ k ≤ m := hk_lo.trans hD_le
            omega
          have hmul4 : 2 * r * 2 ^ (k + 1) = 4 * (r * 2 ^ k) := by rw [pow_succ]; ring
          have h4rk : torusDist d m e.1 e'.1 ≤ 4 * (r * 2 ^ k) := by omega
          have hR_ub := hfar k (mem_range.mpr hk_lt) e'.1 h4rk
          have hR_ubN : 2 * rad ω e'.1 ≤ r * 2 ^ k := by
            have h2 : (2 * rad ω e'.1 : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ k := by linarith
            exact_mod_cast h2
          dsimp only [rad] at hR_ubN
          change torusDist d m e'.1 (blockOf d l b a.1) ≤ radiusR d l N b cfg u B_u G ω e'.1 + 2 at hdist_u'
          have h2pow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hrk4 : 4 ≤ r * 2 ^ k := by nlinarith
          have hr_le : r ≤ r * 2 ^ k := Nat.le_mul_of_pos_right r h2pow
          have h2r : 2 * r * 2 ^ k = 2 * (r * 2 ^ k) := by ring
          omega
        calc fL ω a ≤ (B2 ×ˢ (univ : Finset (Fin d))).card := card_le_card hsub
          _ = B2.card * d := by rw [card_product, card_univ, Fintype.card_fin]
          _ ≤ (2 * (2 * r) + 1) ^ d * d := Nat.mul_le_mul_right d (card_torusBall_le d m e.1 (2 * r))
          _ ≤ d * (5 * r) ^ d := by rw [mul_comm]; exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega) d)
      have htot : cL ω e ≤ d ^ 2 * (30 * b) ^ d * r ^ (2 * d) := by
        have hgood' : goodGeom d l N b cfg u B_u G ω := hgood
        dsimp only [cL]; unfold coarseLoad; simp only [hgood', ↓reduceIte]
        calc ∑ a ∈ E, fL ω a ≤ ∑ _a ∈ E, (d * (5 * r) ^ d) := sum_le_sum hload_le
          _ = E.card * (d * (5 * r) ^ d) := by rw [sum_const, smul_eq_mul]
          _ ≤ (d * (2 * b) ^ d * (3 * r) ^ d) * (d * (5 * r) ^ d) := Nat.mul_le_mul_right _ hE_card
          _ = d ^ 2 * (30 * b) ^ d * r ^ (2 * d) := by
              rw [show 30 * b = 2 * b * 3 * 5 by ring, show 2 * d = d + d by omega, pow_add, pow_two]
              simp only [Nat.mul_pow]; ring
      have htotR : (cL ω e : ℝ) ≤ L_coeff d b * (r : ℝ) ^ (2 * d) := by
        unfold L_coeff; exact_mod_cast htot
      linarith
    let K := Nat.log 2 m + 1
    let Bk : ℕ → Finset (TPt d m) := fun k => univ.filter (fun u' : TPt d m => torusDist d m e.1 u' ≤ 4 * (r * 2 ^ k))
    have hunion : ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ s < (cL ω e : ℝ)), w ω ≤
        (∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ (r : ℝ) / 2 < (rad ω e.1 : ℝ)), w ω) +
        ∑ k ∈ range K, ∑ u' ∈ Bk k,
          ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ (r : ℝ) / 2 * (2 : ℝ) ^ k < (rad ω u' : ℝ)), w ω := by
      rw [sum_filter]
      have hpt : ∀ ω : Ω,
          (if gG ω ∧ s < (cL ω e : ℝ) then w ω else 0) ≤
          (if gG ω ∧ (r : ℝ) / 2 < (rad ω e.1 : ℝ) then w ω else 0) +
          ∑ k ∈ range K, ∑ u' ∈ Bk k,
            if gG ω ∧ (r : ℝ) / 2 * (2 : ℝ) ^ k < (rad ω u' : ℝ) then w ω else 0 := by
        intro ω
        have hnn0 : 0 ≤ if gG ω ∧ (r : ℝ) / 2 < (rad ω e.1 : ℝ) then w ω else 0 := by
          split_ifs <;> linarith [hw_nn ω]
        have hnn1 : ∀ k ∈ range K, 0 ≤ ∑ u' ∈ Bk k,
            if gG ω ∧ (r : ℝ) / 2 * (2 : ℝ) ^ k < (rad ω u' : ℝ) then w ω else 0 :=
          fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> linarith [hw_nn ω])
        by_cases hω : gG ω ∧ s < (cL ω e : ℝ)
        · have hL : (if gG ω ∧ s < (cL ω e : ℝ) then w ω else 0) = w ω := by split_ifs; rfl
          rw [hL]
          rcases hdet ω hω.1 hω.2 with hself | ⟨k, hkK, u', hu'd, hu'R⟩
          · have hR0 : (if gG ω ∧ (r : ℝ) / 2 < (rad ω e.1 : ℝ) then w ω else 0) = w ω := by
              split_ifs with h; rfl; exact absurd ⟨hω.1, hself⟩ h
            rw [hR0]; linarith [sum_nonneg hnn1]
          · have hnn2 : ∀ v ∈ Bk k, 0 ≤ if gG ω ∧ (r : ℝ) / 2 * (2 : ℝ) ^ k < (rad ω v : ℝ) then w ω else 0 :=
              fun _ _ => by split_ifs <;> linarith [hw_nn ω]
            have h1 : w ω ≤ ∑ v ∈ Bk k, if gG ω ∧ (r : ℝ) / 2 * (2 : ℝ) ^ k < (rad ω v : ℝ) then w ω else 0 := by
              have heq : w ω = if gG ω ∧ (r : ℝ) / 2 * (2 : ℝ) ^ k < (rad ω u' : ℝ) then w ω else 0 := by
                split_ifs with h; rfl; exact absurd ⟨hω.1, hu'R⟩ h
              exact heq.trans_le (single_le_sum hnn2 (show u' ∈ Bk k from mem_filter.mpr ⟨mem_univ _, hu'd⟩))
            linarith [h1.trans (single_le_sum hnn1 hkK)]
        · have hL : (if gG ω ∧ s < (cL ω e : ℝ) then w ω else 0) = 0 := by split_ifs; rfl
          rw [hL]; linarith [sum_nonneg hnn1]
      calc _ ≤ ∑ ω : Ω, ((if gG ω ∧ (r : ℝ) / 2 < (rad ω e.1 : ℝ) then w ω else 0) +
              ∑ k ∈ range K, ∑ u' ∈ Bk k, if gG ω ∧ (r : ℝ) / 2 * (2 : ℝ) ^ k < (rad ω u' : ℝ) then w ω else 0) :=
            sum_le_sum (fun ω _ => hpt ω)
        _ = _ := by
            rw [sum_add_distrib, ← sum_filter, sum_comm]; congr 1
            refine sum_congr rfl (fun _ _ => ?_); rw [sum_comm]
            exact sum_congr rfl (fun _ _ => (sum_filter _ _).symm)
    have hself_bd : ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ (r : ℝ) / 2 < (rad ω e.1 : ℝ)), w ω ≤
        C_7 d * Real.exp (-(c_7 d / 2) * ((r : ℝ) / 2) ^ (γ_7 d)) := by
      have hq := radius_tail_Q7 hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum cfg hcfg_marg G u B_u hsparse_B e.1 ((r : ℝ) / 2) (by positivity)
      exact hq.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have := Real.rpow_nonneg (show 0 ≤ (r : ℝ) / 2 by positivity) (γ_7 d); nlinarith [c_7_pos d])) (le_of_lt (C_7_pos d)))
    have hfar_bd : ∑ k ∈ range K, ∑ u' ∈ Bk k,
          ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ (r : ℝ) / 2 * (2 : ℝ) ^ k < (rad ω u' : ℝ)), w ω ≤
        C_7 d * (18 : ℝ) ^ d * dyadicExpConst d (c_7 d) (γ_7 d) * Real.exp (-(c_7 d / 2) * ((r : ℝ) / 2) ^ (γ_7 d)) := by
      have hterm : ∀ k ∈ range K,
          ∑ u' ∈ Bk k, ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ (r : ℝ) / 2 * (2 : ℝ) ^ k < (rad ω u' : ℝ)), w ω ≤
          C_7 d * (18 : ℝ) ^ d * (((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ d * Real.exp (-c_7 d * ((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ (γ_7 d))) := by
        intro k _
        have hcard : (Bk k).card ≤ (9 * (r * 2 ^ k)) ^ d := by
          have heq : Bk k = univ.filter (fun u' : TPt d m => torusDist d m u' e.1 ≤ 4 * (r * 2 ^ k)) := by
            ext u'; simp [Bk, torusDist_comm]
          rw [heq]
          have h1 : 1 ≤ r * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
          exact (card_torusBall_le d m e.1 (4 * (r * 2 ^ k))).trans (Nat.pow_le_pow_left (by omega) d)
        calc _ ≤ ∑ _u' ∈ Bk k, (C_7 d * Real.exp (-c_7 d * ((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ (γ_7 d))) :=
              sum_le_sum (fun u' _ => radius_tail_Q7 hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum
                cfg hcfg_marg G u B_u hsparse_B u' ((r : ℝ) / 2 * (2 : ℝ) ^ k) (by positivity))
          _ = ((Bk k).card : ℝ) * (C_7 d * Real.exp (-c_7 d * ((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ (γ_7 d))) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (((9 * (r * 2 ^ k)) ^ d : ℕ) : ℝ) * (C_7 d * Real.exp (-c_7 d * ((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ (γ_7 d))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (le_of_lt (C_7_pos d)) (le_of_lt (Real.exp_pos _)))
          _ = C_7 d * (18 : ℝ) ^ d * (((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ d * Real.exp (-c_7 d * ((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ (γ_7 d))) := by
              push_cast; rw [show (9 : ℝ) * ((r : ℝ) * (2 : ℝ) ^ k) = 18 * ((r : ℝ) / 2 * (2 : ℝ) ^ k) by ring, mul_pow]; ring
      have hr2_1 : (1 : ℝ) ≤ (r : ℝ) / 2 := by
        have hr4R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
        linarith
      calc _ ≤ ∑ k ∈ range K, C_7 d * (18 : ℝ) ^ d * (((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ d * Real.exp (-c_7 d * ((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ (γ_7 d))) :=
            sum_le_sum hterm
        _ = C_7 d * (18 : ℝ) ^ d * ∑ k ∈ range K, ((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ d * Real.exp (-c_7 d * ((r : ℝ) / 2 * (2 : ℝ) ^ k) ^ (γ_7 d)) :=
            (mul_sum _ _ _).symm
        _ ≤ C_7 d * (18 : ℝ) ^ d * (dyadicExpConst d (c_7 d) (γ_7 d) * Real.exp (-(c_7 d / 2) * ((r : ℝ) / 2) ^ (γ_7 d))) :=
            mul_le_mul_of_nonneg_left (stretched_exp_dyadic_sum d (c_7_pos d) (γ_7_pos d) hr2_1 K) (by have := C_7_pos d; positivity)
        _ = _ := by ring
    have hexp_cmp : Real.exp (-(c_7 d / 2) * ((r : ℝ) / 2) ^ (γ_7 d)) ≤ Real.exp (-c_8 d b * s ^ (ξ_8 d)) := by
      apply Real.exp_le_exp.mpr
      have hlb : (1 / 4 : ℝ) * (s / L_coeff d b) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ (r : ℝ) / 2 := by linarith
      have hp := Real.rpow_le_rpow (by positivity) hlb (le_of_lt (γ_7_pos d))
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (div_nonneg hs (le_of_lt hLc_pos)) _),
        ← Real.rpow_mul (div_nonneg hs (le_of_lt hLc_pos)),
        show (1 : ℝ) / (2 * (d : ℝ)) * γ_7 d = ξ_8 d by unfold ξ_8; ring,
        Real.div_rpow hs (le_of_lt hLc_pos), one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
        div_eq_mul_inv (s ^ (ξ_8 d)), ← Real.rpow_neg (le_of_lt hLc_pos)] at hp
      have heq : c_8 d b * s ^ (ξ_8 d) = (c_7 d / 2) * (((4 : ℝ) ^ (γ_7 d))⁻¹ * (s ^ (ξ_8 d) * (L_coeff d b) ^ (-ξ_8 d))) := by
        unfold c_8; ring
      rw [neg_mul, neg_mul, neg_le_neg_iff, heq]
      exact mul_le_mul_of_nonneg_left hp (by linarith [c_7_pos d])
    calc ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ s < (cL ω e : ℝ)), w ω
        ≤ C_7 d * (1 + (18 : ℝ) ^ d * dyadicExpConst d (c_7 d) (γ_7 d)) * Real.exp (-(c_7 d / 2) * ((r : ℝ) / 2) ^ (γ_7 d)) := by
          linarith [hunion, hself_bd, hfar_bd]
      _ ≤ C_7 d * (1 + (18 : ℝ) ^ d * dyadicExpConst d (c_7 d) (γ_7 d)) * Real.exp (-c_8 d b * s ^ (ξ_8 d)) :=
          mul_le_mul_of_nonneg_left hexp_cmp (mul_nonneg (le_of_lt (C_7_pos d)) (by have := dyadicExpConst_pos d (c_7_pos d) (γ_7_pos d); positivity))
      _ ≤ C_8 d * Real.exp (-c_8 d b * s ^ (ξ_8 d)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _))

open Classical in
theorem detour_load_moment_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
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
    (j : ℕ) (e : TPt d ((l + 3) / b) × Fin d) :
    have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
    ∑ ω ∈ univ.filter (goodGeom d l N b cfg u B_u G),
        w ω * (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ) ^ j ≤
      momentConst (C_8 d) (c_8 d b) (ξ_8 d) j := by
  intro hbM
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  exact moment_bound_of_stretched_exp_tail hw_nn hw_sum (fun _ _ => Nat.cast_nonneg _)
    (le_of_lt (C_8_pos d)) (c_8_pos (by omega) (by omega)) (ξ_8_pos (by omega))
    (fun s hs => detour_load_tail_Q8 hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum cfg hcfg_marg G u B_u hsparse_B e s hs) j

open Classical in
theorem coarse_flow_energy_Q9 {Ω : Type*} {d l N b : ℕ} [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (w_u : Ω → X d l → ℝ) {ω : Ω} (hgood : goodGeom d l N b cfg u B_u G ω)
    (J : TPt d ((l + 3) / b) × Fin d → ℝ) :
    let m := (l + 3) / b
    let W := coarseExt d l N b (by omega) cfg u B_u G w_u ω
    (∑ z : TPt d m, divTorus d m J z * W z) ^ 2 ≤
      fineHoleDirichlet d l (B_u ω) (w_u ω) *
        ∑ e : TPt d m × Fin d, (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ) * (J e) ^ 2 := by
  dsimp only
  let m := (l + 3) / b
  let W := coarseExt d l N b (by omega) cfg u B_u G w_u ω
  let E_of : TPt d m × Fin d → Finset (X d l × Fin d) := fun e =>
    pathFineEdges d l (by omega) (fineDetourPath d l N b hd hbM hL cfg u B_u G ω e)
  let gw : X d l × Fin d → ℝ := fun a =>
    if a.1 ∉ B_u ω ∧ a.1 + eVecT d (l + 3) a.2 ∉ B_u ω then |w_u ω a.1 - w_u ω (a.1 + eVecT d (l + 3) a.2)| else 0
  have hsbp : ∑ z : TPt d m, divTorus d m J z * W z =
      ∑ e : TPt d m × Fin d, J e * (W e.1 - W (e.1 + eVecT d m e.2)) := by
    unfold divTorus; simp_rw [sum_mul, sub_mul, sum_sub_distrib]; rw [sum_comm]; conv_lhs => arg 2; rw [sum_comm]
    rw [Fintype.sum_prod_type_right, ← sum_sub_distrib]; apply sum_congr rfl; intro j _
    have hshift : ∑ z : TPt d m, J (z - eVecT d m j, j) * W z = ∑ z : TPt d m, J (z, j) * W (z + eVecT d m j) :=
      Fintype.sum_equiv (Equiv.subRight (eVecT d m j)) _ _ (fun z => by simp [Equiv.subRight_apply])
    rw [hshift, ← sum_sub_distrib]; exact sum_congr rfl (fun z _ => by ring)
  have hstep1 : |∑ z : TPt d m, divTorus d m J z * W z| ≤
      ∑ a : X d l × Fin d, gw a * ∑ e ∈ univ.filter (fun e : TPt d m × Fin d => a ∈ E_of e), |J e| := by
    rw [hsbp]
    have hdiff : ∀ e : TPt d m × Fin d, |W e.1 - W (e.1 + eVecT d m e.2)| ≤ ∑ a ∈ E_of e, gw a := fun e => by
      have hsp := fineDetourPath_spec hd hbM hL hgood e
      have hW1 : W e.1 = w_u ω (cleanBlockRep d l b (B_u ω) (coarseReroute d m (by omega) (dirtySet d l N b (cfg ω) u (B_u ω)) e.1)) := by
        dsimp only [W, coarseExt]; simp only [hgood, ↓reduceIte]; rfl
      have hW2 : W (e.1 + eVecT d m e.2) = w_u ω (cleanBlockRep d l b (B_u ω) (coarseReroute d m (by omega) (dirtySet d l N b (cfg ω) u (B_u ω)) (e.1 + eVecT d m e.2))) := by
        dsimp only [W, coarseExt]; simp only [hgood, ↓reduceIte]; rfl
      rw [hW1, hW2]
      calc _ ≤ ∑ a ∈ E_of e, |w_u ω a.1 - w_u ω (a.1 + eVecT d (l + 3) a.2)| :=
            abs_sub_le_sum_pathFineEdges (by omega) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.2.2 (w_u ω)
        _ = ∑ a ∈ E_of e, gw a := sum_congr rfl (fun a ha => by
            have hm := pathFineEdges_mem_spec (by omega) hsp.2.2.2.2.2 ha
            simp [gw, hsp.2.2.2.1 _ hm.1, hsp.2.2.2.1 _ hm.2])
    calc |∑ e : TPt d m × Fin d, J e * (W e.1 - W (e.1 + eVecT d m e.2))|
        ≤ ∑ e : TPt d m × Fin d, |J e| * |W e.1 - W (e.1 + eVecT d m e.2)| :=
          (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun _ _ => abs_mul _ _))
      _ ≤ ∑ e : TPt d m × Fin d, |J e| * ∑ a ∈ E_of e, gw a :=
          sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hdiff e) (abs_nonneg _))
      _ = ∑ e : TPt d m × Fin d, ∑ a : X d l × Fin d, if a ∈ E_of e then |J e| * gw a else 0 :=
          sum_congr rfl (fun e _ => by rw [mul_sum, ← sum_filter]; congr 1; ext a; simp)
      _ = ∑ a : X d l × Fin d, ∑ e : TPt d m × Fin d, if a ∈ E_of e then gw a * |J e| else 0 := by
          rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by split_ifs <;> ring))
      _ = ∑ a : X d l × Fin d, gw a * ∑ e ∈ univ.filter (fun e : TPt d m × Fin d => a ∈ E_of e), |J e| :=
          sum_congr rfl (fun a _ => by rw [mul_sum, ← sum_filter])
  have hcs1 := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset (X d l × Fin d)))
    (f := gw) (g := fun a => ∑ e ∈ univ.filter (fun e : TPt d m × Fin d => a ∈ E_of e), |J e|)
  have hdir_eq : ∑ a : X d l × Fin d, (gw a) ^ 2 = fineHoleDirichlet d l (B_u ω) (w_u ω) := by
    unfold fineHoleDirichlet; rw [Fintype.sum_prod_type]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun j _ => by dsimp only [gw]; split_ifs <;> simp))
  have hload_eq : ∑ a : X d l × Fin d, (∑ e ∈ univ.filter (fun e : TPt d m × Fin d => a ∈ E_of e), |J e|) ^ 2 ≤
      ∑ e : TPt d m × Fin d, (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ) * (J e) ^ 2 := by
    calc _ ≤ ∑ a : X d l × Fin d, (fineEdgeLoad d l N b hd hbM hL cfg u B_u G ω a : ℝ) *
            ∑ e ∈ univ.filter (fun e : TPt d m × Fin d => a ∈ E_of e), (J e) ^ 2 :=
          sum_le_sum (fun a _ => by
            have h := sq_sum_le_card_mul_sum_sq (s := univ.filter (fun e : TPt d m × Fin d => a ∈ E_of e)) (f := fun e => |J e|)
            simpa only [sq_abs, fineEdgeLoad] using h)
      _ = ∑ a : X d l × Fin d, ∑ e : TPt d m × Fin d,
            if a ∈ E_of e then (fineEdgeLoad d l N b hd hbM hL cfg u B_u G ω a : ℝ) * (J e) ^ 2 else 0 :=
          sum_congr rfl (fun a _ => by rw [mul_sum, ← sum_filter])
      _ = ∑ e : TPt d m × Fin d, ∑ a : X d l × Fin d,
            if a ∈ E_of e then (fineEdgeLoad d l N b hd hbM hL cfg u B_u G ω a : ℝ) * (J e) ^ 2 else 0 := sum_comm
      _ = ∑ e : TPt d m × Fin d, (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ) * (J e) ^ 2 :=
          sum_congr rfl (fun e _ => by
            rw [← sum_filter, ← sum_mul]; congr 1
            unfold coarseLoad; simp only [hgood, ↓reduceIte, Nat.cast_sum]
            congr 1; ext a; simp [E_of])
  rw [← sq_abs (∑ z : TPt d m, divTorus d m J z * W z)]
  calc _ ≤ (∑ a : X d l × Fin d, gw a * ∑ e ∈ univ.filter (fun e : TPt d m × Fin d => a ∈ E_of e), |J e|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hstep1 2
    _ ≤ (∑ a : X d l × Fin d, (gw a) ^ 2) * ∑ a : X d l × Fin d, (∑ e ∈ univ.filter (fun e : TPt d m × Fin d => a ∈ E_of e), |J e|) ^ 2 := hcs1
    _ ≤ fineHoleDirichlet d l (B_u ω) (w_u ω) * ∑ e : TPt d m × Fin d, (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ) * (J e) ^ 2 := by
        rw [hdir_eq]; exact mul_le_mul_of_nonneg_left hload_eq (fineHoleDirichlet_nonneg _ _ _ _)

/-! ## Section 2: Coarse-Mean Tail Bound (Q10) -/

noncomputable def coarseMean (d m : ℕ) [NeZero m] (W : TPt d m → ℝ) : ℝ :=
  (1 / (m : ℝ) ^ d) * ∑ z : TPt d m, W z

noncomputable def C_10 (d b K : ℕ) : ℝ :=
  let T0 : ℝ := max ((2 : ℝ) ^ (2 * d)) ((16 * (6 * (b : ℝ)) ^ d) ^ 2)
  max (T0 ^ K) (16 * C_7 d * polyExpConst (c_7 d / (2 : ℝ) ^ (γ_7 d)) (γ_7 d / (2 * (d : ℝ))) K)

lemma C_10_pos (d b K : ℕ) : 0 < C_10 d b K := by
  unfold C_10
  exact lt_of_lt_of_le (pow_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) K) (le_max_left _ _)

open Classical in
theorem coarse_mean_tail_Q10 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d l N b : ℕ} [NeZero ((l + 3) / b)] {β p_eff M0 h q : ℝ}
    (hd : 3 ≤ d) (hβ : 1 ≤ β) (hb : b0_coarse d β ≤ b) (hN : b ≤ N) (hL : 200 * b ≤ l + 3)
    (hM0 : (2 * d : ℝ) ≤ M0) (hp0 : 0 ≤ p_eff) (hp_le : p_eff ≤ p0_coarse d b)
    (hh : 0 < h) (hq : 0 < q)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (cfg : Ω → SwitchCfg d l N)
    (hcfg_marg : ∀ τ : SwitchCfg d l N, ∑ ω ∈ univ.filter (fun ω => cfg ω = τ), w ω = bernWeight d l N (β / (N : ℝ)) τ)
    (G : Ω → Prop) (u : Fin N) (B_u : Ω → Finset (X d l))
    (hsparse_B : ∀ S : Finset (X d l),
      (∀ (x₀ : X d l) (r : ℕ), ((S.filter (fun y => torusDist d (l + 3) x₀ y ≤ r)).card : ℝ) ≤ M0 * (1 + (r : ℝ)) ^ alpha_coarse) →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B_u ω), w ω ≤ p_eff ^ S.card)
    (w_u : Ω → X d l → ℝ) (hw_rng : ∀ ω x, 0 ≤ w_u ω x ∧ w_u ω x ≤ h)
    (hw_l1 : ∀ ω, ∑ x : X d l, w_u ω x ≤ 1 / q) (K : ℕ) :
    let m := (l + 3) / b
    let t := q * (V d l : ℝ)
    ∑ ω ∈ univ.filter (fun ω : Ω => goodGeom d l N b cfg u B_u G ω ∧
        h / 8 < coarseMean d m (coarseExt d l N b (by omega) cfg u B_u G w_u ω)), w ω ≤
      C_10 d b K * min 1 ((h * t) ^ (-(K : ℝ))) := by
  dsimp only
  let m := (l + 3) / b
  let t := q * (V d l : ℝ)
  let gG := goodGeom d l N b cfg u B_u G
  let cExt := coarseExt d l N b (by omega) cfg u B_u G w_u
  let rad := radiusR d l N b cfg u B_u G
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hm200 : 200 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := by unfold V; positivity
  have ht_pos : 0 < t := mul_pos hq hV_pos
  have hht_pos : 0 < h * t := mul_pos hh ht_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let T0 : ℝ := max ((2 : ℝ) ^ (2 * d)) ((16 * (6 * (b : ℝ)) ^ d) ^ 2)
  have hT0_ge1 : 1 ≤ T0 := le_trans (by norm_num) (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_max_left _ _))
  by_cases hsmall : h * t ≤ T0
  · have h1 : ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ h / 8 < coarseMean d m (cExt ω)), w ω ≤ 1 := by
      rw [← hw_sum]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hw_nn ω)
    have hmin_ge : (T0 ^ K)⁻¹ ≤ min 1 ((h * t) ^ (-(K : ℝ))) := by
      rw [le_min_iff]; refine ⟨inv_le_one_of_one_le₀ (one_le_pow₀ hT0_ge1), ?_⟩
      rw [← Real.rpow_natCast T0 K, ← Real.rpow_neg (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos hht_pos hsmall (neg_nonpos.mpr (Nat.cast_nonneg K))
    have h2 : 1 ≤ T0 ^ K * min 1 ((h * t) ^ (-(K : ℝ))) := by
      calc (1 : ℝ) = T0 ^ K * (T0 ^ K)⁻¹ := (mul_inv_cancel₀ (ne_of_gt (pow_pos (by linarith) K))).symm
        _ ≤ T0 ^ K * min 1 ((h * t) ^ (-(K : ℝ))) := mul_le_mul_of_nonneg_left hmin_ge (by positivity)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_min zero_le_one (Real.rpow_nonneg (le_of_lt hht_pos) _))))
  · push Not at hsmall
    have hht_ge1 : 1 ≤ h * t := le_trans hT0_ge1 (le_of_lt hsmall)
    have hmin_eq : min 1 ((h * t) ^ (-(K : ℝ))) = (h * t) ^ (-(K : ℝ)) :=
      min_eq_right (by rw [Real.rpow_neg (le_of_lt hht_pos), Real.rpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hht_ge1))
    let D0 : ℕ := Nat.floor ((h * t) ^ ((1 : ℝ) / (2 * (d : ℝ))))
    have hD0_ge2 : 2 ≤ D0 := Nat.le_floor (by
      have hge : (2 : ℝ) ^ (2 * d) ≤ h * t := le_trans (le_max_left _ _) (le_of_lt hsmall)
      have hp := Real.rpow_le_rpow (by positivity) hge (by positivity : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)))
      rw [← Real.rpow_natCast (2 : ℝ) (2 * d), ← Real.rpow_mul (by norm_num),
        show ((2 * d : ℕ) : ℝ) * (1 / (2 * (d : ℝ))) = 1 by push_cast; field_simp [ne_of_gt hd_pos], Real.rpow_one] at hp
      exact hp)
    have hD0_le : (D0 : ℝ) ≤ (h * t) ^ ((1 : ℝ) / (2 * (d : ℝ))) := Nat.floor_le (Real.rpow_nonneg (le_of_lt hht_pos) _)
    have hD0_ge : (1 / 2 : ℝ) * (h * t) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≤ (D0 : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((h * t) ^ ((1 : ℝ) / (2 * (d : ℝ))))
      have h1 : (1 : ℝ) ≤ (D0 : ℝ) := by exact_mod_cast (show 1 ≤ D0 by omega)
      linarith
    have hlong : ∀ ω : Ω, gG ω → h / 8 < coarseMean d m (cExt ω) →
        (m : ℝ) ^ d < 16 * ((univ.filter (fun z : TPt d m => (D0 : ℝ) < (rad ω z : ℝ))).card : ℝ) := by
      intro ω hgood hmean
      let D := dirtySet d l N b (cfg ω) u (B_u ω)
      let ψ := coarseReroute d m (by omega) D
      let W := cExt ω
      let Sshort := univ.filter (fun z : TPt d m => torusDist d m z (ψ z) ≤ D0)
      let Slong := univ.filter (fun z : TPt d m => ¬ torusDist d m z (ψ z) ≤ D0)
      have hW_eq : ∀ z, W z = w_u ω (cleanBlockRep d l b (B_u ω) (ψ z)) := fun z => by
        have hgood' : goodGeom d l N b cfg u B_u G ω := hgood
        dsimp only [W, cExt, coarseExt]; simp only [hgood', ↓reduceIte]; rfl
      have hshort : (1 / (m : ℝ) ^ d) * ∑ z ∈ Sshort, W z ≤ h / 16 := by
        let Clean := univ.filter (fun y : TPt d m => y ∉ D)
        have hsum_fiber : ∑ z ∈ Sshort, W z ≤ ((3 * D0) ^ d : ℝ) * ∑ y ∈ Clean, w_u ω (cleanBlockRep d l b (B_u ω) y) := by
          calc ∑ z ∈ Sshort, W z
              = ∑ z ∈ Sshort, ∑ y ∈ Clean, if ψ z = y then w_u ω (cleanBlockRep d l b (B_u ω) y) else 0 :=
                sum_congr rfl (fun z _ => by
                  have hψC : ψ z ∈ Clean := mem_filter.mpr ⟨mem_univ _, coarseReroute_not_mem_D (by omega) hm200 hgood.2 z⟩
                  rw [hW_eq z, sum_eq_single (ψ z) (fun y _ hy => by simp [Ne.symm hy]) (fun hnot => absurd hψC hnot)]
                  simp)
            _ = ∑ y ∈ Clean, ((Sshort.filter (fun z => ψ z = y)).card : ℝ) * w_u ω (cleanBlockRep d l b (B_u ω) y) := by
                rw [sum_comm]; refine sum_congr rfl (fun y _ => ?_); rw [← sum_filter, sum_const, nsmul_eq_mul]
            _ ≤ ∑ y ∈ Clean, ((3 * D0) ^ d : ℝ) * w_u ω (cleanBlockRep d l b (B_u ω) y) := sum_le_sum (fun y _ => by
                have hsub : Sshort.filter (fun z => ψ z = y) ⊆ univ.filter (fun z => torusDist d m z y ≤ D0) := fun z hz => by
                  have h1 := (mem_filter.mp (mem_filter.mp hz).1).2; rw [(mem_filter.mp hz).2] at h1
                  exact mem_filter.mpr ⟨mem_univ _, h1⟩
                have hc : (Sshort.filter (fun z => ψ z = y)).card ≤ (3 * D0) ^ d :=
                  (card_le_card hsub).trans ((card_torusBall_le d m y D0).trans (Nat.pow_le_pow_left (by omega) d))
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw_rng ω _).1)
            _ = _ := (mul_sum _ _ _).symm
        have hinj : Set.InjOn (cleanBlockRep d l b (B_u ω)) (Clean : Set (TPt d m)) := by
          intro y₁ hy₁ y₂ hy₂ heq
          have hc1 : ¬ isDirtyType1 d l b (B_u ω) y₁ := fun h1 => (mem_filter.mp hy₁).2 (mem_dirtySet_iff.mpr (Or.inl h1))
          have hc2 : ¬ isDirtyType1 d l b (B_u ω) y₂ := fun h1 => (mem_filter.mp hy₂).2 (mem_dirtySet_iff.mpr (Or.inl h1))
          have h1 := (mem_filter.mp (cleanBlockRep_spec hd hbM hL hc1).1).2
          have h2 := (mem_filter.mp (cleanBlockRep_spec hd hbM hL hc2).1).2
          rw [← h1, ← h2, heq]
        have hclean_sum : ∑ y ∈ Clean, w_u ω (cleanBlockRep d l b (B_u ω) y) ≤ 1 / q := by
          rw [← sum_image hinj]
          exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => (hw_rng ω x).1)).trans (hw_l1 ω)
        have hV_le : (V d l : ℝ) ≤ (2 * (b : ℝ)) ^ d * (m : ℝ) ^ d := by
          have hlt : l + 3 ≤ 2 * b * m := by
            have h1 := Nat.lt_div_mul_add (a := l + 3) (b := b) (by omega)
            have h2 : (m + 1) * b = ((l + 3) / b) * b + b := by dsimp only [m]; ring
            have h3 : (m + 1) * b ≤ 2 * b * m := by nlinarith
            omega
          unfold V; rw [← mul_pow]; exact_mod_cast Nat.pow_le_pow_left hlt d
        have hD0d : ((D0 : ℝ) ^ d) ≤ (h * t) ^ (1 / 2 : ℝ) := by
          have hp := pow_le_pow_left₀ (Nat.cast_nonneg D0) hD0_le d
          rw [← Real.rpow_natCast ((h * t) ^ ((1 : ℝ) / (2 * (d : ℝ)))) d, ← Real.rpow_mul (le_of_lt hht_pos),
            show (1 : ℝ) / (2 * (d : ℝ)) * (d : ℝ) = 1 / 2 by field_simp [ne_of_gt hd_pos]] at hp
          exact hp
        have hbig : 16 * (6 * (b : ℝ)) ^ d ≤ (h * t) ^ (1 / 2 : ℝ) := by
          have hge : (16 * (6 * (b : ℝ)) ^ d) ^ 2 ≤ h * t := le_trans (le_max_right _ _) (le_of_lt hsmall)
          have hp := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
          exact hp
        have h1 : (1 / (m : ℝ) ^ d) * ∑ z ∈ Sshort, W z ≤ (6 * (b : ℝ)) ^ d * (D0 : ℝ) ^ d / t := by
          have hqm : 1 / ((m : ℝ) ^ d * q) ≤ (2 * (b : ℝ)) ^ d / t := by
            dsimp only [t]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 1 * (q * (V d l : ℝ)) ≤ q * ((2 * (b : ℝ)) ^ d * (m : ℝ) ^ d) := by nlinarith [hq, hV_le]
              _ = (2 * (b : ℝ)) ^ d * ((m : ℝ) ^ d * q) := by ring
          calc (1 / (m : ℝ) ^ d) * ∑ z ∈ Sshort, W z
              ≤ (1 / (m : ℝ) ^ d) * (((3 * D0) ^ d : ℝ) * (1 / q)) :=
                mul_le_mul_of_nonneg_left (hsum_fiber.trans (mul_le_mul_of_nonneg_left hclean_sum (by positivity))) (by positivity)
            _ = ((3 * (D0 : ℝ)) ^ d) * (1 / ((m : ℝ) ^ d * q)) := by ring
            _ ≤ ((3 * (D0 : ℝ)) ^ d) * ((2 * (b : ℝ)) ^ d / t) := mul_le_mul_of_nonneg_left hqm (by positivity)
            _ = (6 * (b : ℝ)) ^ d * (D0 : ℝ) ^ d / t := by
                rw [mul_pow, mul_pow, show (6 * (b : ℝ)) ^ d = 3 ^ d * 2 ^ d * (b : ℝ) ^ d by rw [show (6 : ℝ) * b = 3 * 2 * b by ring, mul_pow, mul_pow]]; ring
        have h2 : (6 * (b : ℝ)) ^ d * (D0 : ℝ) ^ d / t ≤ h / 16 := by
          rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 16)]
          have hsqrt_sq : (h * t) ^ (1 / 2 : ℝ) * (h * t) ^ (1 / 2 : ℝ) = h * t := by
            rw [← Real.rpow_add hht_pos]; norm_num
          nlinarith [mul_le_mul hbig hD0d (by positivity) (by positivity)]
        exact h1.trans h2
      have hlong_sum : (1 / (m : ℝ) ^ d) * ∑ z ∈ Slong, W z ≤ h * (Slong.card : ℝ) / (m : ℝ) ^ d := by
        have hle : ∑ z ∈ Slong, W z ≤ (Slong.card : ℝ) * h := by
          calc ∑ z ∈ Slong, W z ≤ ∑ _z ∈ Slong, h := sum_le_sum (fun z _ => by rw [hW_eq]; exact (hw_rng ω _).2)
            _ = (Slong.card : ℝ) * h := by rw [sum_const, nsmul_eq_mul]
        calc (1 / (m : ℝ) ^ d) * ∑ z ∈ Slong, W z
            ≤ (1 / (m : ℝ) ^ d) * ((Slong.card : ℝ) * h) := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = h * (Slong.card : ℝ) / (m : ℝ) ^ d := by ring
      have hsplit : coarseMean d m W = (1 / (m : ℝ) ^ d) * ∑ z ∈ Sshort, W z + (1 / (m : ℝ) ^ d) * ∑ z ∈ Slong, W z := by
        unfold coarseMean; rw [← mul_add, sum_filter_add_sum_filter_not]
      have hSlong_sub : Slong ⊆ univ.filter (fun z : TPt d m => (D0 : ℝ) < (rad ω z : ℝ)) := fun z hz => by
        have hgt : D0 < torusDist d m z (ψ z) := lt_of_not_ge (mem_filter.mp hz).2
        have hleR := torusDist_coarseReroute_le_coarseRadius (by omega) hm200 hgood.2 z
        have hgood' : goodGeom d l N b cfg u B_u G ω := hgood
        have hr_eq : rad ω z = coarseRadius d m D z := by dsimp only [rad]; unfold radiusR; simp only [hgood', ↓reduceIte]; rfl
        exact mem_filter.mpr ⟨mem_univ _, by rw [hr_eq]; exact_mod_cast lt_of_lt_of_le hgt hleR⟩
      have hcard_le : (Slong.card : ℝ) ≤ ((univ.filter (fun z : TPt d m => (D0 : ℝ) < (rad ω z : ℝ))).card : ℝ) := by
        exact_mod_cast card_le_card hSlong_sub
      have hSlong_gt : h / 16 < h * (Slong.card : ℝ) / (m : ℝ) ^ d := by linarith
      have h1 : (m : ℝ) ^ d < 16 * (Slong.card : ℝ) := by
        have h2 : (m : ℝ) ^ d * h < 16 * (h * (Slong.card : ℝ)) := by
          have := (lt_div_iff₀ (pow_pos hm_pos d)).mp hSlong_gt; linarith
        nlinarith
      linarith
    have hmarkov : ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ h / 8 < coarseMean d m (cExt ω)), w ω ≤
        16 * C_7 d * Real.exp (-c_7 d * (D0 : ℝ) ^ (γ_7 d)) := by
      have h1 : (m : ℝ) ^ d * ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ h / 8 < coarseMean d m (cExt ω)), w ω ≤
          16 * ∑ z : TPt d m, ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ (D0 : ℝ) < (rad ω z : ℝ)), w ω := by
        rw [mul_sum]
        calc _ ≤ ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ h / 8 < coarseMean d m (cExt ω)),
                w ω * (16 * ((univ.filter (fun z : TPt d m => (D0 : ℝ) < (rad ω z : ℝ))).card : ℝ)) :=
              sum_le_sum (fun ω hω => by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_of_lt (hlong ω (mem_filter.mp hω).2.1 (mem_filter.mp hω).2.2)) (hw_nn ω))
          _ ≤ ∑ ω ∈ univ.filter gG,
                16 * (w ω * ((univ.filter (fun z : TPt d m => (D0 : ℝ) < (rad ω z : ℝ))).card : ℝ)) := by
              have hsub : univ.filter (fun ω : Ω => gG ω ∧ h / 8 < coarseMean d m (cExt ω)) ⊆ univ.filter gG :=
                fun ω hω => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.1⟩
              calc ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ h / 8 < coarseMean d m (cExt ω)),
                      w ω * (16 * ((univ.filter (fun z : TPt d m => (D0 : ℝ) < (rad ω z : ℝ))).card : ℝ))
                  = ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ h / 8 < coarseMean d m (cExt ω)),
                      16 * (w ω * ((univ.filter (fun z : TPt d m => (D0 : ℝ) < (rad ω z : ℝ))).card : ℝ)) :=
                    sum_congr rfl (fun _ _ => by ring)
                _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => by have := hw_nn ω; positivity)
          _ = 16 * ∑ ω : Ω, ∑ z : TPt d m, if gG ω ∧ (D0 : ℝ) < (rad ω z : ℝ) then w ω else 0 := by
              rw [← mul_sum, sum_filter]; congr 1; apply sum_congr rfl; intro ω _
              by_cases hG : gG ω
              · have hL : (if gG ω then w ω * ((univ.filter (fun z : TPt d m => (D0 : ℝ) < (rad ω z : ℝ))).card : ℝ) else 0) =
                    w ω * ((univ.filter (fun z : TPt d m => (D0 : ℝ) < (rad ω z : ℝ))).card : ℝ) := by split_ifs; rfl
                rw [hL, mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
                exact sum_congr rfl (fun z _ => by split_ifs <;> tauto)
              · have hL : (if gG ω then w ω * ((univ.filter (fun z : TPt d m => (D0 : ℝ) < (rad ω z : ℝ))).card : ℝ) else 0) = 0 := by
                  split_ifs; rfl
                rw [hL]; exact (sum_eq_zero (fun z _ => by split_ifs with h; exact absurd h.1 hG; rfl)).symm
          _ = 16 * ∑ z : TPt d m, ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ (D0 : ℝ) < (rad ω z : ℝ)), w ω := by
              rw [sum_comm]; congr 1; exact sum_congr rfl (fun _ _ => (sum_filter _ _).symm)
      have h2 : ∑ z : TPt d m, ∑ ω ∈ univ.filter (fun ω : Ω => gG ω ∧ (D0 : ℝ) < (rad ω z : ℝ)), w ω ≤
          (m : ℝ) ^ d * (C_7 d * Real.exp (-c_7 d * (D0 : ℝ) ^ (γ_7 d))) := by
        calc _ ≤ ∑ _z : TPt d m, (C_7 d * Real.exp (-c_7 d * (D0 : ℝ) ^ (γ_7 d))) :=
              sum_le_sum (fun z _ => radius_tail_Q7 hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum
                cfg hcfg_marg G u B_u hsparse_B z (D0 : ℝ) (Nat.cast_nonneg D0))
          _ = (m : ℝ) ^ d * (C_7 d * Real.exp (-c_7 d * (D0 : ℝ) ^ (γ_7 d))) := by
              have hc : Fintype.card (TPt d m) = m ^ d := by simp [TPt, ZMod.card]
              rw [sum_const, card_univ, hc, nsmul_eq_mul]; push_cast; rfl
      have hmd_pos : 0 < (m : ℝ) ^ d := pow_pos hm_pos d
      nlinarith
    have hexp_poly : 16 * C_7 d * Real.exp (-c_7 d * (D0 : ℝ) ^ (γ_7 d)) ≤
        C_10 d b K * (h * t) ^ (-(K : ℝ)) := by
      let c' := c_7 d / (2 : ℝ) ^ (γ_7 d)
      let γ' := γ_7 d / (2 * (d : ℝ))
      have hc' : 0 < c' := div_pos (c_7_pos d) (Real.rpow_pos_of_pos (by norm_num) _)
      have hγ' : 0 < γ' := div_pos (γ_7_pos d) (by positivity)
      have hexp_le : Real.exp (-c_7 d * (D0 : ℝ) ^ (γ_7 d)) ≤ Real.exp (-c' * (h * t) ^ γ') := by
        apply Real.exp_le_exp.mpr
        have hp := Real.rpow_le_rpow (by positivity) hD0_ge (le_of_lt (γ_7_pos d))
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hht_pos) _),
          ← Real.rpow_mul (le_of_lt hht_pos),
          show (1 : ℝ) / (2 * (d : ℝ)) * γ_7 d = γ' by dsimp only [γ']; ring,
          one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)] at hp
        have heq : c' * (h * t) ^ γ' = c_7 d * (((2 : ℝ) ^ (γ_7 d))⁻¹ * (h * t) ^ γ') := by dsimp only [c']; ring
        rw [neg_mul, neg_mul, neg_le_neg_iff, heq]; exact mul_le_mul_of_nonneg_left hp (le_of_lt (c_7_pos d))
      have hpe := rpow_mul_exp_neg_le hc' hγ' (le_of_lt hht_pos) K
      have hdiv : Real.exp (-c' * (h * t) ^ γ') ≤ polyExpConst c' γ' K * (h * t) ^ (-(K : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hht_pos), Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos hht_pos K), mul_comm]; exact hpe
      calc 16 * C_7 d * Real.exp (-c_7 d * (D0 : ℝ) ^ (γ_7 d))
          ≤ 16 * C_7 d * (polyExpConst c' γ' K * (h * t) ^ (-(K : ℝ))) :=
            mul_le_mul_of_nonneg_left (hexp_le.trans hdiv) (by have := C_7_pos d; positivity)
        _ = (16 * C_7 d * polyExpConst c' γ' K) * (h * t) ^ (-(K : ℝ)) := by ring
        _ ≤ C_10 d b K * (h * t) ^ (-(K : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hht_pos) _)
    rw [hmin_eq]; exact hmarkov.trans hexp_poly

/-! ## Section 3: Multi-Source Capacity Random Variable `K_Q` and Bounds (Q11-Q12, `p_* = 2 * d`) -/

def coarseBox (d m : ℕ) [NeZero m] (z_Q : TPt d m) (s_Q : ℕ) : Finset (TPt d m) :=
  univ.filter (fun z : TPt d m => ∀ i : Fin d, (z i - z_Q i).val < s_Q)

lemma card_coarseBox {d m : ℕ} [NeZero m] (z_Q : TPt d m) {s_Q : ℕ} (hs : s_Q ≤ m) :
    (coarseBox d m z_Q s_Q).card = s_Q ^ d := by
  let f : (Fin d → Fin s_Q) → TPt d m := fun g i => z_Q i + ((g i).val : ZMod m)
  have hbij : coarseBox d m z_Q s_Q = univ.image f := by
    ext z; simp only [coarseBox, mem_filter, mem_univ, true_and, mem_image]; constructor
    · intro hz; refine ⟨fun i => ⟨(z i - z_Q i).val, hz i⟩, ?_⟩
      funext i; simp [f]
    · rintro ⟨g, rfl⟩ i
      simp only [f, add_sub_cancel_left]
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (g i).isLt hs)]; exact (g i).isLt
  have hinj : Function.Injective f := fun g₁ g₂ heq => by
    funext i; apply Fin.ext
    have hi := congrArg (fun a => (a - z_Q i).val) (congrFun heq i)
    simp only [f, add_sub_cancel_left, ZMod.val_natCast_of_lt (lt_of_lt_of_le (g₁ i).isLt hs),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (g₂ i).isLt hs)] at hi; exact hi
  rw [hbij, card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

lemma torusDist_le_of_mem_coarseBox {d m : ℕ} [NeZero m] {z_Q z : TPt d m} {s_Q : ℕ}
    (hz : z ∈ coarseBox d m z_Q s_Q) : torusDist d m z_Q z ≤ s_Q := by
  unfold torusDist; rw [Finset.sup_le_iff]; intro i _
  rw [← zmodDist_neg, neg_sub]; unfold zmodDist
  exact le_trans (min_le_left _ _) (le_of_lt ((mem_filter.mp hz).2 i))

def nearEdges (d m : ℕ) [NeZero m] (z_Q : TPt d m) (s_Q : ℕ) : Finset (TPt d m × Fin d) :=
  univ.filter (fun e : TPt d m × Fin d => torusDist d m e.1 z_Q < 2 * s_Q)

def shellEdges (d m : ℕ) [NeZero m] (z_Q : TPt d m) (s_Q j : ℕ) : Finset (TPt d m × Fin d) :=
  univ.filter (fun e : TPt d m × Fin d =>
    2 ^ (j + 1) * s_Q ≤ torusDist d m e.1 z_Q ∧ torusDist d m e.1 z_Q < 2 ^ (j + 2) * s_Q)

open Classical in
noncomputable def K_near {Ω : Type*} (d l N b : ℕ) [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (z_Q : TPt d ((l + 3) / b)) (s_Q : ℕ) (ω : Ω) : ℝ :=
  let m := (l + 3) / b
  (C_ms d) ^ (1 + (1 : ℝ) / (2 * (d : ℝ))) *
    (((s_Q : ℝ) ^ (-(d : ℝ))) *
      ∑ e ∈ nearEdges d m z_Q s_Q, (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ) ^ (2 * d)) ^ ((1 : ℝ) / (2 * (d : ℝ)))

open Classical in
noncomputable def K_far {Ω : Type*} (d l N b : ℕ) [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (z_Q : TPt d ((l + 3) / b)) (s_Q : ℕ) (ω : Ω) : ℝ :=
  let m := (l + 3) / b
  (C_tflow d) ^ 2 * ∑ j ∈ range (Nat.log 2 m + 1),
    (2 : ℝ) ^ (((2 : ℤ) - (d : ℤ)) * (j : ℤ)) *
      ((((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (-(d : ℝ))) *
        ∑ e ∈ shellEdges d m z_Q s_Q j, (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ))

open Classical in
noncomputable def K_Q {Ω : Type*} (d l N b : ℕ) [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (z_Q : TPt d ((l + 3) / b)) (s_Q : ℕ) (ω : Ω) : ℝ :=
  if goodGeom d l N b cfg u B_u G ω then
    K_near d l N b hd hbM hL cfg u B_u G z_Q s_Q ω + K_far d l N b hd hbM hL cfg u B_u G z_Q s_Q ω
  else 0

noncomputable def M_Q (d b r : ℕ) : ℝ :=
  let r' := max 1 r
  (2 : ℝ) ^ r *
    (((C_ms d) ^ ((r : ℝ) * (1 + (1 : ℝ) / (2 * (d : ℝ))))) *
        (1 + ((d : ℝ) * (5 : ℝ) ^ d) ^ r' * momentConst (C_8 d) (c_8 d b) (ξ_8 d) (2 * d * r')) +
      (C_tflow d) ^ (2 * r) * (2 : ℝ) ^ (r + 1) * ((d : ℝ) * (9 : ℝ) ^ d) ^ r * momentConst (C_8 d) (c_8 d b) (ξ_8 d) r)

noncomputable def C_12 (d : ℕ) (β : ℝ) : ℝ :=
  (128 / β) ^ ((1 : ℝ) / (1 - 3 / (2 * (d : ℝ))))

private lemma weighted_pow_jensen {ι : Type*} (s : Finset ι) (a f : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℕ} (hr : 1 ≤ r) :
    (∑ i ∈ s, a i * f i) ^ r ≤ (∑ i ∈ s, a i) ^ (r - 1) * ∑ i ∈ s, a i * (f i) ^ r := by
  by_cases hW : ∑ i ∈ s, a i = 0
  · have ha0 : ∀ i ∈ s, a i = 0 := (sum_eq_zero_iff_of_nonneg ha).mp hW
    have hs0 : ∑ i ∈ s, a i * f i = 0 := sum_eq_zero (fun i hi => by rw [ha0 i hi, zero_mul])
    rw [hs0, zero_pow (by omega)]; exact mul_nonneg (pow_nonneg (sum_nonneg ha) _) (sum_nonneg (fun i hi => mul_nonneg (ha i hi) (pow_nonneg (hf i hi) r)))
  · have hWpos : 0 < ∑ i ∈ s, a i := lt_of_le_of_ne (sum_nonneg ha) (Ne.symm hW)
    have hj := (convexOn_pow r).map_sum_le (t := s) (w := fun i => a i / ∑ j ∈ s, a j) (p := f)
      (fun i hi => div_nonneg (ha i hi) (le_of_lt hWpos))
      (by rw [← sum_div, div_self (ne_of_gt hWpos)])
      (fun i hi => hf i hi)
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at hj
    rw [div_pow, div_le_div_iff₀ (pow_pos hWpos r) hWpos] at hj
    have hpow : (∑ j ∈ s, a j) ^ r = (∑ j ∈ s, a j) ^ (r - 1) * (∑ j ∈ s, a j) := by
      rw [← pow_succ, Nat.sub_add_cancel hr]
    rw [hpow] at hj; nlinarith

private lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] (s t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s ∪ t, f i ≤ (∑ i ∈ s, f i) + ∑ i ∈ t, f i := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  linarith [sum_nonneg (s := s ∩ t) (fun i _ => hf i)]

private lemma sum_biUnion_le_of_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ)
    (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    linarith [sum_union_le_of_nonneg (t a) (s.biUnion t) f hf]

open Classical in
private lemma K_near_nonneg {Ω : Type*} {d l N b : ℕ} [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (z_Q : TPt d ((l + 3) / b)) (s_Q : ℕ) (ω : Ω) :
    0 ≤ K_near d l N b hd hbM hL cfg u B_u G z_Q s_Q ω :=
  mul_nonneg (Real.rpow_nonneg (le_of_lt (C_ms_pos d)) _)
    (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sum_nonneg (fun _ _ => by positivity))) _)

open Classical in
private lemma K_far_nonneg {Ω : Type*} {d l N b : ℕ} [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (z_Q : TPt d ((l + 3) / b)) (s_Q : ℕ) (ω : Ω) :
    0 ≤ K_far d l N b hd hbM hL cfg u B_u G z_Q s_Q ω :=
  mul_nonneg (sq_nonneg _)
    (sum_nonneg (fun _ _ => mul_nonneg (zpow_nonneg (by norm_num) _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sum_nonneg (fun _ _ => Nat.cast_nonneg _)))))

open Classical in
theorem K_Q_moment_bound_Q11 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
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
    (z_Q : TPt d ((l + 3) / b)) {s_Q : ℕ} (hs1 : 1 ≤ s_Q) (r : ℕ) :
    have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
    ∑ ω ∈ univ.filter (goodGeom d l N b cfg u B_u G),
        w ω * (K_Q d l N b hd hbM hL cfg u B_u G z_Q s_Q ω) ^ r ≤ M_Q d b r := by
  intro hbM
  let m := (l + 3) / b
  let gG := goodGeom d l N b cfg u B_u G
  let GΩ := univ.filter gG
  let cL := coarseLoad d l N b hd hbM hL cfg u B_u G
  let Kn := K_near d l N b hd hbM hL cfg u B_u G z_Q s_Q
  let Kf := K_far d l N b hd hbM hL cfg u B_u G z_Q s_Q
  let nE := nearEdges d m z_Q s_Q
  let sE := shellEdges d m z_Q s_Q
  let mc := momentConst (C_8 d) (c_8 d b) (ξ_8 d)
  have hb4 : 4 ≤ b := le_trans (le_trans (le_max_left 4 _) (le_max_left _ _)) hb
  have hs_pos : (0 : ℝ) < (s_Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hload_mom : ∀ (k : ℕ) (e : TPt d m × Fin d), ∑ ω ∈ GΩ, w ω * (cL ω e : ℝ) ^ k ≤ mc k := fun k e =>
    detour_load_moment_bound hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum cfg hcfg_marg G u B_u hsparse_B k e
  let r' := max 1 r
  have hnear_card : (nE.card : ℝ) ≤ (d : ℝ) * (5 : ℝ) ^ d * (s_Q : ℝ) ^ d := by
    let B := univ.filter (fun x : TPt d m => torusDist d m x z_Q ≤ 2 * s_Q)
    have hsub : nE ⊆ B ×ˢ (univ : Finset (Fin d)) := fun e he =>
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_of_lt (mem_filter.mp he).2⟩, mem_univ _⟩
    have hc : nE.card ≤ d * (5 * s_Q) ^ d := by
      calc nE.card ≤ (B ×ˢ (univ : Finset (Fin d))).card := card_le_card hsub
        _ = B.card * d := by rw [card_product, card_univ, Fintype.card_fin]
        _ ≤ (2 * (2 * s_Q) + 1) ^ d * d := Nat.mul_le_mul_right d (card_torusBall_le d m z_Q (2 * s_Q))
        _ ≤ d * (5 * s_Q) ^ d := by rw [mul_comm]; exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega) d)
    have : (nE.card : ℝ) ≤ ((d * (5 * s_Q) ^ d : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this; rw [mul_pow] at this; linarith
  have hshell_card : ∀ j : ℕ, ((sE j).card : ℝ) ≤ (d : ℝ) * (9 : ℝ) ^ d * ((2 : ℝ) ^ j * (s_Q : ℝ)) ^ d := fun j => by
    let B := univ.filter (fun x : TPt d m => torusDist d m x z_Q ≤ 2 ^ (j + 2) * s_Q)
    have hsub : sE j ⊆ B ×ˢ (univ : Finset (Fin d)) := fun e he =>
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, le_of_lt (mem_filter.mp he).2.2⟩, mem_univ _⟩
    have h1 : 1 ≤ 2 ^ j * s_Q := Nat.mul_pos (Nat.two_pow_pos j) (by omega)
    have hc : (sE j).card ≤ d * (9 * (2 ^ j * s_Q)) ^ d := by
      calc (sE j).card ≤ (B ×ˢ (univ : Finset (Fin d))).card := card_le_card hsub
        _ = B.card * d := by rw [card_product, card_univ, Fintype.card_fin]
        _ ≤ (2 * (2 ^ (j + 2) * s_Q) + 1) ^ d * d := Nat.mul_le_mul_right d (card_torusBall_le d m z_Q (2 ^ (j + 2) * s_Q))
        _ ≤ d * (9 * (2 ^ j * s_Q)) ^ d := by
            rw [mul_comm]; apply Nat.mul_le_mul_left d; apply Nat.pow_le_pow_left
            rw [pow_succ, pow_succ]; nlinarith
    have : ((sE j).card : ℝ) ≤ ((d * (9 * (2 ^ j * s_Q)) ^ d : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this; rw [mul_pow] at this; linarith
  have hnear_mom : ∑ ω ∈ GΩ, w ω * (Kn ω) ^ r ≤
      (C_ms d) ^ ((r : ℝ) * (1 + (1 : ℝ) / (2 * (d : ℝ)))) * (1 + ((d : ℝ) * (5 : ℝ) ^ d) ^ r' * mc (2 * d * r')) := by
    let Xn : Ω → ℝ := fun ω => ((s_Q : ℝ) ^ (-(d : ℝ))) * ∑ e ∈ nE, (cL ω e : ℝ) ^ (2 * d)
    have hXn_nn : ∀ ω, 0 ≤ Xn ω := fun ω => mul_nonneg (Real.rpow_nonneg (le_of_lt hs_pos) _) (sum_nonneg (fun _ _ => by positivity))
    have hpt : ∀ ω, (Kn ω) ^ r ≤ (C_ms d) ^ ((r : ℝ) * (1 + (1 : ℝ) / (2 * (d : ℝ)))) * (1 + (Xn ω) ^ r') := fun ω => by
      dsimp only [Kn, K_near]; rw [mul_pow]
      have hCeq : ((C_ms d) ^ (1 + (1 : ℝ) / (2 * (d : ℝ)))) ^ r = (C_ms d) ^ ((r : ℝ) * (1 + (1 : ℝ) / (2 * (d : ℝ)))) := by
        rw [← Real.rpow_natCast _ r, ← Real.rpow_mul (le_of_lt (C_ms_pos d)), mul_comm]
      have hXeq : ((Xn ω) ^ ((1 : ℝ) / (2 * (d : ℝ)))) ^ r = (Xn ω) ^ ((r : ℝ) / (2 * (d : ℝ))) := by
        rw [← Real.rpow_natCast _ r, ← Real.rpow_mul (hXn_nn ω)]; congr 1; ring
      rw [hCeq, hXeq]; apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt (C_ms_pos d)) _)
      by_cases h1 : Xn ω ≤ 1
      · have hle : (Xn ω) ^ ((r : ℝ) / (2 * (d : ℝ))) ≤ 1 := Real.rpow_le_one (hXn_nn ω) h1 (by positivity)
        linarith [pow_nonneg (hXn_nn ω) r']
      · push Not at h1
        have hexp : (r : ℝ) / (2 * (d : ℝ)) ≤ (r' : ℝ) := by
          have hr1 : (r : ℝ) ≤ (r' : ℝ) := by exact_mod_cast le_max_right 1 r
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hd2 : (1 : ℝ) ≤ 2 * (d : ℝ) := by linarith
          exact le_trans (div_le_self (Nat.cast_nonneg r) hd2) hr1
        have hle := Real.rpow_le_rpow_of_exponent_le (le_of_lt h1) hexp
        rw [Real.rpow_natCast] at hle; linarith
    have hXn_mom : ∑ ω ∈ GΩ, w ω * (Xn ω) ^ r' ≤ ((d : ℝ) * (5 : ℝ) ^ d) ^ r' * mc (2 * d * r') := by
      have hpt_j : ∀ ω, (Xn ω) ^ r' ≤ ((d : ℝ) * (5 : ℝ) ^ d) ^ r' * (nE.card : ℝ)⁻¹ * ∑ e ∈ nE, (cL ω e : ℝ) ^ (2 * d * r') := by
        intro ω; by_cases hem : nE.card = 0
        · have hr'0 : r' ≠ 0 := by dsimp only [r']; omega
          have he : nE = ∅ := card_eq_zero.mp hem
          dsimp only [Xn]; rw [he]; simp only [sum_empty, mul_zero, zero_pow hr'0, le_rfl]
        · have hc_pos : (0 : ℝ) < (nE.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hem)
          have hj := weighted_pow_jensen nE (fun _ => 1) (fun e => (cL ω e : ℝ) ^ (2 * d))
            (fun _ _ => zero_le_one) (fun _ _ => by positivity) (le_max_left 1 r)
          simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at hj
          dsimp only [Xn]; rw [mul_pow, Real.rpow_neg (le_of_lt hs_pos), Real.rpow_natCast, inv_pow]
          have hratio : (nE.card : ℝ) ^ r' / ((s_Q : ℝ) ^ d) ^ r' ≤ ((d : ℝ) * (5 : ℝ) ^ d) ^ r' := by
            rw [← div_pow]; apply pow_le_pow_left₀ (by positivity)
            exact (div_le_iff₀ (pow_pos hs_pos d)).mpr hnear_card
          have hpow_c : (nE.card : ℝ) ^ (r' - 1) = (nE.card : ℝ) ^ r' * (nE.card : ℝ)⁻¹ := by
            rw [← mul_inv_cancel_right₀ (ne_of_gt hc_pos) ((nE.card : ℝ) ^ (r' - 1)), ← pow_succ, Nat.sub_add_cancel (le_max_left 1 r)]
          calc (((s_Q : ℝ) ^ d) ^ r')⁻¹ * (∑ e ∈ nE, (cL ω e : ℝ) ^ (2 * d)) ^ r'
              ≤ (((s_Q : ℝ) ^ d) ^ r')⁻¹ * ((nE.card : ℝ) ^ (r' - 1) * ∑ e ∈ nE, (cL ω e : ℝ) ^ (2 * d * r')) :=
                mul_le_mul_of_nonneg_left hj (by positivity)
            _ = ((nE.card : ℝ) ^ r' / ((s_Q : ℝ) ^ d) ^ r') * (nE.card : ℝ)⁻¹ * ∑ e ∈ nE, (cL ω e : ℝ) ^ (2 * d * r') := by
                rw [hpow_c]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio (by positivity)) (sum_nonneg (fun _ _ => by positivity))
      calc ∑ ω ∈ GΩ, w ω * (Xn ω) ^ r'
          ≤ ∑ ω ∈ GΩ, w ω * (((d : ℝ) * (5 : ℝ) ^ d) ^ r' * (nE.card : ℝ)⁻¹ * ∑ e ∈ nE, (cL ω e : ℝ) ^ (2 * d * r')) :=
            sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt_j ω) (hw_nn ω))
        _ = ((d : ℝ) * (5 : ℝ) ^ d) ^ r' * (nE.card : ℝ)⁻¹ * ∑ e ∈ nE, ∑ ω ∈ GΩ, w ω * (cL ω e : ℝ) ^ (2 * d * r') := by
            rw [mul_sum]; simp_rw [mul_sum]; rw [sum_comm]
            exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
        _ ≤ ((d : ℝ) * (5 : ℝ) ^ d) ^ r' * (nE.card : ℝ)⁻¹ * ∑ _e ∈ nE, mc (2 * d * r') :=
            mul_le_mul_of_nonneg_left (sum_le_sum (fun e _ => hload_mom (2 * d * r') e)) (by positivity)
        _ ≤ ((d : ℝ) * (5 : ℝ) ^ d) ^ r' * mc (2 * d * r') := by
            rw [sum_const, nsmul_eq_mul]
            by_cases hc0 : (nE.card : ℝ) = 0
            · rw [hc0, inv_zero, mul_zero, zero_mul]; exact mul_nonneg (by positivity) (momentConst_nonneg (le_of_lt (C_8_pos d)) _ _ _)
            · rw [← mul_assoc, mul_assoc (((d : ℝ) * (5 : ℝ) ^ d) ^ r'), inv_mul_cancel₀ hc0, mul_one]
    have hsum1 : ∑ ω ∈ GΩ, w ω ≤ 1 := by
      rw [← hw_sum]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hw_nn ω)
    calc _ ≤ ∑ ω ∈ GΩ, w ω * ((C_ms d) ^ ((r : ℝ) * (1 + (1 : ℝ) / (2 * (d : ℝ)))) * (1 + (Xn ω) ^ r')) :=
          sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hw_nn ω))
      _ = (C_ms d) ^ ((r : ℝ) * (1 + (1 : ℝ) / (2 * (d : ℝ)))) * ((∑ ω ∈ GΩ, w ω) + ∑ ω ∈ GΩ, w ω * (Xn ω) ^ r') := by
          rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsum1 hXn_mom) (Real.rpow_nonneg (le_of_lt (C_ms_pos d)) _)
  have hfar_mom : ∑ ω ∈ GΩ, w ω * (Kf ω) ^ r ≤
      (C_tflow d) ^ (2 * r) * (2 : ℝ) ^ (r + 1) * ((d : ℝ) * (9 : ℝ) ^ d) ^ r * mc r := by
    by_cases hr0 : r = 0
    · subst hr0; simp only [pow_zero, mul_one, zero_add, pow_one, mul_zero]
      have h1 : ∑ ω ∈ GΩ, w ω ≤ 1 := by
        rw [← hw_sum]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => hw_nn ω)
      have hmc : 1 ≤ mc 0 := by
        dsimp only [mc]; unfold momentConst; simp; exact mul_nonneg (le_of_lt (C_8_pos d)) (le_of_lt (polyExpConst_pos _ _ _))
      linarith
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hCt : 0 < C_tflow d := C_tflow_pos d
    let L := Nat.log 2 m + 1
    let a : ℕ → ℝ := fun j => (2 : ℝ) ^ (((2 : ℤ) - (d : ℤ)) * (j : ℤ))
    have ha_nn : ∀ j : ℕ, 0 ≤ a j := fun j => zpow_nonneg (by norm_num) _
    let Y : ℕ → Ω → ℝ := fun j ω => (((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (-(d : ℝ))) * ∑ e ∈ sE j, (cL ω e : ℝ)
    have hY_nn : ∀ j ω, 0 ≤ Y j ω := fun j ω =>
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    have ha_le : ∀ j : ℕ, a j ≤ (1 / 2 : ℝ) ^ j := fun j => by
      dsimp only [a]; rw [zpow_mul, zpow_natCast, one_div]
      apply pow_le_pow_left₀ (zpow_nonneg (by norm_num) _)
      rw [show (2 : ℤ) - (d : ℤ) = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      exact inv_anti₀ (by norm_num) (le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ d - 2)))
    have ha_sum : ∑ j ∈ range L, a j ≤ 2 := by
      calc ∑ j ∈ range L, a j ≤ ∑ j ∈ range L, (1 / 2 : ℝ) ^ j := sum_le_sum (fun j _ => ha_le j)
        _ = (1 - (1 / 2 : ℝ) ^ L) / (1 - 1 / 2) := by rw [geom_sum_eq (by norm_num)]; ring
        _ ≤ 2 := by
            have hhalf : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 2)]; linarith
    have hYj_mom : ∀ j : ℕ, ∑ ω ∈ GΩ, w ω * (Y j ω) ^ r ≤ ((d : ℝ) * (9 : ℝ) ^ d) ^ r * mc r := fun j => by
      have hpt : ∀ ω, (Y j ω) ^ r ≤ ((d : ℝ) * (9 : ℝ) ^ d) ^ r * ((sE j).card : ℝ)⁻¹ * ∑ e ∈ sE j, (cL ω e : ℝ) ^ r := fun ω => by
        by_cases hem : (sE j).card = 0
        · have he : sE j = ∅ := card_eq_zero.mp hem
          dsimp only [Y]; rw [he]; simp only [sum_empty, mul_zero, zero_pow hr0, le_rfl]
        · have hc_pos : (0 : ℝ) < ((sE j).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hem)
          have hj := weighted_pow_jensen (sE j) (fun _ => 1) (fun e => (cL ω e : ℝ))
            (fun _ _ => zero_le_one) (fun _ _ => Nat.cast_nonneg _) hr1
          simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hj
          dsimp only [Y]; rw [mul_pow, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
          have hratio : ((sE j).card : ℝ) ^ r / (((2 : ℝ) ^ j * (s_Q : ℝ)) ^ d) ^ r ≤ ((d : ℝ) * (9 : ℝ) ^ d) ^ r := by
            rw [← div_pow]; apply pow_le_pow_left₀ (by positivity)
            exact (div_le_iff₀ (by positivity)).mpr (hshell_card j)
          have hpow_c : ((sE j).card : ℝ) ^ (r - 1) = ((sE j).card : ℝ) ^ r * ((sE j).card : ℝ)⁻¹ := by
            rw [← mul_inv_cancel_right₀ (ne_of_gt hc_pos) (((sE j).card : ℝ) ^ (r - 1)), ← pow_succ, Nat.sub_add_cancel hr1]
          calc _ ≤ ((((2 : ℝ) ^ j * (s_Q : ℝ)) ^ d) ^ r)⁻¹ * (((sE j).card : ℝ) ^ (r - 1) * ∑ e ∈ sE j, (cL ω e : ℝ) ^ r) :=
                mul_le_mul_of_nonneg_left hj (by positivity)
            _ = (((sE j).card : ℝ) ^ r / (((2 : ℝ) ^ j * (s_Q : ℝ)) ^ d) ^ r) * ((sE j).card : ℝ)⁻¹ * ∑ e ∈ sE j, (cL ω e : ℝ) ^ r := by
                rw [hpow_c]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio (by positivity)) (sum_nonneg (fun _ _ => by positivity))
      calc ∑ ω ∈ GΩ, w ω * (Y j ω) ^ r
          ≤ ∑ ω ∈ GΩ, w ω * (((d : ℝ) * (9 : ℝ) ^ d) ^ r * ((sE j).card : ℝ)⁻¹ * ∑ e ∈ sE j, (cL ω e : ℝ) ^ r) :=
            sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hw_nn ω))
        _ = ((d : ℝ) * (9 : ℝ) ^ d) ^ r * ((sE j).card : ℝ)⁻¹ * ∑ e ∈ sE j, ∑ ω ∈ GΩ, w ω * (cL ω e : ℝ) ^ r := by
            rw [mul_sum]; simp_rw [mul_sum]; rw [sum_comm]
            exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
        _ ≤ ((d : ℝ) * (9 : ℝ) ^ d) ^ r * ((sE j).card : ℝ)⁻¹ * ∑ _e ∈ sE j, mc r :=
            mul_le_mul_of_nonneg_left (sum_le_sum (fun e _ => hload_mom r e)) (by positivity)
        _ ≤ ((d : ℝ) * (9 : ℝ) ^ d) ^ r * mc r := by
            rw [sum_const, nsmul_eq_mul]
            by_cases hc0 : ((sE j).card : ℝ) = 0
            · rw [hc0, inv_zero, mul_zero, zero_mul]; exact mul_nonneg (by positivity) (momentConst_nonneg (le_of_lt (C_8_pos d)) _ _ _)
            · rw [← mul_assoc, mul_assoc (((d : ℝ) * (9 : ℝ) ^ d) ^ r), inv_mul_cancel₀ hc0, mul_one]
    have hKfar_pt : ∀ ω, (Kf ω) ^ r ≤ (C_tflow d) ^ (2 * r) * (2 : ℝ) ^ r * ∑ j ∈ range L, a j * (Y j ω) ^ r := fun ω => by
      dsimp only [Kf, K_far]; rw [mul_pow, ← pow_mul]
      have hj := weighted_pow_jensen (range L) a (fun j => Y j ω) (fun j _ => ha_nn j) (fun j _ => hY_nn j ω) hr1
      have h2le : (∑ j ∈ range L, a j) ^ (r - 1) ≤ (2 : ℝ) ^ r :=
        (pow_le_pow_left₀ (sum_nonneg (fun j _ => ha_nn j)) ha_sum (r - 1)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      calc ((C_tflow d) ^ (2 * r)) * (∑ j ∈ range L, a j * Y j ω) ^ r
          ≤ ((C_tflow d) ^ (2 * r)) * ((∑ j ∈ range L, a j) ^ (r - 1) * ∑ j ∈ range L, a j * (Y j ω) ^ r) :=
            mul_le_mul_of_nonneg_left hj (by positivity)
        _ ≤ ((C_tflow d) ^ (2 * r)) * ((2 : ℝ) ^ r * ∑ j ∈ range L, a j * (Y j ω) ^ r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2le
              (sum_nonneg (fun j _ => mul_nonneg (ha_nn j) (pow_nonneg (hY_nn j ω) r)))) (by positivity)
        _ = _ := by ring
    calc ∑ ω ∈ GΩ, w ω * (Kf ω) ^ r
        ≤ ∑ ω ∈ GΩ, w ω * ((C_tflow d) ^ (2 * r) * (2 : ℝ) ^ r * ∑ j ∈ range L, a j * (Y j ω) ^ r) :=
          sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hKfar_pt ω) (hw_nn ω))
      _ = (C_tflow d) ^ (2 * r) * (2 : ℝ) ^ r * ∑ j ∈ range L, a j * ∑ ω ∈ GΩ, w ω * (Y j ω) ^ r := by
          rw [mul_sum]; simp_rw [mul_sum]; rw [sum_comm]
          exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
      _ ≤ (C_tflow d) ^ (2 * r) * (2 : ℝ) ^ r * ∑ j ∈ range L, a j * (((d : ℝ) * (9 : ℝ) ^ d) ^ r * mc r) :=
          mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hYj_mom j) (ha_nn j))) (by positivity)
      _ = (C_tflow d) ^ (2 * r) * (2 : ℝ) ^ r * (∑ j ∈ range L, a j) * (((d : ℝ) * (9 : ℝ) ^ d) ^ r * mc r) := by
          rw [← sum_mul]; ring
      _ ≤ (C_tflow d) ^ (2 * r) * (2 : ℝ) ^ r * 2 * (((d : ℝ) * (9 : ℝ) ^ d) ^ r * mc r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_sum (by positivity))
            (mul_nonneg (by positivity) (momentConst_nonneg (le_of_lt (C_8_pos d)) _ _ _))
      _ = _ := by rw [pow_succ]; ring
  have hsum_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ r ≤ (2 : ℝ) ^ r * (x ^ r + y ^ r) := fun x y hx hy => by
    have h1 : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
    calc (x + y) ^ r ≤ (2 * max x y) ^ r := pow_le_pow_left₀ (by linarith) h1 r
      _ = (2 : ℝ) ^ r * (max x y) ^ r := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ r * (x ^ r + y ^ r) := mul_le_mul_of_nonneg_left (by
          rcases le_total x y with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg hx r]
          · rw [max_eq_left h]; linarith [pow_nonneg hy r]) (by positivity)
  calc ∑ ω ∈ GΩ, w ω * (K_Q d l N b hd hbM hL cfg u B_u G z_Q s_Q ω) ^ r
      ≤ ∑ ω ∈ GΩ, w ω * ((2 : ℝ) ^ r * ((Kn ω) ^ r + (Kf ω) ^ r)) :=
        sum_le_sum (fun ω hω => by
          have hgood : goodGeom d l N b cfg u B_u G ω := (mem_filter.mp hω).2
          unfold K_Q; simp only [hgood, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hsum_add _ _ (K_near_nonneg hd hbM hL cfg u B_u G z_Q s_Q ω)
            (K_far_nonneg hd hbM hL cfg u B_u G z_Q s_Q ω)) (hw_nn ω))
    _ = (2 : ℝ) ^ r * ((∑ ω ∈ GΩ, w ω * (Kn ω) ^ r) + ∑ ω ∈ GΩ, w ω * (Kf ω) ^ r) := by
        rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ M_Q d b r := by
        unfold M_Q; exact mul_le_mul_of_nonneg_left (add_le_add hnear_mom hfar_mom) (by positivity)

open Classical in
theorem multiSource_weighted_energy_Q11 {Ω : Type*} {d l N b : ℕ} [NeZero ((l + 3) / b)]
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    {ω : Ω} (hgood : goodGeom d l N b cfg u B_u G ω)
    (z_Q : TPt d ((l + 3) / b)) {s_Q : ℕ} (hs1 : 1 ≤ s_Q) (hsm : s_Q ≤ (l + 3) / b)
    {S : Finset (TPt d ((l + 3) / b))} (hS : S ⊆ coarseBox d ((l + 3) / b) z_Q s_Q) :
    let m := (l + 3) / b
    let J := multiSourceTorusFlow d m S
    ∑ e : TPt d m × Fin d, (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ) * (J e) ^ 2 ≤
      K_Q d l N b hd hbM hL cfg u B_u G z_Q s_Q ω * (s_Q : ℝ) ^ (1 / 2 : ℝ) *
        (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := by
  dsimp only
  let m := (l + 3) / b
  let J := multiSourceTorusFlow d m S
  let A : TPt d m × Fin d → ℝ := fun e => (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ)
  have hAnn : ∀ e, 0 ≤ A e := fun e => Nat.cast_nonneg _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs_pos : (0 : ℝ) < (s_Q : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hk0 : S.card = 0
  · have hS0 : S = ∅ := card_eq_zero.mp hk0; subst hS0
    simp only [multiSourceTorusFlow, sum_empty, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sum_const_zero]
    have hKnn : 0 ≤ K_Q d l N b hd hbM hL cfg u B_u G z_Q s_Q ω := by
      unfold K_Q; simp only [hgood, ↓reduceIte]
      exact add_nonneg (K_near_nonneg hd hbM hL cfg u B_u G z_Q s_Q ω) (K_far_nonneg hd hbM hL cfg u B_u G z_Q s_Q ω)
    exact mul_nonneg (mul_nonneg hKnn (Real.rpow_nonneg (le_of_lt hs_pos) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hk_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  let L := Nat.log 2 m + 1
  have hcover : (univ : Finset (TPt d m × Fin d)) ⊆ nearEdges d m z_Q s_Q ∪ (range L).biUnion (shellEdges d m z_Q s_Q) := fun e _ => by
    by_cases hnear : torusDist d m e.1 z_Q < 2 * s_Q
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hnear⟩)
    · push Not at hnear
      apply mem_union_right
      let q := torusDist d m e.1 z_Q / s_Q
      have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hlog1 : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by norm_num) (by simpa using hq2)
      let j := Nat.log 2 q - 1
      have hj1 : j + 1 = Nat.log 2 q := Nat.sub_add_cancel hlog1
      have hdist_le_m : torusDist d m e.1 z_Q ≤ m := by
        unfold torusDist; rw [Finset.sup_le_iff]; intro i _
        unfold zmodDist; exact le_trans (min_le_left _ _) (le_of_lt (ZMod.val_lt _))
      have hq_le_m : q ≤ m := (Nat.div_le_self _ _).trans hdist_le_m
      have hjL : j < L := by
        have : Nat.log 2 q ≤ Nat.log 2 m := Nat.log_mono_right hq_le_m
        dsimp only [L]; omega
      have hlo : 2 ^ (j + 1) * s_Q ≤ torusDist d m e.1 z_Q := by
        rw [hj1]; exact (Nat.mul_le_mul_right s_Q (Nat.pow_log_le_self 2 (by omega))).trans (by rw [mul_comm]; exact Nat.mul_div_le _ _)
      have hhi : torusDist d m e.1 z_Q < 2 ^ (j + 2) * s_Q := by
        have h1 : q < 2 ^ (j + 2) := by rw [show j + 2 = Nat.log 2 q + 1 by omega]; exact Nat.lt_pow_succ_log_self (by norm_num) q
        have h2 : torusDist d m e.1 z_Q < q * s_Q + s_Q := Nat.lt_div_mul_add (a := torusDist d m e.1 z_Q) (b := s_Q) (by omega)
        have h3 := Nat.mul_le_mul_right s_Q (show q + 1 ≤ 2 ^ (j + 2) by omega); nlinarith
      exact mem_biUnion.mpr ⟨j, mem_range.mpr hjL, mem_filter.mpr ⟨mem_univ _, hlo, hhi⟩⟩
  have hnear_bd : ∑ e ∈ nearEdges d m z_Q s_Q, A e * (J e) ^ 2 ≤
      K_near d l N b hd hbM hL cfg u B_u G z_Q s_Q ω * (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := by
    let p : ℝ := 2 * (d : ℝ)
    let q : ℝ := 2 * (d : ℝ) / (2 * (d : ℝ) - 1)
    have hp1 : 1 < p := by dsimp only [p]; linarith
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]; refine ⟨hp1, ?_⟩
      dsimp only [p, q]; field_simp [ne_of_gt hd_pos, show 2 * (d : ℝ) - 1 ≠ 0 by linarith]; ring
    have hq_gt1 : 1 < q := hpq.symm.lt
    have hq_pos : 0 < q := lt_trans zero_lt_one hq_gt1
    have hhold := Real.inner_le_Lp_mul_Lq (nearEdges d m z_Q s_Q) A (fun e => (J e) ^ 2) hpq
    have hA_fac : (∑ e ∈ nearEdges d m z_Q s_Q, |A e| ^ p) ^ (1 / p) =
        (s_Q : ℝ) ^ (1 / 2 : ℝ) * (((s_Q : ℝ) ^ (-(d : ℝ))) * ∑ e ∈ nearEdges d m z_Q s_Q, (A e) ^ (2 * d)) ^ (1 / p) := by
      have h1 : ∑ e ∈ nearEdges d m z_Q s_Q, |A e| ^ p = ∑ e ∈ nearEdges d m z_Q s_Q, (A e) ^ (2 * d) :=
        sum_congr rfl (fun e _ => by rw [abs_of_nonneg (hAnn e), show p = ((2 * d : ℕ) : ℝ) by dsimp only [p]; push_cast; ring, Real.rpow_natCast])
      rw [h1, Real.mul_rpow (Real.rpow_nonneg (le_of_lt hs_pos) _) (sum_nonneg (fun _ _ => by positivity)),
        ← Real.rpow_mul (le_of_lt hs_pos), ← mul_assoc, ← Real.rpow_add hs_pos,
        show (1 / 2 : ℝ) + -(d : ℝ) * (1 / p) = 0 by dsimp only [p]; field_simp [ne_of_gt hd_pos]; ring,
        Real.rpow_zero, one_mul]
    have hJ_fac : (∑ e ∈ nearEdges d m z_Q s_Q, |(J e) ^ 2| ^ q) ^ (1 / q) ≤
        (C_ms d) ^ (1 + 1 / p) * (S.card : ℝ) ^ (1 + 3 / p) := by
      have hq1 : 0 ≤ q - 1 := by linarith
      have hpt : ∀ e ∈ nearEdges d m z_Q s_Q, |(J e) ^ 2| ^ q ≤
          ((C_ms d * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) ^ (q - 1) * (J e) ^ 2 := fun e _ => by
        rw [abs_of_nonneg (sq_nonneg (J e))]
        have hlinf := multiSourceTorusFlow_linf hd S e
        have hsq : (J e) ^ 2 ≤ (C_ms d * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 := by
          rw [← sq_abs (J e)]; exact pow_le_pow_left₀ (abs_nonneg _) hlinf 2
        have hp' : ((J e) ^ 2) ^ (q - 1) ≤ ((C_ms d * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) ^ (q - 1) :=
          Real.rpow_le_rpow (sq_nonneg _) hsq hq1
        by_cases hJ0 : (J e) ^ 2 = 0
        · rw [hJ0, Real.zero_rpow (ne_of_gt hq_pos), mul_zero]
        · have hJpos : 0 < (J e) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hJ0)
          calc ((J e) ^ 2) ^ q = ((J e) ^ 2) ^ (q - 1) * (J e) ^ 2 := by
                conv_rhs => arg 2; rw [← Real.rpow_one ((J e) ^ 2)]
                rw [← Real.rpow_add hJpos, sub_add_cancel]
            _ ≤ _ := mul_le_mul_of_nonneg_right hp' (sq_nonneg _)
      have hsum_J : ∑ e ∈ nearEdges d m z_Q s_Q, |(J e) ^ 2| ^ q ≤
          ((C_ms d * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) ^ (q - 1) * (C_ms d * (S.card : ℝ) ^ (1 + 2 / (d : ℝ))) := by
        calc _ ≤ ∑ e ∈ nearEdges d m z_Q s_Q, ((C_ms d * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) ^ (q - 1) * (J e) ^ 2 := sum_le_sum hpt
          _ = ((C_ms d * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) ^ (q - 1) * ∑ e ∈ nearEdges d m z_Q s_Q, (J e) ^ 2 := (mul_sum _ _ _).symm
          _ ≤ ((C_ms d * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) ^ (q - 1) * ∑ e : TPt d m × Fin d, (J e) ^ 2 :=
              mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (Real.rpow_nonneg (sq_nonneg _) _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (multiSourceTorusFlow_l2 hd S) (Real.rpow_nonneg (sq_nonneg _) _)
      have hrhs_eq : (((C_ms d * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) ^ (q - 1) *
          (C_ms d * (S.card : ℝ) ^ (1 + 2 / (d : ℝ)))) ^ (1 / q) =
          (C_ms d) ^ (1 + 1 / p) * (S.card : ℝ) ^ (1 + 3 / p) := by
        have hCms := C_ms_pos d
        have hqne : q ≠ 0 := ne_of_gt hq_pos
        have hinvq : 1 / q = 1 - 1 / p := by
          have h := hpq.inv_add_inv_eq_one; simp only [one_div]; linarith
        rw [mul_pow, Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
          ← Real.rpow_natCast (C_ms d) 2, ← Real.rpow_mul (le_of_lt hCms),
          ← Real.rpow_natCast ((S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))) 2,
          ← Real.rpow_mul (le_of_lt hk_pos), ← Real.rpow_mul (le_of_lt hk_pos)]
        rw [show (C_ms d) ^ (((2 : ℕ) : ℝ) * (q - 1)) * (S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ) * ((2 : ℕ) : ℝ) * (q - 1)) *
            (C_ms d * (S.card : ℝ) ^ (1 + 2 / (d : ℝ))) =
            ((C_ms d) ^ (((2 : ℕ) : ℝ) * (q - 1)) * C_ms d) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (d : ℝ) * ((2 : ℕ) : ℝ) * (q - 1)) * (S.card : ℝ) ^ (1 + 2 / (d : ℝ))) by ring]
        rw [show (C_ms d) ^ (((2 : ℕ) : ℝ) * (q - 1)) * C_ms d = (C_ms d) ^ (2 * q - 1) by
              conv_lhs => arg 2; rw [← Real.rpow_one (C_ms d)]
              rw [← Real.rpow_add hCms]; congr 1; push_cast; ring,
            ← Real.rpow_add hk_pos, Real.mul_rpow (Real.rpow_nonneg (le_of_lt hCms) _) (Real.rpow_nonneg (le_of_lt hk_pos) _),
            ← Real.rpow_mul (le_of_lt hCms), ← Real.rpow_mul (le_of_lt hk_pos)]
        congr 1
        · congr 1; rw [show (2 * q - 1) * (1 / q) = 2 - 1 / q by field_simp [hqne], hinvq]; ring
        · congr 1
          have hp2 : 2 / (d : ℝ) = 4 / p := by dsimp only [p]; field_simp [ne_of_gt hd_pos]; ring
          have h1d : (1 : ℝ) / (d : ℝ) * ((2 : ℕ) : ℝ) = 4 / p := by dsimp only [p]; push_cast; field_simp [ne_of_gt hd_pos]; ring
          rw [h1d, hp2, show (4 / p * (q - 1) + (1 + 4 / p)) * (1 / q) = 4 / p + 1 / q by field_simp [hqne]; ring, hinvq]; ring
      rw [← hrhs_eq]
      exact Real.rpow_le_rpow (sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) hsum_J (by positivity)
    calc ∑ e ∈ nearEdges d m z_Q s_Q, A e * (J e) ^ 2
        ≤ (∑ e ∈ nearEdges d m z_Q s_Q, |A e| ^ p) ^ (1 / p) * (∑ e ∈ nearEdges d m z_Q s_Q, |(J e) ^ 2| ^ q) ^ (1 / q) := hhold
      _ ≤ ((s_Q : ℝ) ^ (1 / 2 : ℝ) * (((s_Q : ℝ) ^ (-(d : ℝ))) * ∑ e ∈ nearEdges d m z_Q s_Q, (A e) ^ (2 * d)) ^ (1 / p)) *
            ((C_ms d) ^ (1 + 1 / p) * (S.card : ℝ) ^ (1 + 3 / p)) := by
          rw [hA_fac]; exact mul_le_mul_of_nonneg_left hJ_fac (mul_nonneg (Real.rpow_nonneg (le_of_lt hs_pos) _) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hs_pos) _) (sum_nonneg (fun _ _ => by positivity))) _))
      _ = K_near d l N b hd hbM hL cfg u B_u G z_Q s_Q ω * (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := by
          dsimp only [K_near, A, p]; ring
  have hshell_bd : ∀ j ∈ range L, ∑ e ∈ shellEdges d m z_Q s_Q j, A e * (J e) ^ 2 ≤
      (C_tflow d) ^ 2 * (2 : ℝ) ^ (((2 : ℤ) - (d : ℤ)) * (j : ℤ)) *
        ((((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (-(d : ℝ))) * ∑ e ∈ shellEdges d m z_Q s_Q j, A e) *
        ((s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ)))) := by
    intro j _
    have hJe : ∀ e ∈ shellEdges d m z_Q s_Q j,
        (J e) ^ 2 ≤ (C_tflow d) ^ 2 * (S.card : ℝ) ^ 2 * ((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (2 - 2 * (d : ℝ)) := fun e he => by
      have habs : |J e| ≤ C_tflow d * (S.card : ℝ) * ((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (1 - (d : ℝ)) := by
        calc |J e| ≤ ∑ z ∈ S, |torusUnitFlow d m z e| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ z ∈ S, C_tflow d * (1 + (torusDist d m e.1 z : ℝ)) ^ (1 - (d : ℝ)) :=
              sum_le_sum (fun z _ => abs_torusUnitFlow_le hd z e)
          _ ≤ ∑ _z ∈ S, C_tflow d * ((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (1 - (d : ℝ)) := sum_le_sum (fun z hz => by
              have hlo := (mem_filter.mp he).2.1
              have hzz : torusDist d m z_Q z ≤ s_Q := torusDist_le_of_mem_coarseBox (hS hz)
              have htri := torusDist_triangle d m e.1 z z_Q
              rw [torusDist_comm d m z z_Q] at htri
              have hgeN : 2 ^ j * s_Q ≤ torusDist d m e.1 z := by
                have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
                have hsle : s_Q ≤ 2 ^ j * s_Q := Nat.le_mul_of_pos_left s_Q h2j
                have hpow : 2 ^ (j + 1) * s_Q = 2 * (2 ^ j * s_Q) := by rw [pow_succ']; ring
                omega
              have hgeR : (2 : ℝ) ^ j * (s_Q : ℝ) ≤ 1 + (torusDist d m e.1 z : ℝ) := by
                have hcast : ((2 ^ j * s_Q : ℕ) : ℝ) ≤ (torusDist d m e.1 z : ℝ) := by exact_mod_cast hgeN
                push_cast at hcast; linarith
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by positivity) hgeR (by linarith)) (le_of_lt (C_tflow_pos d)))
          _ = C_tflow d * (S.card : ℝ) * ((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (1 - (d : ℝ)) := by rw [sum_const, nsmul_eq_mul]; ring
      rw [← sq_abs (J e)]
      calc |J e| ^ 2 ≤ (C_tflow d * (S.card : ℝ) * ((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (1 - (d : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (C_tflow d) ^ 2 * (S.card : ℝ) ^ 2 * ((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (2 - 2 * (d : ℝ)) := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (1 - (d : ℝ))) 2,
              ← Real.rpow_mul (by positivity)]; congr 2; push_cast; ring
    have hk_le_box : (S.card : ℝ) ^ 2 * (s_Q : ℝ) ^ (2 - (d : ℝ)) ≤
        (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := by
      have hk_box : (S.card : ℝ) ≤ (s_Q : ℝ) ^ d := by
        have h1 := (card_le_card hS).trans_eq (card_coarseBox z_Q hsm); exact_mod_cast h1
      have hexp_pos : 0 ≤ 1 - 3 / (2 * (d : ℝ)) := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hp := Real.rpow_le_rpow (le_of_lt hk_pos) hk_box hexp_pos
      rw [← Real.rpow_natCast (s_Q : ℝ) d, ← Real.rpow_mul (le_of_lt hs_pos),
        show (d : ℝ) * (1 - 3 / (2 * (d : ℝ))) = (d : ℝ) - 3 / 2 by field_simp [ne_of_gt hd_pos]] at hp
      have h1 : (S.card : ℝ) ^ 2 = (S.card : ℝ) ^ (1 - 3 / (2 * (d : ℝ))) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := by
        rw [← Real.rpow_add hk_pos, show (1 - 3 / (2 * (d : ℝ))) + (1 + 3 / (2 * (d : ℝ))) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h2 : (s_Q : ℝ) ^ ((d : ℝ) - 3 / 2) * (s_Q : ℝ) ^ (2 - (d : ℝ)) = (s_Q : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hs_pos]; congr 1; ring
      calc (S.card : ℝ) ^ 2 * (s_Q : ℝ) ^ (2 - (d : ℝ))
          = (S.card : ℝ) ^ (1 - 3 / (2 * (d : ℝ))) * (s_Q : ℝ) ^ (2 - (d : ℝ)) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := by rw [h1]; ring
        _ ≤ (s_Q : ℝ) ^ ((d : ℝ) - 3 / 2) * (s_Q : ℝ) ^ (2 - (d : ℝ)) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (le_of_lt hs_pos) _)) (Real.rpow_nonneg (le_of_lt hk_pos) _)
        _ = _ := by rw [h2]
    have hrpow_id : ((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (2 - 2 * (d : ℝ)) =
        (2 : ℝ) ^ (((2 : ℤ) - (d : ℤ)) * (j : ℤ)) * (((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (-(d : ℝ))) * (s_Q : ℝ) ^ (2 - (d : ℝ)) := by
      rw [show (2 : ℝ) - 2 * (d : ℝ) = (2 - (d : ℝ)) + -(d : ℝ) by ring,
        Real.rpow_add (by positivity), Real.mul_rpow (by positivity) (le_of_lt hs_pos),
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (j : ℝ) * (2 - (d : ℝ)) = ((((2 : ℤ) - (d : ℤ)) * (j : ℤ) : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_intCast]; ring
    calc ∑ e ∈ shellEdges d m z_Q s_Q j, A e * (J e) ^ 2
        ≤ ∑ e ∈ shellEdges d m z_Q s_Q j, A e * ((C_tflow d) ^ 2 * (S.card : ℝ) ^ 2 * ((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (2 - 2 * (d : ℝ))) :=
          sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (hJe e he) (hAnn e))
      _ = (C_tflow d) ^ 2 * (2 : ℝ) ^ (((2 : ℤ) - (d : ℤ)) * (j : ℤ)) *
            ((((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (-(d : ℝ))) * ∑ e ∈ shellEdges d m z_Q s_Q j, A e) *
            ((S.card : ℝ) ^ 2 * (s_Q : ℝ) ^ (2 - (d : ℝ))) := by
          rw [← sum_mul, hrpow_id]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk_le_box (mul_nonneg (mul_nonneg (sq_nonneg _) (zpow_nonneg (by norm_num) _))
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sum_nonneg (fun e _ => hAnn e))))
  have hfar_tot : ∑ e ∈ (range L).biUnion (shellEdges d m z_Q s_Q), A e * (J e) ^ 2 ≤
      K_far d l N b hd hbM hL cfg u B_u G z_Q s_Q ω * (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := by
    calc _ ≤ ∑ j ∈ range L, ∑ e ∈ shellEdges d m z_Q s_Q j, A e * (J e) ^ 2 :=
          sum_biUnion_le_of_nonneg _ _ _ (fun e => mul_nonneg (hAnn e) (sq_nonneg _))
      _ ≤ ∑ j ∈ range L, (C_tflow d) ^ 2 * (2 : ℝ) ^ (((2 : ℤ) - (d : ℤ)) * (j : ℤ)) *
            ((((2 : ℝ) ^ j * (s_Q : ℝ)) ^ (-(d : ℝ))) * ∑ e ∈ shellEdges d m z_Q s_Q j, A e) *
            ((s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ)))) := sum_le_sum hshell_bd
      _ = K_far d l N b hd hbM hL cfg u B_u G z_Q s_Q ω * (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := by
          rw [← sum_mul]; dsimp only [K_far, A, L]; rw [mul_assoc (C_tflow d ^ 2 * _)]; congr 1
          rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  calc ∑ e : TPt d m × Fin d, A e * (J e) ^ 2
      ≤ ∑ e ∈ nearEdges d m z_Q s_Q ∪ (range L).biUnion (shellEdges d m z_Q s_Q), A e * (J e) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hcover (fun e _ _ => mul_nonneg (hAnn e) (sq_nonneg _))
    _ ≤ (∑ e ∈ nearEdges d m z_Q s_Q, A e * (J e) ^ 2) + ∑ e ∈ (range L).biUnion (shellEdges d m z_Q s_Q), A e * (J e) ^ 2 :=
        sum_union_le_of_nonneg _ _ _ (fun e => mul_nonneg (hAnn e) (sq_nonneg _))
    _ ≤ K_Q d l N b hd hbM hL cfg u B_u G z_Q s_Q ω * (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := by
        unfold K_Q; simp only [hgood, ↓reduceIte]; linarith [hnear_bd, hfar_tot]

open Classical in
theorem coarse_density_bound_Q12 {Ω : Type*} {d l N b : ℕ} [NeZero ((l + 3) / b)] {h β : ℝ}
    (hd : 3 ≤ d) (hbM : 6 * LatticeNash.M_star d ≤ b) (hL : 200 * b ≤ l + 3)
    (hh : 0 < h) (hβ : 1 ≤ β)
    (cfg : Ω → SwitchCfg d l N) (u : Fin N) (B_u : Ω → Finset (X d l)) (G : Ω → Prop)
    (w_u : Ω → X d l → ℝ) {ω : Ω} (hgood : goodGeom d l N b cfg u B_u G ω)
    (hdir : fineHoleDirichlet d l (B_u ω) (w_u ω) ≤ 2 * h / β)
    (hmean : coarseMean d ((l + 3) / b) (coarseExt d l N b (by omega) cfg u B_u G w_u ω) ≤ h / 8)
    (z_Q : TPt d ((l + 3) / b)) {s_Q : ℕ} (hs1 : 1 ≤ s_Q) (hsm : s_Q ≤ (l + 3) / b)
    {S : Finset (TPt d ((l + 3) / b))} (hS : S ⊆ coarseBox d ((l + 3) / b) z_Q s_Q)
    (hS_hi : ∀ z ∈ S, h / 4 ≤ coarseExt d l N b (by omega) cfg u B_u G w_u ω z) :
    (S.card : ℝ) / (s_Q : ℝ) ^ d ≤
      C_12 d β * (K_Q d l N b hd hbM hL cfg u B_u G z_Q s_Q ω / (h * (s_Q : ℝ) ^ ((d : ℤ) - 2))) ^
        ((1 : ℝ) / (1 - 3 / (2 * (d : ℝ)))) := by
  let m := (l + 3) / b
  let W := coarseExt d l N b (by omega) cfg u B_u G w_u ω
  let J := multiSourceTorusFlow d m S
  let KQ := K_Q d l N b hd hbM hL cfg u B_u G z_Q s_Q ω
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs_pos : (0 : ℝ) < (s_Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by linarith
  have hexp_pos : 0 < 1 - 3 / (2 * (d : ℝ)) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hKQ_nn : 0 ≤ KQ := by
    dsimp only [KQ, K_Q]; simp only [hgood, ↓reduceIte]
    exact add_nonneg (K_near_nonneg hd hbM hL cfg u B_u G z_Q s_Q ω) (K_far_nonneg hd hbM hL cfg u B_u G z_Q s_Q ω)
  by_cases hk0 : S.card = 0
  · rw [hk0, Nat.cast_zero, zero_div]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (div_nonneg hKQ_nn (by positivity)) _)
  have hk_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hpair : (S.card : ℝ) * (h / 8) ≤ ∑ z : TPt d m, divTorus d m J z * W z := by
    have heq : ∑ z : TPt d m, divTorus d m J z * W z = (∑ z ∈ S, W z) - (S.card : ℝ) * coarseMean d m W := by
      dsimp only [J]
      simp_rw [divTorus_multiSourceTorusFlow, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, ← sum_filter]
      have hfilt : univ.filter (fun z : TPt d m => z ∈ S) = S := by ext z; simp only [mem_filter, mem_univ, true_and]
      rw [hfilt]; unfold coarseMean; rw [← mul_sum]; ring
    have hsum_S : (S.card : ℝ) * (h / 4) ≤ ∑ z ∈ S, W z := by
      calc (S.card : ℝ) * (h / 4) = ∑ _z ∈ S, (h / 4) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ S, W z := sum_le_sum (fun z hz => hS_hi z hz)
    rw [heq]; nlinarith
  have hq9 := coarse_flow_energy_Q9 hd hbM hL cfg u B_u G w_u hgood J
  have hq11 := multiSource_weighted_energy_Q11 hd hbM hL cfg u B_u G hgood z_Q hs1 hsm hS
  have hsq : ((S.card : ℝ) * (h / 8)) ^ 2 ≤ (2 * h / β) * (KQ * (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ)))) := by
    have h1 := pow_le_pow_left₀ (by positivity) hpair 2
    have h2 : fineHoleDirichlet d l (B_u ω) (w_u ω) *
        ∑ e : TPt d m × Fin d, (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ) * (J e) ^ 2 ≤
        (2 * h / β) * (KQ * (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ)))) :=
      mul_le_mul hdir hq11 (sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) (by positivity)
    exact h1.trans (hq9.trans h2)
  have hpow_le : ((S.card : ℝ) / (s_Q : ℝ) ^ d) ^ (1 - 3 / (2 * (d : ℝ))) ≤
      (128 / β) * (KQ / (h * (s_Q : ℝ) ^ ((d : ℤ) - 2))) := by
    have hksplit : (S.card : ℝ) ^ 2 = (S.card : ℝ) ^ (1 - 3 / (2 * (d : ℝ))) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := by
      rw [← Real.rpow_add hk_pos, show (1 - 3 / (2 * (d : ℝ))) + (1 + 3 / (2 * (d : ℝ))) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hdiv_k : (S.card : ℝ) ^ (1 - 3 / (2 * (d : ℝ))) ≤ (128 / β) * (KQ / h) * (s_Q : ℝ) ^ (1 / 2 : ℝ) := by
      have hpos_f : 0 < h * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))) := mul_pos hh (Real.rpow_pos_of_pos hk_pos _)
      have hmul : (S.card : ℝ) ^ (1 - 3 / (2 * (d : ℝ))) * (h * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ)))) ≤
          ((128 / β) * (KQ / h) * (s_Q : ℝ) ^ (1 / 2 : ℝ)) * (h * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ)))) := by
        have hLHS : (S.card : ℝ) ^ (1 - 3 / (2 * (d : ℝ))) * (h * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ)))) =
            h * (S.card : ℝ) ^ 2 := by rw [hksplit]; ring
        have hRHS : ((128 / β) * (KQ / h) * (s_Q : ℝ) ^ (1 / 2 : ℝ)) * (h * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ)))) =
            64 * ((2 * h / β) * (KQ * (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))))) / h := by
          field_simp [ne_of_gt hh, ne_of_gt hβ_pos]; ring
        rw [hLHS, hRHS, le_div_iff₀ hh]
        have hsq' : (S.card : ℝ) ^ 2 * h ^ 2 ≤ 64 * ((2 * h / β) * (KQ * (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ))))) := by
          rw [mul_pow, div_pow] at hsq; norm_num at hsq; linarith
        linarith
      exact le_of_mul_le_mul_right hmul hpos_f
    rw [Real.div_rpow (le_of_lt hk_pos) (by positivity), ← Real.rpow_natCast (s_Q : ℝ) d,
      ← Real.rpow_mul (le_of_lt hs_pos),
      show (d : ℝ) * (1 - 3 / (2 * (d : ℝ))) = (d : ℝ) - 3 / 2 by field_simp [ne_of_gt hd_pos]]
    have hs_eq : (s_Q : ℝ) ^ (1 / 2 : ℝ) / (s_Q : ℝ) ^ ((d : ℝ) - 3 / 2) = ((s_Q : ℝ) ^ ((d : ℤ) - 2))⁻¹ := by
      rw [← Real.rpow_sub hs_pos, ← Real.rpow_intCast (s_Q : ℝ) ((d : ℤ) - 2), ← Real.rpow_neg (le_of_lt hs_pos)]
      congr 1; push_cast; ring
    calc (S.card : ℝ) ^ (1 - 3 / (2 * (d : ℝ))) / (s_Q : ℝ) ^ ((d : ℝ) - 3 / 2)
        ≤ ((128 / β) * (KQ / h) * (s_Q : ℝ) ^ (1 / 2 : ℝ)) / (s_Q : ℝ) ^ ((d : ℝ) - 3 / 2) :=
          div_le_div_of_nonneg_right hdiv_k (Real.rpow_nonneg (le_of_lt hs_pos) _)
      _ = (128 / β) * (KQ / h) * ((s_Q : ℝ) ^ (1 / 2 : ℝ) / (s_Q : ℝ) ^ ((d : ℝ) - 3 / 2)) := by ring
      _ = (128 / β) * (KQ / (h * (s_Q : ℝ) ^ ((d : ℤ) - 2))) := by
          rw [hs_eq]; field_simp [ne_of_gt hh, ne_of_gt (zpow_pos hs_pos ((d : ℤ) - 2))]
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow_le (le_of_lt (one_div_pos.mpr hexp_pos))
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hexp_pos), Real.rpow_one,
    Real.mul_rpow (by positivity) (div_nonneg hKQ_nn (by positivity))] at hr
  exact hr

open Classical in
theorem multiSource_capacity_Q11_Q12 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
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
    (z_Q : TPt d ((l + 3) / b)) {s_Q : ℕ} (hs1 : 1 ≤ s_Q) (hsm : s_Q ≤ (l + 3) / b) :
    have hbM : 6 * LatticeNash.M_star d ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
    let m := (l + 3) / b
    let KQ := K_Q d l N b hd hbM hL cfg u B_u G z_Q s_Q
    (∀ r : ℕ, ∑ ω ∈ univ.filter (goodGeom d l N b cfg u B_u G), w ω * (KQ ω) ^ r ≤ M_Q d b r) ∧
    (∀ (ω : Ω) (S : Finset (TPt d m)), goodGeom d l N b cfg u B_u G ω → S ⊆ coarseBox d m z_Q s_Q →
      ∑ e : TPt d m × Fin d,
        (coarseLoad d l N b hd hbM hL cfg u B_u G ω e : ℝ) * (multiSourceTorusFlow d m S e) ^ 2 ≤
        KQ ω * (s_Q : ℝ) ^ (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 + 3 / (2 * (d : ℝ)))) ∧
    (∀ (w_u : Ω → X d l → ℝ) (h : ℝ) (ω : Ω) (S : Finset (TPt d m)),
      0 < h → goodGeom d l N b cfg u B_u G ω →
      fineHoleDirichlet d l (B_u ω) (w_u ω) ≤ 2 * h / β →
      coarseMean d m (coarseExt d l N b (by omega) cfg u B_u G w_u ω) ≤ h / 8 →
      S ⊆ coarseBox d m z_Q s_Q →
      (∀ z ∈ S, h / 4 ≤ coarseExt d l N b (by omega) cfg u B_u G w_u ω z) →
      (S.card : ℝ) / (s_Q : ℝ) ^ d ≤
        C_12 d β * (KQ ω / (h * (s_Q : ℝ) ^ ((d : ℤ) - 2))) ^ ((1 : ℝ) / (1 - 3 / (2 * (d : ℝ))))) := by
  intro hbM
  refine ⟨fun r => K_Q_moment_bound_Q11 hd hβ hb hN hL hM0 hp0 hp_le w hw_nn hw_sum cfg hcfg_marg G u B_u hsparse_B z_Q hs1 r,
    fun ω S hgood hS => multiSource_weighted_energy_Q11 hd hbM hL cfg u B_u G hgood z_Q hs1 hsm hS,
    fun w_u h ω S hh hgood hdir hmean hS hShi => coarse_density_bound_Q12 hd hbM hL hh hβ cfg u B_u G w_u hgood hdir hmean z_Q hs1 hsm hS hShi⟩

end Conjectures.EdgePublic.TothArcDiscrepancyRate.CoarseCapacity
