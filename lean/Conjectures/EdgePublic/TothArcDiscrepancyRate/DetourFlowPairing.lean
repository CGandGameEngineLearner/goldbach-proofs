import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowBounds

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowPairing

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
  (ZPt linfDist boxZ linfDist_self linfDist_comm linfDist_triangle mem_boxZ_iff card_boxZ)
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowBounds

/-!
# Section 4.2 Energy and Pairing Bounds: Equations (14)-(16) and Sparse Total Flow Energy

Pure Mathlib finite-sum formalization importing `DetourFlowBounds`:
1. Single-flow energy `single_flow_energy_eq14` and unit corollary `single_flow_energy_unit`.
2. Cross-flow inner product `cross_flow_inner_eq15`.
3. Multi-flow pairing `multi_flow_pairing_eq16`.
4. Sparse total flow energy `sparse_total_flow_energy`.
-/

/-! ## Section 1: Single-Flow Energy (eq 14) -/

noncomputable def C14 (d : ℕ) : ℝ :=
  2 * (d : ℝ) * (C_near d) ^ 2 * C_conv d * (8 * (4 : ℝ) ^ d + 1) +
    (d : ℝ) * (C_far d) ^ 2 * C_Z d * ((4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1))

lemma C14_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C14 d := by
  unfold C14; have := C_near_pos hd; have := C_conv_pos d; have := C_far_pos d; have := C_Z_pos d; positivity

open Classical in
theorem single_flow_energy_eq14 {Ω : Type*} [Fintype Ω] {d l A s : ℕ} (hd : 3 ≤ d)
    (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3) (hs1 : 1 ≤ s) (hsA : s ≤ A)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p C0 : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d) (hC0 : 0 ≤ C0)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x : X d l) (lam : Ω → X d l → ℝ)
    (hlam_nn : ∀ ω z, 0 ≤ lam ω z) (hlam_sum : ∀ ω, ∑ z : X d l, lam ω z ≤ 1)
    (hlam_linf : ∀ ω z, lam ω z ≤ C0 * (s : ℝ) ^ (-(d : ℤ))) :
    let J := fun ω => torusDetourFlow d l A hd x (B ω) (lam ω)
    ∑ ω : Ω, w ω * (if G ω then ∑ e : X d l × Fin d, (J ω e) ^ 2 else 0) ≤
      C14 d * (1 + C0 ^ 2) * (s : ℝ) ^ ((2 : ℤ) - d) := by
  classical
  dsimp only
  set J := fun ω => torusDetourFlow d l A hd x (B ω) (lam ω)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd2_np : (2 : ℝ) - (d : ℝ) ≤ 0 := by have : (3 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd); linarith
  have hs_zpow : (s : ℝ) ^ ((2 : ℤ) - d) = (s : ℝ) ^ (2 - (d : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  let NearU : Finset (X d l) := univ.filter (fun u => torusDist d (l + 3) x u ≤ 4 * A)
  let FarU : Finset (X d l) := univ.filter (fun u => 4 * A < torusDist d (l + 3) x u ∧ torusDist d (l + 3) x u ≤ (l + 3) / 5)
  have hnear : ∀ ω : Ω, ∑ u ∈ NearU, ∑ j : Fin d, (J ω (u, j)) ^ 2 ≤
      ((d : ℝ) * (C_near d) ^ 2 * C_conv d * (8 * (4 : ℝ) ^ d + 1)) * (1 + C0) * (s : ℝ) ^ (2 - (d : ℝ)) := fun ω => by
    by_cases hreg : isRegularAt d l A x (B ω)
    · set BL := liftBlocked d l x (B ω)
      let μ : ZPt d → ℝ := fun y => if y ∈ boxZ d 0 A \ BL then lam ω (projPt d l x y) else 0
      have hμ_nn : ∀ y, 0 ≤ μ y := fun y => by dsimp only [μ]; split_ifs; exact hlam_nn ω _; exact le_rfl
      have hμ_sum : ∑ y ∈ boxZ d 0 A, μ y ≤ 1 := by
        calc ∑ y ∈ boxZ d 0 A, μ y = ∑ y ∈ boxZ d 0 A \ BL, lam ω (projPt d l x y) := by
              rw [← sum_filter]; refine sum_congr (by ext y; simp) (fun _ _ => rfl)
          _ ≤ 1 := sum_lam_boxZ_le_one hL x (B ω) (lam ω) (hlam_nn ω) (hlam_sum ω)
      have hμ_linf : ∀ y, μ y ≤ C0 * (s : ℝ) ^ (-(d : ℤ)) := fun y => by
        dsimp only [μ]; split_ifs
        · exact hlam_linf ω _
        · positivity
      have hpt : ∀ u ∈ NearU, ∀ j : Fin d, (J ω (u, j)) ^ 2 ≤
          (C_near d) ^ 2 * ∑ y₁ ∈ boxZ d 0 A, ∑ y₂ ∈ boxZ d 0 A,
            μ y₁ * μ y₂ * ((1 + (linfDist (liftPt d l x u) y₁ : ℝ)) ^ (1 - (d : ℝ)) *
              (1 + (linfDist (liftPt d l x u) y₂ : ℝ)) ^ (1 - (d : ℝ))) := fun u hu j => by
        have hu4 : linfDist 0 (liftPt d l x u) ≤ 4 * A := by rw [linfDist_zero_liftPt]; exact (mem_filter.mp hu).2
        have hu5 : linfDist 0 (liftPt d l x u) ≤ (l + 3) / 5 := by omega
        have habs : |J ω (u, j)| ≤ C_near d * ∑ y ∈ boxZ d 0 A, μ y * (1 + (linfDist (liftPt d l x u) y : ℝ)) ^ (1 - (d : ℝ)) := by
          simp only [J, torusDetourFlow, hreg, hu5, ↓reduceIte, abs_mul, abs_of_nonneg (radCutoff_nonneg _ _ _)]
          have h1 : radCutoff d (l + 3) (liftPt d l x u) ≤ 1 := radCutoff_le_one _ _ _
          have h2 : |liftSuperposedFlow d l A hd x (B ω) (lam ω) (liftPt d l x u, j)| ≤
              C_near d * ∑ y ∈ boxZ d 0 A, μ y * (1 + (linfDist (liftPt d l x u) y : ℝ)) ^ (1 - (d : ℝ)) := by
            unfold liftSuperposedFlow
            rw [mul_sum]
            calc |∑ y ∈ boxZ d 0 A \ BL, lam ω (projPt d l x y) * detourUnitFlow d (by omega) BL y (liftPt d l x u, j)|
                ≤ ∑ y ∈ boxZ d 0 A \ BL, lam ω (projPt d l x y) *
                    (C_near d * (1 + (linfDist (liftPt d l x u) y : ℝ)) ^ (1 - (d : ℝ))) :=
                  (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun y hy => by
                    rw [abs_mul, abs_of_nonneg (hlam_nn ω _)]
                    exact mul_le_mul_of_nonneg_left
                      (detourUnitFlow_near_bound hd hA x (B ω) hreg (mem_sdiff.mp hy).1 hu4) (hlam_nn ω _)))
              _ = ∑ y ∈ boxZ d 0 A \ BL, C_near d * (μ y * (1 + (linfDist (liftPt d l x u) y : ℝ)) ^ (1 - (d : ℝ))) :=
                  sum_congr rfl (fun y hy => by simp only [μ, hy, ↓reduceIte]; ring)
              _ ≤ ∑ y ∈ boxZ d 0 A, C_near d * (μ y * (1 + (linfDist (liftPt d l x u) y : ℝ)) ^ (1 - (d : ℝ))) :=
                  sum_le_sum_of_subset_of_nonneg sdiff_subset (fun y _ _ =>
                    mul_nonneg (le_of_lt (C_near_pos hd)) (mul_nonneg (hμ_nn y) (Real.rpow_nonneg (by positivity) _)))
          exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (by simpa using h2)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hexp : (∑ y ∈ boxZ d 0 A, μ y * (1 + (linfDist (liftPt d l x u) y : ℝ)) ^ (1 - (d : ℝ))) ^ 2 =
            ∑ y₁ ∈ boxZ d 0 A, ∑ y₂ ∈ boxZ d 0 A,
              μ y₁ * μ y₂ * ((1 + (linfDist (liftPt d l x u) y₁ : ℝ)) ^ (1 - (d : ℝ)) *
                (1 + (linfDist (liftPt d l x u) y₂ : ℝ)) ^ (1 - (d : ℝ))) := by
          rw [sq, sum_mul]
          exact sum_congr rfl (fun y₁ _ => by rw [mul_sum]; exact sum_congr rfl (fun y₂ _ => by ring))
        rw [sq_abs, mul_pow, hexp] at hsq; exact hsq
      have hinjU : Set.InjOn (liftPt d l x) (NearU : Set (X d l)) := fun a _ b _ hab => by
        rw [← projPt_liftPt d l x a, ← projPt_liftPt d l x b, hab]
      have hconv : ∀ y₁ y₂ : ZPt d,
          ∑ u ∈ NearU, (1 + (linfDist (liftPt d l x u) y₁ : ℝ)) ^ (1 - (d : ℝ)) *
            (1 + (linfDist (liftPt d l x u) y₂ : ℝ)) ^ (1 - (d : ℝ)) ≤
          C_conv d * (1 + (linfDist y₁ y₂ : ℝ)) ^ (2 - (d : ℝ)) := fun y₁ y₂ => by
        have heq := sum_image (f := fun z : ZPt d =>
          (1 + (linfDist z y₁ : ℝ)) ^ (1 - (d : ℝ)) * (1 + (linfDist z y₂ : ℝ)) ^ (1 - (d : ℝ))) hinjU
        rw [← heq]
        exact riesz_conv_Z hd (NearU.image (liftPt d l x)) y₁ y₂
      have hinner_y : ∀ y₁ ∈ boxZ d 0 A,
          ∑ y₂ ∈ boxZ d 0 A, μ y₂ * (1 + (linfDist y₁ y₂ : ℝ)) ^ (2 - (d : ℝ)) ≤
            (8 * (4 : ℝ) ^ d + 1) * (1 + C0) * (s : ℝ) ^ (2 - (d : ℝ)) := fun y₁ _ => by
        rw [← sum_filter_add_sum_filter_not (boxZ d 0 A) (fun y₂ => linfDist y₁ y₂ ≤ s)]
        have hp1 : ∑ y₂ ∈ (boxZ d 0 A).filter (fun y₂ => linfDist y₁ y₂ ≤ s),
              μ y₂ * (1 + (linfDist y₁ y₂ : ℝ)) ^ (2 - (d : ℝ)) ≤
            8 * (4 : ℝ) ^ d * C0 * (s : ℝ) ^ (2 - (d : ℝ)) := by
          have h1s : (1 + (s : ℝ)) ^ 2 ≤ 4 * (s : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
            nlinarith
          have hspow : (s : ℝ) ^ (-(d : ℤ)) * (s : ℝ) ^ 2 = (s : ℝ) ^ (2 - (d : ℝ)) := by
            rw [← Real.rpow_intCast (s : ℝ), Int.cast_neg, Int.cast_natCast, ← Real.rpow_two (s : ℝ),
              ← Real.rpow_add hs_pos]; congr 1; ring
          calc _ ≤ ∑ y₂ ∈ (boxZ d 0 A).filter (fun y₂ => linfDist y₁ y₂ ≤ s),
                  (C0 * (s : ℝ) ^ (-(d : ℤ))) * (1 + (linfDist y₁ y₂ : ℝ)) ^ (2 - (d : ℝ)) :=
                sum_le_sum (fun y₂ _ => mul_le_mul_of_nonneg_right (hμ_linf y₂) (Real.rpow_nonneg (by positivity) _))
            _ = (C0 * (s : ℝ) ^ (-(d : ℤ))) * ∑ y₂ ∈ (boxZ d 0 A).filter (fun y₂ => linfDist y₁ y₂ ≤ s),
                  (1 + (linfDist y₁ y₂ : ℝ)) ^ (2 - (d : ℝ)) := (mul_sum _ _ _).symm
            _ ≤ (C0 * (s : ℝ) ^ (-(d : ℤ))) * (2 * (4 : ℝ) ^ d * (1 + (s : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left (sum_boxZ_inner_two_le hd y₁ (boxZ d 0 A) s) (by positivity)
            _ ≤ (C0 * (s : ℝ) ^ (-(d : ℤ))) * (2 * (4 : ℝ) ^ d * (4 * (s : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1s (by positivity)) (by positivity)
            _ = 8 * (4 : ℝ) ^ d * C0 * ((s : ℝ) ^ (-(d : ℤ)) * (s : ℝ) ^ 2) := by ring
            _ = _ := by rw [hspow]
        have hp2 : ∑ y₂ ∈ (boxZ d 0 A).filter (fun y₂ => ¬ linfDist y₁ y₂ ≤ s),
              μ y₂ * (1 + (linfDist y₁ y₂ : ℝ)) ^ (2 - (d : ℝ)) ≤ (s : ℝ) ^ (2 - (d : ℝ)) := by
          calc _ ≤ ∑ y₂ ∈ (boxZ d 0 A).filter (fun y₂ => ¬ linfDist y₁ y₂ ≤ s), μ y₂ * (s : ℝ) ^ (2 - (d : ℝ)) :=
                sum_le_sum (fun y₂ hy₂ => mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hs_pos (by
                    have hgt : s < linfDist y₁ y₂ := lt_of_not_ge (mem_filter.mp hy₂).2
                    exact_mod_cast (show s ≤ 1 + linfDist y₁ y₂ by omega)) hd2_np) (hμ_nn y₂))
            _ = (∑ y₂ ∈ (boxZ d 0 A).filter (fun y₂ => ¬ linfDist y₁ y₂ ≤ s), μ y₂) * (s : ℝ) ^ (2 - (d : ℝ)) := (sum_mul _ _ _).symm
            _ ≤ 1 * (s : ℝ) ^ (2 - (d : ℝ)) := mul_le_mul_of_nonneg_right
                ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => hμ_nn y)).trans hμ_sum)
                (Real.rpow_nonneg (le_of_lt hs_pos) _)
            _ = _ := one_mul _
        have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ d := by positivity
        have hsp_nn : 0 ≤ (s : ℝ) ^ (2 - (d : ℝ)) := Real.rpow_nonneg (le_of_lt hs_pos) _
        nlinarith
      calc ∑ u ∈ NearU, ∑ j : Fin d, (J ω (u, j)) ^ 2
          ≤ ∑ u ∈ NearU, ∑ _j : Fin d, (C_near d) ^ 2 * ∑ y₁ ∈ boxZ d 0 A, ∑ y₂ ∈ boxZ d 0 A,
              μ y₁ * μ y₂ * ((1 + (linfDist (liftPt d l x u) y₁ : ℝ)) ^ (1 - (d : ℝ)) *
                (1 + (linfDist (liftPt d l x u) y₂ : ℝ)) ^ (1 - (d : ℝ))) :=
            sum_le_sum (fun u hu => sum_le_sum (fun j _ => hpt u hu j))
        _ = (d : ℝ) * (C_near d) ^ 2 * ∑ y₁ ∈ boxZ d 0 A, ∑ y₂ ∈ boxZ d 0 A, μ y₁ * μ y₂ *
              ∑ u ∈ NearU, (1 + (linfDist (liftPt d l x u) y₁ : ℝ)) ^ (1 - (d : ℝ)) *
                (1 + (linfDist (liftPt d l x u) y₂ : ℝ)) ^ (1 - (d : ℝ)) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_sum, ← mul_sum, ← mul_assoc]; congr 1
            rw [sum_comm]; refine sum_congr rfl (fun y₁ _ => ?_)
            rw [sum_comm]; exact sum_congr rfl (fun y₂ _ => (mul_sum _ _ _).symm)
        _ ≤ (d : ℝ) * (C_near d) ^ 2 * ∑ y₁ ∈ boxZ d 0 A, ∑ y₂ ∈ boxZ d 0 A,
              μ y₁ * μ y₂ * (C_conv d * (1 + (linfDist y₁ y₂ : ℝ)) ^ (2 - (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_le_sum (fun y₁ _ => sum_le_sum (fun y₂ _ =>
              mul_le_mul_of_nonneg_left (hconv y₁ y₂) (mul_nonneg (hμ_nn y₁) (hμ_nn y₂))))) (by positivity)
        _ = (d : ℝ) * (C_near d) ^ 2 * C_conv d *
              ∑ y₁ ∈ boxZ d 0 A, μ y₁ * ∑ y₂ ∈ boxZ d 0 A, μ y₂ * (1 + (linfDist y₁ y₂ : ℝ)) ^ (2 - (d : ℝ)) := by
            have h1 : ∀ y₁ : ZPt d, ∑ y₂ ∈ boxZ d 0 A, μ y₁ * μ y₂ * (C_conv d * (1 + (linfDist y₁ y₂ : ℝ)) ^ (2 - (d : ℝ))) =
                C_conv d * (μ y₁ * ∑ y₂ ∈ boxZ d 0 A, μ y₂ * (1 + (linfDist y₁ y₂ : ℝ)) ^ (2 - (d : ℝ))) := fun y₁ => by
              rw [mul_sum, mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
            simp_rw [h1, ← mul_sum]; ring
        _ ≤ (d : ℝ) * (C_near d) ^ 2 * C_conv d *
              ∑ y₁ ∈ boxZ d 0 A, μ y₁ * ((8 * (4 : ℝ) ^ d + 1) * (1 + C0) * (s : ℝ) ^ (2 - (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_le_sum (fun y₁ hy₁ =>
              mul_le_mul_of_nonneg_left (hinner_y y₁ hy₁) (hμ_nn y₁))) (by have := C_conv_pos d; positivity)
        _ = ((d : ℝ) * (C_near d) ^ 2 * C_conv d * (8 * (4 : ℝ) ^ d + 1)) * (1 + C0) * (s : ℝ) ^ (2 - (d : ℝ)) *
              ∑ y₁ ∈ boxZ d 0 A, μ y₁ := by rw [← sum_mul]; ring
        _ ≤ _ := by
            have hCnn : 0 ≤ ((d : ℝ) * (C_near d) ^ 2 * C_conv d * (8 * (4 : ℝ) ^ d + 1)) * (1 + C0) * (s : ℝ) ^ (2 - (d : ℝ)) :=
              mul_nonneg (mul_nonneg (by have := C_conv_pos d; positivity) (by linarith)) (Real.rpow_nonneg (le_of_lt hs_pos) _)
            nlinarith
    · have h0 : ∑ u ∈ NearU, ∑ j : Fin d, (J ω (u, j)) ^ 2 = 0 :=
        sum_eq_zero (fun u _ => sum_eq_zero (fun j _ => by simp [J, torusDetourFlow, hreg]))
      rw [h0]; have := C_conv_pos d; exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.rpow_nonneg (le_of_lt hs_pos) _)
  have hfar : ∑ ω : Ω, w ω * (if G ω then ∑ u ∈ FarU, ∑ j : Fin d, (J ω (u, j)) ^ 2 else 0) ≤
      ((d : ℝ) * (C_far d) ^ 2 * C_Z d * ((4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1))) * (s : ℝ) ^ (2 - (d : ℝ)) := by
    have hswap : ∑ ω : Ω, w ω * (if G ω then ∑ u ∈ FarU, ∑ j : Fin d, (J ω (u, j)) ^ 2 else 0) =
        ∑ u ∈ FarU, ∑ j : Fin d, ∑ ω : Ω, w ω * (if G ω then (J ω (u, j)) ^ 2 else 0) := by
      have h1 : ∀ ω : Ω, w ω * (if G ω then ∑ u ∈ FarU, ∑ j : Fin d, (J ω (u, j)) ^ 2 else 0) =
          ∑ u ∈ FarU, ∑ j : Fin d, w ω * (if G ω then (J ω (u, j)) ^ 2 else 0) := fun ω => by
        by_cases hG : G ω
        · simp only [hG, ↓reduceIte, mul_sum]
        · simp [hG]
      simp_rw [h1]; rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
    rw [hswap]
    have hinjF : Set.InjOn (liftPt d l x) (FarU : Set (X d l)) := fun a _ b _ hab => by
      rw [← projPt_liftPt d l x a, ← projPt_liftPt d l x b, hab]
    have hshell : ∑ u ∈ FarU, (1 + (torusDist d (l + 3) x u : ℝ)) ^ (2 - 2 * (d : ℝ)) ≤
        (4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * (s : ℝ) ^ (2 - (d : ℝ)) := by
      have hsub : FarU.image (liftPt d l x) ⊆ (boxZ d 0 ((l + 3) / 5)).filter (fun z => 4 * A ≤ linfDist 0 z) := fun z hz => by
        rcases mem_image.mp hz with ⟨u, hu, rfl⟩
        rcases (mem_filter.mp hu).2 with ⟨hgt, hle⟩
        rw [mem_filter, mem_boxZ_iff, linfDist_zero_liftPt]; exact ⟨hle, by omega⟩
      have hrew : ∑ u ∈ FarU, (1 + (torusDist d (l + 3) x u : ℝ)) ^ (2 - 2 * (d : ℝ)) =
          ∑ z ∈ FarU.image (liftPt d l x), (1 + (linfDist 0 z : ℝ)) ^ (2 - 2 * (d : ℝ)) := by
        rw [sum_image hinjF]; exact sum_congr rfl (fun u _ => by rw [linfDist_zero_liftPt])
      rw [hrew]
      have h1 := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (by positivity) _)).trans
        (sum_boxZ_outer_sq_le hd 0 (boxZ d 0 ((l + 3) / 5)) (4 * A))
      have h2 : (1 + ((4 * A : ℕ) : ℝ)) ^ (2 - (d : ℝ)) ≤ (s : ℝ) ^ (2 - (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hs_pos (by exact_mod_cast (show s ≤ 1 + 4 * A by omega)) hd2_np
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc ∑ u ∈ FarU, ∑ j : Fin d, ∑ ω : Ω, w ω * (if G ω then (J ω (u, j)) ^ 2 else 0)
        ≤ ∑ u ∈ FarU, ∑ _j : Fin d, (C_far d) ^ 2 * C_Z d * (1 + (torusDist d (l + 3) x u : ℝ)) ^ (2 - 2 * (d : ℝ)) :=
          sum_le_sum (fun u hu => sum_le_sum (fun j _ =>
            torusDetourFlow_far_sq_exp hd hA hL w hw_nn hw_sum G B hp0 hp hsparse x lam hlam_nn hlam_sum
              (by have := (mem_filter.mp hu).2.1; omega) j))
      _ = (d : ℝ) * (C_far d) ^ 2 * C_Z d * ∑ u ∈ FarU, (1 + (torusDist d (l + 3) x u : ℝ)) ^ (2 - 2 * (d : ℝ)) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ (d : ℝ) * (C_far d) ^ 2 * C_Z d * ((4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * (s : ℝ) ^ (2 - (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hshell (by have := C_Z_pos d; positivity)
      _ = _ := by ring
  have hsplit_e : ∀ ω : Ω, ∑ e : X d l × Fin d, (J ω e) ^ 2 =
      (∑ u ∈ NearU, ∑ j : Fin d, (J ω (u, j)) ^ 2) + ∑ u ∈ FarU, ∑ j : Fin d, (J ω (u, j)) ^ 2 := fun ω => by
    rw [Fintype.sum_prod_type]
    have hdisj : Disjoint NearU FarU := disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    rw [← sum_union hdisj]
    symm; refine sum_subset (subset_univ _) (fun u _ hnot => sum_eq_zero (fun j _ => ?_))
    have hgt : (l + 3) / 5 < torusDist d (l + 3) x u := by
      by_contra hle; apply hnot; rw [mem_union]
      by_cases h4 : torusDist d (l + 3) x u ≤ 4 * A
      · exact Or.inl (mem_filter.mpr ⟨mem_univ u, h4⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ u, by omega, by omega⟩)
    have hJ0 : J ω (u, j) = 0 := by
      simp only [J, torusDetourFlow]; split_ifs with _ hz
      · exfalso; rw [linfDist_zero_liftPt] at hz; omega
      · rfl
      · rfl
    rw [hJ0, zero_pow (by norm_num : 2 ≠ 0)]
  have hnear_exp : ∑ ω : Ω, w ω * (if G ω then ∑ u ∈ NearU, ∑ j : Fin d, (J ω (u, j)) ^ 2 else 0) ≤
      ((d : ℝ) * (C_near d) ^ 2 * C_conv d * (8 * (4 : ℝ) ^ d + 1)) * (1 + C0) * (s : ℝ) ^ (2 - (d : ℝ)) := by
    calc _ ≤ ∑ ω : Ω, w ω * (((d : ℝ) * (C_near d) ^ 2 * C_conv d * (8 * (4 : ℝ) ^ d + 1)) * (1 + C0) * (s : ℝ) ^ (2 - (d : ℝ))) :=
          sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (by
            split_ifs
            · exact hnear ω
            · have := C_conv_pos d; exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.rpow_nonneg (le_of_lt hs_pos) _))
            (hw_nn ω))
      _ = (∑ ω : Ω, w ω) * _ := (sum_mul _ _ _).symm
      _ = _ := by rw [hw_sum, one_mul]
  have htot_eq : ∑ ω : Ω, w ω * (if G ω then ∑ e : X d l × Fin d, (J ω e) ^ 2 else 0) =
      (∑ ω : Ω, w ω * (if G ω then ∑ u ∈ NearU, ∑ j : Fin d, (J ω (u, j)) ^ 2 else 0)) +
      ∑ ω : Ω, w ω * (if G ω then ∑ u ∈ FarU, ∑ j : Fin d, (J ω (u, j)) ^ 2 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun ω _ => by rw [hsplit_e ω]; split_ifs <;> ring)
  rw [htot_eq, hs_zpow]
  have hC0_le : 1 + C0 ≤ 2 * (1 + C0 ^ 2) := by nlinarith [sq_nonneg (C0 - 1)]
  have h1C0 : (1 : ℝ) ≤ 1 + C0 ^ 2 := by nlinarith [sq_nonneg C0]
  have hsp_nn : 0 ≤ (s : ℝ) ^ (2 - (d : ℝ)) := Real.rpow_nonneg (le_of_lt hs_pos) _
  set K1 : ℝ := (d : ℝ) * (C_near d) ^ 2 * C_conv d * (8 * (4 : ℝ) ^ d + 1)
  set K2 : ℝ := (d : ℝ) * (C_far d) ^ 2 * C_Z d * ((4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1))
  have hK1_nn : 0 ≤ K1 := by dsimp only [K1]; have := C_conv_pos d; positivity
  have hK2_nn : 0 ≤ K2 := by dsimp only [K2]; have := C_Z_pos d; positivity
  have hC14 : C14 d = 2 * K1 + K2 := by unfold C14; dsimp only [K1, K2]; ring
  rw [hC14]
  have h1 : K1 * (1 + C0) * (s : ℝ) ^ (2 - (d : ℝ)) ≤ 2 * K1 * (1 + C0 ^ 2) * (s : ℝ) ^ (2 - (d : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hC0_le hK1_nn]
  have h2 : K2 * (s : ℝ) ^ (2 - (d : ℝ)) ≤ K2 * (1 + C0 ^ 2) * (s : ℝ) ^ (2 - (d : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left h1C0 hK2_nn]
  linarith

noncomputable def C14' (d : ℕ) : ℝ := 2 * C14 d

lemma C14'_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C14' d := mul_pos (by norm_num) (C14_pos hd)

open Classical in
theorem single_flow_energy_unit {Ω : Type*} [Fintype Ω] {d l A : ℕ} (hd : 3 ≤ d)
    (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x : X d l) (lam : Ω → X d l → ℝ)
    (hlam_nn : ∀ ω z, 0 ≤ lam ω z) (hlam_sum : ∀ ω, ∑ z : X d l, lam ω z ≤ 1) :
    let J := fun ω => torusDetourFlow d l A hd x (B ω) (lam ω)
    ∑ ω : Ω, w ω * (if G ω then ∑ e : X d l × Fin d, (J ω e) ^ 2 else 0) ≤ C14' d := by
  have hA1 : 1 ≤ A := by unfold A0 at hA; omega
  have hlinf : ∀ ω z, lam ω z ≤ 1 * ((1 : ℕ) : ℝ) ^ (-(d : ℤ)) := fun ω z => by
    simp only [Nat.cast_one, one_zpow, mul_one]
    exact (single_le_sum (f := lam ω) (fun u _ => hlam_nn ω u) (mem_univ z)).trans (hlam_sum ω)
  have h := single_flow_energy_eq14 hd hA hL le_rfl hA1 w hw_nn hw_sum G B hp0 hp zero_le_one
    hsparse x lam hlam_nn hlam_sum hlinf
  simp only [Nat.cast_one, one_pow, one_zpow, mul_one] at h
  unfold C14'; linarith

/-! ## Section 2: Cross-Flow Inner Product (eq 15) -/

noncomputable def K15_near (d : ℕ) : ℝ :=
  Real.sqrt (C14' d * (d : ℝ) * (9 : ℝ) ^ d * (C_far d) ^ 2 * C_Z d * (3 / 2 : ℝ) ^ (2 * d - 2))

noncomputable def C15 (d : ℕ) : ℝ :=
  max ((d : ℝ) * (C_far d) ^ 2 * C_Z d * C_conv d) (2 * K15_near d)

lemma K15_near_pos {d : ℕ} (hd : 3 ≤ d) : 0 < K15_near d := by
  unfold K15_near; apply Real.sqrt_pos.mpr
  have := C14'_pos hd; have := C_far_pos d; have := C_Z_pos d; positivity

lemma C15_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C15 d :=
  lt_of_lt_of_le (by have := C_far_pos d; have := C_Z_pos d; have := C_conv_pos d; positivity) (le_max_left _ _)

open Classical in
private lemma cross_near_piece {Ω : Type*} [Fintype Ω] {d l A : ℕ} (hd : 3 ≤ d)
    (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x₁ x₂ : X d l) (hsep : 12 * A < torusDist d (l + 3) x₁ x₂)
    (lam₁ lam₂ : Ω → X d l → ℝ)
    (hlam₁_nn : ∀ ω z, 0 ≤ lam₁ ω z) (hlam₁_sum : ∀ ω, ∑ z : X d l, lam₁ ω z ≤ 1)
    (hlam₂_nn : ∀ ω z, 0 ≤ lam₂ ω z) (hlam₂_sum : ∀ ω, ∑ z : X d l, lam₂ ω z ≤ 1) :
    let J₁ := fun ω => torusDetourFlow d l A hd x₁ (B ω) (lam₁ ω)
    let J₂ := fun ω => torusDetourFlow d l A hd x₂ (B ω) (lam₂ ω)
    let R₁ : Finset (X d l) := univ.filter (fun u => torusDist d (l + 3) x₁ u ≤ 4 * A)
    ∑ ω : Ω, w ω * (if G ω then |∑ u ∈ R₁, ∑ k : Fin d, J₁ ω (u, k) * J₂ ω (u, k)| else 0) ≤
      K15_near d * (A : ℝ) ^ ((d : ℝ) / 2) * (torusDist d (l + 3) x₁ x₂ : ℝ) ^ ((1 : ℤ) - d) := by
  classical
  have : NeZero (l + 3) := neZero_add_three l
  dsimp only
  set J₁ := fun ω => torusDetourFlow d l A hd x₁ (B ω) (lam₁ ω)
  set J₂ := fun ω => torusDetourFlow d l A hd x₂ (B ω) (lam₂ ω)
  set R₁ : Finset (X d l) := univ.filter (fun u => torusDist d (l + 3) x₁ u ≤ 4 * A)
  set u₁₂ : ℕ := torusDist d (l + 3) x₁ x₂
  have hApos : 1 ≤ A := by unfold A0 at hA; omega
  have hu_pos : (0 : ℝ) < (u₁₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ ω : Ω, |∑ u ∈ R₁, ∑ k : Fin d, J₁ ω (u, k) * J₂ ω (u, k)| ≤
      Real.sqrt (∑ e : X d l × Fin d, (J₁ ω e) ^ 2) *
        Real.sqrt (∑ u ∈ R₁, ∑ k : Fin d, (J₂ ω (u, k)) ^ 2) := fun ω => by
    have hprod : ∑ u ∈ R₁, ∑ k : Fin d, J₁ ω (u, k) * J₂ ω (u, k) =
        ∑ e ∈ R₁ ×ˢ (univ : Finset (Fin d)), J₁ ω e * J₂ ω e :=
      (sum_product R₁ univ (f := fun e : X d l × Fin d => J₁ ω e * J₂ ω e)).symm
    have hsq1 : ∑ e ∈ R₁ ×ˢ (univ : Finset (Fin d)), (J₁ ω e) ^ 2 ≤ ∑ e : X d l × Fin d, (J₁ ω e) ^ 2 :=
      sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    have hsq2 : ∑ e ∈ R₁ ×ˢ (univ : Finset (Fin d)), (J₂ ω e) ^ 2 = ∑ u ∈ R₁, ∑ k : Fin d, (J₂ ω (u, k)) ^ 2 :=
      sum_product R₁ univ _
    have hcs := sum_mul_sq_le_sq_mul_sq (R₁ ×ˢ (univ : Finset (Fin d))) (J₁ ω) (J₂ ω)
    rw [← hprod, hsq2] at hcs
    have hle : (∑ u ∈ R₁, ∑ k : Fin d, J₁ ω (u, k) * J₂ ω (u, k)) ^ 2 ≤
        (∑ e : X d l × Fin d, (J₁ ω e) ^ 2) * (∑ u ∈ R₁, ∑ k : Fin d, (J₂ ω (u, k)) ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_right hsq1 (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))))
    rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  have hE1 : ∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ e : X d l × Fin d, (J₁ ω e) ^ 2)) ^ 2 else 0) ≤ C14' d := by
    have hrew : ∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ e : X d l × Fin d, (J₁ ω e) ^ 2)) ^ 2 else 0) =
        ∑ ω : Ω, w ω * (if G ω then ∑ e : X d l × Fin d, (J₁ ω e) ^ 2 else 0) :=
      sum_congr rfl (fun ω _ => by
        by_cases hG : G ω
        · simp only [hG, ↓reduceIte, Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
        · simp [hG])
    rw [hrew]; exact single_flow_energy_unit hd hA hL w hw_nn hw_sum G B hp0 hp hsparse x₁ lam₁ hlam₁_nn hlam₁_sum
  have hE2 : ∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ u ∈ R₁, ∑ k : Fin d, (J₂ ω (u, k)) ^ 2)) ^ 2 else 0) ≤
      ((d : ℝ) * (9 : ℝ) ^ d * (C_far d) ^ 2 * C_Z d * (3 / 2 : ℝ) ^ (2 * d - 2)) *
        ((A : ℝ) ^ d * (u₁₂ : ℝ) ^ (2 - 2 * (d : ℝ))) := by
    have hrew : ∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ u ∈ R₁, ∑ k : Fin d, (J₂ ω (u, k)) ^ 2)) ^ 2 else 0) =
        ∑ u ∈ R₁, ∑ k : Fin d, ∑ ω : Ω, w ω * (if G ω then (J₂ ω (u, k)) ^ 2 else 0) := by
      have h1 : ∀ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ u ∈ R₁, ∑ k : Fin d, (J₂ ω (u, k)) ^ 2)) ^ 2 else 0) =
          ∑ u ∈ R₁, ∑ k : Fin d, w ω * (if G ω then (J₂ ω (u, k)) ^ 2 else 0) := fun ω => by
        by_cases hG : G ω
        · simp only [hG, ↓reduceIte, Real.sq_sqrt (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))), mul_sum]
        · simp [hG]
      simp_rw [h1]; rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
    rw [hrew]
    have hR1_card : (R₁.card : ℝ) ≤ (9 : ℝ) ^ d * (A : ℝ) ^ d := by
      have h1 : R₁.card ≤ (univ.filter (fun u : X d l => torusDist d (l + 3) u x₁ ≤ 4 * A)).card :=
        card_le_card (fun u hu => mem_filter.mpr ⟨mem_univ u, by rw [torusDist_comm]; exact (mem_filter.mp hu).2⟩)
      have h2 := h1.trans (card_torusBall_le d (l + 3) x₁ (4 * A))
      have h3 : 2 * (4 * A) + 1 ≤ 9 * A := by omega
      have h4 := h2.trans (Nat.pow_le_pow_left h3 d)
      rw [Nat.mul_pow] at h4; exact_mod_cast h4
    have hterm : ∀ u ∈ R₁, ∀ k : Fin d,
        ∑ ω : Ω, w ω * (if G ω then (J₂ ω (u, k)) ^ 2 else 0) ≤
          (C_far d) ^ 2 * C_Z d * (3 / 2 : ℝ) ^ (2 * d - 2) * (u₁₂ : ℝ) ^ (2 - 2 * (d : ℝ)) := fun u hu k => by
      have hu1 : torusDist d (l + 3) x₁ u ≤ 4 * A := (mem_filter.mp hu).2
      have htri := torusDist_triangle d (l + 3) x₁ u x₂
      rw [torusDist_comm d (l + 3) u x₂] at htri
      have hu2_gt : 3 * A < torusDist d (l + 3) x₂ u := by omega
      have h1 := torusDetourFlow_far_sq_exp hd hA hL w hw_nn hw_sum G B hp0 hp hsparse x₂ lam₂
        hlam₂_nn hlam₂_sum hu2_gt k
      have hdist_ge : (2 / 3 : ℝ) * (u₁₂ : ℝ) ≤ 1 + (torusDist d (l + 3) x₂ u : ℝ) := by
        have : 2 * u₁₂ ≤ 3 * (1 + torusDist d (l + 3) x₂ u) := by omega
        have hR : 2 * (u₁₂ : ℝ) ≤ 3 * (1 + (torusDist d (l + 3) x₂ u : ℝ)) := by exact_mod_cast this
        linarith
      have hnp : (2 : ℝ) - 2 * (d : ℝ) ≤ 0 := by have : (3 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd); linarith
      have hrpow : (1 + (torusDist d (l + 3) x₂ u : ℝ)) ^ (2 - 2 * (d : ℝ)) ≤
          (3 / 2 : ℝ) ^ (2 * d - 2) * (u₁₂ : ℝ) ^ (2 - 2 * (d : ℝ)) := by
        have hp := Real.rpow_le_rpow_of_nonpos (z := 2 - 2 * (d : ℝ)) (by positivity) hdist_ge hnp
        rw [Real.mul_rpow (by norm_num) (le_of_lt hu_pos)] at hp
        have hc : (2 / 3 : ℝ) ^ (2 - 2 * (d : ℝ)) = (3 / 2 : ℝ) ^ (2 * d - 2) := by
          rw [show (2 : ℝ) - 2 * (d : ℝ) = -(((2 * d - 2 : ℕ) : ℝ)) by
                rw [Nat.cast_sub (by omega : 2 ≤ 2 * d), Nat.cast_mul, Nat.cast_ofNat]; ring,
            Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]; norm_num
        rwa [hc] at hp
      exact h1.trans (by
        have := mul_le_mul_of_nonneg_left hrpow (mul_nonneg (sq_nonneg (C_far d)) (le_of_lt (C_Z_pos d)))
        linarith)
    calc ∑ u ∈ R₁, ∑ k : Fin d, ∑ ω : Ω, w ω * (if G ω then (J₂ ω (u, k)) ^ 2 else 0)
        ≤ ∑ _u ∈ R₁, ∑ _k : Fin d,
            (C_far d) ^ 2 * C_Z d * (3 / 2 : ℝ) ^ (2 * d - 2) * (u₁₂ : ℝ) ^ (2 - 2 * (d : ℝ)) :=
          sum_le_sum (fun u hu => sum_le_sum (fun k _ => hterm u hu k))
      _ = (R₁.card : ℝ) * ((d : ℝ) * ((C_far d) ^ 2 * C_Z d * (3 / 2 : ℝ) ^ (2 * d - 2) * (u₁₂ : ℝ) ^ (2 - 2 * (d : ℝ)))) := by
          simp [sum_const, nsmul_eq_mul]
      _ ≤ ((9 : ℝ) ^ d * (A : ℝ) ^ d) *
            ((d : ℝ) * ((C_far d) ^ 2 * C_Z d * (3 / 2 : ℝ) ^ (2 * d - 2) * (u₁₂ : ℝ) ^ (2 - 2 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_right hR1_card (mul_nonneg (Nat.cast_nonneg d)
            (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (C_Z_pos d))) (by positivity))
              (Real.rpow_nonneg (le_of_lt hu_pos) _)))
      _ = _ := by ring
  have hcs_w := weighted_cs_ite w
    (fun ω => Real.sqrt (∑ e : X d l × Fin d, (J₁ ω e) ^ 2))
    (fun ω => Real.sqrt (∑ u ∈ R₁, ∑ k : Fin d, (J₂ ω (u, k)) ^ 2))
    G hw_nn (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  have hsqrt_Au : Real.sqrt ((A : ℝ) ^ d * (u₁₂ : ℝ) ^ (2 - 2 * (d : ℝ))) =
      (A : ℝ) ^ ((d : ℝ) / 2) * (u₁₂ : ℝ) ^ ((1 : ℤ) - d) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (A : ℝ) d, ← Real.rpow_mul (Nat.cast_nonneg A),
      ← Real.rpow_mul (le_of_lt hu_pos), ← Real.rpow_intCast (u₁₂ : ℝ)]
    congr 1
    · congr 1; ring
    · congr 1; push_cast; ring
  calc ∑ ω : Ω, w ω * (if G ω then |∑ u ∈ R₁, ∑ k : Fin d, J₁ ω (u, k) * J₂ ω (u, k)| else 0)
      ≤ ∑ ω : Ω, w ω * (if G ω then
          Real.sqrt (∑ e : X d l × Fin d, (J₁ ω e) ^ 2) *
            Real.sqrt (∑ u ∈ R₁, ∑ k : Fin d, (J₂ ω (u, k)) ^ 2) else 0) :=
        sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (by split_ifs; exact hpt ω; exact le_rfl) (hw_nn ω))
    _ ≤ Real.sqrt (∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ e : X d l × Fin d, (J₁ ω e) ^ 2)) ^ 2 else 0)) *
        Real.sqrt (∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ u ∈ R₁, ∑ k : Fin d, (J₂ ω (u, k)) ^ 2)) ^ 2 else 0)) := hcs_w
    _ ≤ Real.sqrt (C14' d) *
        Real.sqrt (((d : ℝ) * (9 : ℝ) ^ d * (C_far d) ^ 2 * C_Z d * (3 / 2 : ℝ) ^ (2 * d - 2)) *
          ((A : ℝ) ^ d * (u₁₂ : ℝ) ^ (2 - 2 * (d : ℝ)))) :=
        mul_le_mul (Real.sqrt_le_sqrt hE1) (Real.sqrt_le_sqrt hE2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = K15_near d * (A : ℝ) ^ ((d : ℝ) / 2) * (u₁₂ : ℝ) ^ ((1 : ℤ) - d) := by
        rw [Real.sqrt_mul (by have := C_Z_pos d; positivity), hsqrt_Au, ← mul_assoc,
          ← Real.sqrt_mul (le_of_lt (C14'_pos hd))]
        unfold K15_near
        have harg : C14' d * ((d : ℝ) * (9 : ℝ) ^ d * (C_far d) ^ 2 * C_Z d * (3 / 2 : ℝ) ^ (2 * d - 2)) =
            C14' d * (d : ℝ) * (9 : ℝ) ^ d * (C_far d) ^ 2 * C_Z d * (3 / 2 : ℝ) ^ (2 * d - 2) := by ring
        rw [harg, ← mul_assoc]

open Classical in
theorem cross_flow_inner_eq15 {Ω : Type*} [Fintype Ω] {d l A : ℕ} (hd : 3 ≤ d)
    (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x_i x_j : X d l) (hsep : 12 * A < torusDist d (l + 3) x_i x_j)
    (lam_i lam_j : Ω → X d l → ℝ)
    (hlam_i_nn : ∀ ω z, 0 ≤ lam_i ω z) (hlam_i_sum : ∀ ω, ∑ z : X d l, lam_i ω z ≤ 1)
    (hlam_j_nn : ∀ ω z, 0 ≤ lam_j ω z) (hlam_j_sum : ∀ ω, ∑ z : X d l, lam_j ω z ≤ 1) :
    let J_i := fun ω => torusDetourFlow d l A hd x_i (B ω) (lam_i ω)
    let J_j := fun ω => torusDetourFlow d l A hd x_j (B ω) (lam_j ω)
    ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J_i ω e * J_j ω e| else 0) ≤
      C15 d * ((torusDist d (l + 3) x_i x_j : ℝ) ^ ((2 : ℤ) - d) +
        (A : ℝ) ^ ((d : ℝ) / 2) * (torusDist d (l + 3) x_i x_j : ℝ) ^ ((1 : ℤ) - d)) := by
  classical
  have : NeZero (l + 3) := neZero_add_three l
  dsimp only
  set J_i := fun ω => torusDetourFlow d l A hd x_i (B ω) (lam_i ω)
  set J_j := fun ω => torusDetourFlow d l A hd x_j (B ω) (lam_j ω)
  set u_ij : ℕ := torusDist d (l + 3) x_i x_j
  have hApos : 1 ≤ A := by unfold A0 at hA; omega
  have hu_pos : (0 : ℝ) < (u_ij : ℝ) := Nat.cast_pos.mpr (by omega)
  let R1 : Finset (X d l) := univ.filter (fun u => torusDist d (l + 3) x_i u ≤ 4 * A)
  let R2 : Finset (X d l) := univ.filter (fun u => torusDist d (l + 3) x_j u ≤ 4 * A)
  let R3 : Finset (X d l) := univ.filter (fun u => 4 * A < torusDist d (l + 3) x_i u ∧ 4 * A < torusDist d (l + 3) x_j u)
  have hdisj12 : Disjoint R1 R2 := disjoint_filter.mpr (fun u _ h1 h2 => by
    have htri := torusDist_triangle d (l + 3) x_i u x_j
    rw [torusDist_comm d (l + 3) u x_j] at htri; omega)
  have hdisj12_3 : Disjoint (R1 ∪ R2) R3 := disjoint_left.mpr (fun u hu12 hu3 => by
    rcases (mem_filter.mp hu3).2 with ⟨h3i, h3j⟩
    rcases mem_union.mp hu12 with h1 | h2
    · exact absurd (mem_filter.mp h1).2 (by omega)
    · exact absurd (mem_filter.mp h2).2 (by omega))
  have hunion : (R1 ∪ R2) ∪ R3 = univ := by
    ext u; simp only [R1, R2, R3, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases h1 : torusDist d (l + 3) x_i u ≤ 4 * A
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : torusDist d (l + 3) x_j u ≤ 4 * A
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨by omega, by omega⟩
  have hsplit : ∀ ω : Ω, |∑ e : X d l × Fin d, J_i ω e * J_j ω e| ≤
      |∑ u ∈ R1, ∑ k : Fin d, J_i ω (u, k) * J_j ω (u, k)| +
      |∑ u ∈ R2, ∑ k : Fin d, J_j ω (u, k) * J_i ω (u, k)| +
      ∑ u ∈ R3, ∑ k : Fin d, |J_i ω (u, k)| * |J_j ω (u, k)| := fun ω => by
    have hrew : ∑ e : X d l × Fin d, J_i ω e * J_j ω e =
        (∑ u ∈ R1, ∑ k : Fin d, J_i ω (u, k) * J_j ω (u, k)) +
        (∑ u ∈ R2, ∑ k : Fin d, J_j ω (u, k) * J_i ω (u, k)) +
        ∑ u ∈ R3, ∑ k : Fin d, J_i ω (u, k) * J_j ω (u, k) := by
      rw [Fintype.sum_prod_type, ← hunion, sum_union hdisj12_3, sum_union hdisj12]
      congr 2; exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_comm _ _))
    rw [hrew]
    have h1 := abs_add_le
      ((∑ u ∈ R1, ∑ k : Fin d, J_i ω (u, k) * J_j ω (u, k)) + ∑ u ∈ R2, ∑ k : Fin d, J_j ω (u, k) * J_i ω (u, k))
      (∑ u ∈ R3, ∑ k : Fin d, J_i ω (u, k) * J_j ω (u, k))
    have h2 := abs_add_le
      (∑ u ∈ R1, ∑ k : Fin d, J_i ω (u, k) * J_j ω (u, k))
      (∑ u ∈ R2, ∑ k : Fin d, J_j ω (u, k) * J_i ω (u, k))
    have h3 : |∑ u ∈ R3, ∑ k : Fin d, J_i ω (u, k) * J_j ω (u, k)| ≤
        ∑ u ∈ R3, ∑ k : Fin d, |J_i ω (u, k)| * |J_j ω (u, k)| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun u _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ => by rw [abs_mul]))))
    linarith
  have hR1 := cross_near_piece hd hA hL w hw_nn hw_sum G B hp0 hp hsparse x_i x_j hsep
    lam_i lam_j hlam_i_nn hlam_i_sum hlam_j_nn hlam_j_sum
  have hR2 : ∑ ω : Ω, w ω * (if G ω then |∑ u ∈ R2, ∑ k : Fin d, J_j ω (u, k) * J_i ω (u, k)| else 0) ≤
      K15_near d * (A : ℝ) ^ ((d : ℝ) / 2) * (u_ij : ℝ) ^ ((1 : ℤ) - d) := by
    have hsep' : 12 * A < torusDist d (l + 3) x_j x_i := by rw [torusDist_comm]; exact hsep
    have h := cross_near_piece hd hA hL w hw_nn hw_sum G B hp0 hp hsparse x_j x_i hsep'
      lam_j lam_i hlam_j_nn hlam_j_sum hlam_i_nn hlam_i_sum
    rwa [torusDist_comm d (l + 3) x_j x_i] at h
  have hR3 : ∑ ω : Ω, w ω * (if G ω then ∑ u ∈ R3, ∑ k : Fin d, |J_i ω (u, k)| * |J_j ω (u, k)| else 0) ≤
      ((d : ℝ) * (C_far d) ^ 2 * C_Z d * C_conv d) * (u_ij : ℝ) ^ ((2 : ℤ) - d) := by
    have hswap : ∑ ω : Ω, w ω * (if G ω then ∑ u ∈ R3, ∑ k : Fin d, |J_i ω (u, k)| * |J_j ω (u, k)| else 0) =
        ∑ u ∈ R3, ∑ k : Fin d, ∑ ω : Ω, w ω * (if G ω then |J_i ω (u, k)| * |J_j ω (u, k)| else 0) := by
      have h1 : ∀ ω : Ω, w ω * (if G ω then ∑ u ∈ R3, ∑ k : Fin d, |J_i ω (u, k)| * |J_j ω (u, k)| else 0) =
          ∑ u ∈ R3, ∑ k : Fin d, w ω * (if G ω then |J_i ω (u, k)| * |J_j ω (u, k)| else 0) := fun ω => by
        by_cases hG : G ω
        · simp only [hG, ↓reduceIte, mul_sum]
        · simp [hG]
      simp_rw [h1]; rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
    rw [hswap]
    have hpair : ∀ u ∈ R3, ∀ k : Fin d,
        ∑ ω : Ω, w ω * (if G ω then |J_i ω (u, k)| * |J_j ω (u, k)| else 0) ≤
          (C_far d) ^ 2 * C_Z d *
            ((1 + (torusDist d (l + 3) u x_i : ℝ)) ^ (1 - (d : ℝ)) *
              (1 + (torusDist d (l + 3) u x_j : ℝ)) ^ (1 - (d : ℝ))) := fun u hu k => by
      rcases (mem_filter.mp hu).2 with ⟨hui, huj⟩
      have hcs := weighted_cs_ite w (fun ω => |J_i ω (u, k)|) (fun ω => |J_j ω (u, k)|)
        G hw_nn (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
      simp_rw [sq_abs] at hcs
      have hi := torusDetourFlow_far_sq_exp hd hA hL w hw_nn hw_sum G B hp0 hp hsparse x_i lam_i
        hlam_i_nn hlam_i_sum (u := u) (by omega) k
      have hj := torusDetourFlow_far_sq_exp hd hA hL w hw_nn hw_sum G B hp0 hp hsparse x_j lam_j
        hlam_j_nn hlam_j_sum (u := u) (by omega) k
      have hsq_rpow : ∀ r : ℕ, Real.sqrt ((C_far d) ^ 2 * C_Z d * (1 + (r : ℝ)) ^ (2 - 2 * (d : ℝ))) =
          C_far d * Real.sqrt (C_Z d) * (1 + (r : ℝ)) ^ (1 - (d : ℝ)) := fun r => by
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (le_of_lt (C_Z_pos d))),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (C_far_pos d)),
          Real.sqrt_eq_rpow ((1 + (r : ℝ)) ^ (2 - 2 * (d : ℝ))), ← Real.rpow_mul (by positivity)]
        congr 2; ring
      calc _ ≤ Real.sqrt ((C_far d) ^ 2 * C_Z d * (1 + (torusDist d (l + 3) x_i u : ℝ)) ^ (2 - 2 * (d : ℝ))) *
              Real.sqrt ((C_far d) ^ 2 * C_Z d * (1 + (torusDist d (l + 3) x_j u : ℝ)) ^ (2 - 2 * (d : ℝ))) :=
            hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hi) (Real.sqrt_le_sqrt hj)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (C_far d * Real.sqrt (C_Z d) * (1 + (torusDist d (l + 3) x_i u : ℝ)) ^ (1 - (d : ℝ))) *
            (C_far d * Real.sqrt (C_Z d) * (1 + (torusDist d (l + 3) x_j u : ℝ)) ^ (1 - (d : ℝ))) := by
            rw [hsq_rpow, hsq_rpow]
        _ = (C_far d) ^ 2 * (Real.sqrt (C_Z d) * Real.sqrt (C_Z d)) *
            ((1 + (torusDist d (l + 3) u x_i : ℝ)) ^ (1 - (d : ℝ)) *
              (1 + (torusDist d (l + 3) u x_j : ℝ)) ^ (1 - (d : ℝ))) := by
            rw [torusDist_comm d (l + 3) u x_i, torusDist_comm d (l + 3) u x_j]; ring
        _ = _ := by rw [Real.mul_self_sqrt (le_of_lt (C_Z_pos d))]
    have hconv : ∑ u ∈ R3, (1 + (torusDist d (l + 3) u x_i : ℝ)) ^ (1 - (d : ℝ)) *
          (1 + (torusDist d (l + 3) u x_j : ℝ)) ^ (1 - (d : ℝ)) ≤
        C_conv d * (u_ij : ℝ) ^ ((2 : ℤ) - d) := by
      have h1 : ∑ u ∈ R3, (1 + (torusDist d (l + 3) u x_i : ℝ)) ^ (1 - (d : ℝ)) *
            (1 + (torusDist d (l + 3) u x_j : ℝ)) ^ (1 - (d : ℝ)) ≤
          ∑ u : X d l, (1 + (torusDist d (l + 3) u x_i : ℝ)) ^ (1 - (d : ℝ)) *
            (1 + (torusDist d (l + 3) u x_j : ℝ)) ^ (1 - (d : ℝ)) :=
        sum_le_univ_sum_of_nonneg (fun _ => mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
      have h2 := h1.trans (riesz_conv_torus hd x_i x_j)
      have h3 : (1 + (u_ij : ℝ)) ^ (2 - (d : ℝ)) ≤ (u_ij : ℝ) ^ ((2 : ℤ) - d) := by
        rw [← Real.rpow_intCast (u_ij : ℝ)]; push_cast
        have hd2 : (2 : ℝ) - (d : ℝ) ≤ 0 := by have : (3 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd); linarith
        exact Real.rpow_le_rpow_of_nonpos hu_pos (by linarith) hd2
      exact h2.trans (mul_le_mul_of_nonneg_left h3 (le_of_lt (C_conv_pos d)))
    calc ∑ u ∈ R3, ∑ k : Fin d, ∑ ω : Ω, w ω * (if G ω then |J_i ω (u, k)| * |J_j ω (u, k)| else 0)
        ≤ ∑ u ∈ R3, ∑ _k : Fin d, (C_far d) ^ 2 * C_Z d *
            ((1 + (torusDist d (l + 3) u x_i : ℝ)) ^ (1 - (d : ℝ)) *
              (1 + (torusDist d (l + 3) u x_j : ℝ)) ^ (1 - (d : ℝ))) :=
          sum_le_sum (fun u hu => sum_le_sum (fun k _ => hpair u hu k))
      _ = (d : ℝ) * (C_far d) ^ 2 * C_Z d * ∑ u ∈ R3,
            (1 + (torusDist d (l + 3) u x_i : ℝ)) ^ (1 - (d : ℝ)) *
              (1 + (torusDist d (l + 3) u x_j : ℝ)) ^ (1 - (d : ℝ)) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ (d : ℝ) * (C_far d) ^ 2 * C_Z d * (C_conv d * (u_ij : ℝ) ^ ((2 : ℤ) - d)) :=
          mul_le_mul_of_nonneg_left hconv (by have := C_Z_pos d; positivity)
      _ = _ := by ring
  have hsum_split : ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J_i ω e * J_j ω e| else 0) ≤
      (∑ ω : Ω, w ω * (if G ω then |∑ u ∈ R1, ∑ k : Fin d, J_i ω (u, k) * J_j ω (u, k)| else 0)) +
      (∑ ω : Ω, w ω * (if G ω then |∑ u ∈ R2, ∑ k : Fin d, J_j ω (u, k) * J_i ω (u, k)| else 0)) +
      ∑ ω : Ω, w ω * (if G ω then ∑ u ∈ R3, ∑ k : Fin d, |J_i ω (u, k)| * |J_j ω (u, k)| else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum (fun ω _ => ?_)
    by_cases hG : G ω
    · simp only [hG, ↓reduceIte]
      have h1 := mul_le_mul_of_nonneg_left (hsplit ω) (hw_nn ω)
      linarith
    · simp [hG]
  have hc1 : (d : ℝ) * (C_far d) ^ 2 * C_Z d * C_conv d ≤ C15 d := le_max_left _ _
  have hc2 : 2 * K15_near d ≤ C15 d := le_max_right _ _
  have ht1_nn : 0 ≤ (u_ij : ℝ) ^ ((2 : ℤ) - d) := zpow_nonneg (le_of_lt hu_pos) _
  have ht2_nn : 0 ≤ (A : ℝ) ^ ((d : ℝ) / 2) * (u_ij : ℝ) ^ ((1 : ℤ) - d) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg A) _) (zpow_nonneg (le_of_lt hu_pos) _)
  nlinarith [mul_le_mul_of_nonneg_right hc1 ht1_nn, mul_le_mul_of_nonneg_right hc2 ht2_nn]

/-! ## Section 3: Multi-Flow Pairing (eq 16) -/

noncomputable def C16 (d : ℕ) : ℝ := Real.sqrt (C13 d)

lemma C16_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C16 d := Real.sqrt_pos.mpr (C13_pos hd)

open Classical in
theorem multi_flow_pairing_eq16 {Ω : Type*} [Fintype Ω] {d l A : ℕ} (hd : 3 ≤ d)
    (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (T : Finset (X d l)) (lam : X d l → Ω → X d l → ℝ)
    (hlam_nn : ∀ i ∈ T, ∀ ω z, 0 ≤ lam i ω z)
    (hlam_sum : ∀ i ∈ T, ∀ ω, ∑ z : X d l, lam i ω z ≤ 1)
    (hlam_supp : ∀ i ∈ T, ∀ ω z, (A < torusDist d (l + 3) i z ∨ z ∈ B ω) → lam i ω z = 0)
    (Y : Ω → X d l → ℝ) :
    let J : X d l → Ω → X d l × Fin d → ℝ := fun i ω => torusDetourFlow d l A hd i (B ω) (lam i ω)
    let J_tot : ℝ := ∑ ω : Ω, w ω * (if G ω then ∑ e : X d l × Fin d, (∑ i ∈ T, J i ω e) ^ 2 else 0)
    ∑ ω : Ω, w ω * (if G ω then
        |∑ i ∈ T, ∑ z : X d l, (if isRegularAt d l A i (B ω) then lam i ω z else 0) * Y ω z|
      else 0) ≤
      Real.sqrt (J_tot * ∑ ω : Ω, w ω * (if G ω then fineHoleDirichlet d l (B ω) (Y ω) else 0)) +
        C16 d * (T.card : ℝ) * ((l + 3 : ℝ) ^ (-(d : ℝ) / 2)) *
          Real.sqrt (∑ ω : Ω, w ω * (if G ω then ∑ z : X d l, (Y ω z) ^ 2 else 0)) := by
  classical
  dsimp only
  set J : X d l → Ω → X d l × Fin d → ℝ := fun i ω => torusDetourFlow d l A hd i (B ω) (lam i ω)
  set Jsum : Ω → X d l × Fin d → ℝ := fun ω e => ∑ i ∈ T, J i ω e
  set J_tot : ℝ := ∑ ω : Ω, w ω * (if G ω then ∑ e : X d l × Fin d, (Jsum ω e) ^ 2 else 0)
  let err : X d l → Ω → X d l → ℝ := fun i ω z =>
    divTorus d (l + 3) (J i ω) z - if isRegularAt d l A i (B ω) then lam i ω z else 0
  have hdiv_sum : ∀ ω z, divTorus d (l + 3) (Jsum ω) z = ∑ i ∈ T, divTorus d (l + 3) (J i ω) z := fun ω z => by
    unfold divTorus; dsimp only [Jsum]; simp_rw [← sum_sub_distrib]; exact sum_comm
  have hsupp_sum : ∀ ω e, Jsum ω e ≠ 0 → e.1 ∉ B ω ∧ e.1 + eVecT d (l + 3) e.2 ∉ B ω := fun ω e hne => by
    have hex : ∃ i ∈ T, J i ω e ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (sum_eq_zero hall)
    rcases hex with ⟨i, _, hi⟩
    exact torusDetourFlow_hole_support hd hA hL i (B ω) (lam i ω) hi
  have hpt : ∀ ω : Ω,
      |∑ i ∈ T, ∑ z : X d l, (if isRegularAt d l A i (B ω) then lam i ω z else 0) * Y ω z| ≤
      Real.sqrt (∑ e : X d l × Fin d, (Jsum ω e) ^ 2) * Real.sqrt (fineHoleDirichlet d l (B ω) (Y ω)) +
        ∑ i ∈ T, Real.sqrt (∑ z : X d l, (err i ω z) ^ 2) * Real.sqrt (∑ z : X d l, (Y ω z) ^ 2) := fun ω => by
    have hid : ∑ i ∈ T, ∑ z : X d l, (if isRegularAt d l A i (B ω) then lam i ω z else 0) * Y ω z =
        (∑ z : X d l, divTorus d (l + 3) (Jsum ω) z * Y ω z) -
          ∑ i ∈ T, ∑ z : X d l, err i ω z * Y ω z := by
      simp_rw [hdiv_sum, sum_mul]
      have hsw : ∑ z : X d l, ∑ i ∈ T, divTorus d (l + 3) (J i ω) z * Y ω z =
          ∑ i ∈ T, ∑ z : X d l, divTorus d (l + 3) (J i ω) z * Y ω z := sum_comm
      rw [hsw, ← sum_sub_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← sum_sub_distrib]; refine sum_congr rfl (fun z _ => ?_); dsimp only [err]; ring
    rw [hid]
    have h1 := abs_sub (∑ z : X d l, divTorus d (l + 3) (Jsum ω) z * Y ω z)
      (∑ i ∈ T, ∑ z : X d l, err i ω z * Y ω z)
    have h2 := abs_sum_divTorus_mul_le d l (B ω) (Jsum ω) (Y ω) (hsupp_sum ω)
    have h3 : |∑ i ∈ T, ∑ z : X d l, err i ω z * Y ω z| ≤
        ∑ i ∈ T, Real.sqrt (∑ z : X d l, (err i ω z) ^ 2) * Real.sqrt (∑ z : X d l, (Y ω z) ^ 2) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => by
        have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (X d l)) (err i ω) (Y ω)
        rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _)), ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hcs))
    linarith
  have hpart1 : ∑ ω : Ω, w ω * (if G ω then
        Real.sqrt (∑ e : X d l × Fin d, (Jsum ω e) ^ 2) * Real.sqrt (fineHoleDirichlet d l (B ω) (Y ω)) else 0) ≤
      Real.sqrt (J_tot * ∑ ω : Ω, w ω * (if G ω then fineHoleDirichlet d l (B ω) (Y ω) else 0)) := by
    have hcs := weighted_cs_ite w
      (fun ω => Real.sqrt (∑ e : X d l × Fin d, (Jsum ω e) ^ 2))
      (fun ω => Real.sqrt (fineHoleDirichlet d l (B ω) (Y ω)))
      G hw_nn (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    have hA : ∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ e : X d l × Fin d, (Jsum ω e) ^ 2)) ^ 2 else 0) = J_tot :=
      sum_congr rfl (fun ω _ => by
        by_cases hG : G ω
        · simp only [hG, ↓reduceIte, Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
        · simp [hG])
    have hB : ∑ ω : Ω, w ω * (if G ω then (Real.sqrt (fineHoleDirichlet d l (B ω) (Y ω))) ^ 2 else 0) =
        ∑ ω : Ω, w ω * (if G ω then fineHoleDirichlet d l (B ω) (Y ω) else 0) :=
      sum_congr rfl (fun ω _ => by
        by_cases hG : G ω
        · simp only [hG, ↓reduceIte, Real.sq_sqrt (fineHoleDirichlet_nonneg d l (B ω) (Y ω))]
        · simp [hG])
    have hJnn : 0 ≤ J_tot := sum_nonneg (fun ω _ => mul_nonneg (hw_nn ω) (by
      split_ifs; exact sum_nonneg (fun _ _ => sq_nonneg _); exact le_rfl))
    rw [hA, hB, ← Real.sqrt_mul hJnn] at hcs; exact hcs
  have hpart2 : ∑ ω : Ω, w ω * (if G ω then
        ∑ i ∈ T, Real.sqrt (∑ z : X d l, (err i ω z) ^ 2) * Real.sqrt (∑ z : X d l, (Y ω z) ^ 2) else 0) ≤
      C16 d * (T.card : ℝ) * ((l + 3 : ℝ) ^ (-(d : ℝ) / 2)) *
        Real.sqrt (∑ ω : Ω, w ω * (if G ω then ∑ z : X d l, (Y ω z) ^ 2 else 0)) := by
    have hswap : ∑ ω : Ω, w ω * (if G ω then
          ∑ i ∈ T, Real.sqrt (∑ z : X d l, (err i ω z) ^ 2) * Real.sqrt (∑ z : X d l, (Y ω z) ^ 2) else 0) =
        ∑ i ∈ T, ∑ ω : Ω, w ω * (if G ω then
          Real.sqrt (∑ z : X d l, (err i ω z) ^ 2) * Real.sqrt (∑ z : X d l, (Y ω z) ^ 2) else 0) := by
      have h1 : ∀ ω : Ω, w ω * (if G ω then
            ∑ i ∈ T, Real.sqrt (∑ z : X d l, (err i ω z) ^ 2) * Real.sqrt (∑ z : X d l, (Y ω z) ^ 2) else 0) =
          ∑ i ∈ T, w ω * (if G ω then
            Real.sqrt (∑ z : X d l, (err i ω z) ^ 2) * Real.sqrt (∑ z : X d l, (Y ω z) ^ 2) else 0) := fun ω => by
        by_cases hG : G ω
        · simp only [hG, ↓reduceIte, mul_sum]
        · simp [hG]
      simp_rw [h1]; exact sum_comm
    rw [hswap]
    have hsqrt_L : Real.sqrt (C13 d * ((l + 3 : ℝ) ^ (-(d : ℤ)))) =
        C16 d * ((l + 3 : ℝ) ^ (-(d : ℝ) / 2)) := by
      rw [Real.sqrt_mul (le_of_lt (C13_pos hd)), Real.sqrt_eq_rpow ((l + 3 : ℝ) ^ (-(d : ℤ))),
        ← Real.rpow_intCast ((l + 3 : ℝ)), Int.cast_neg, Int.cast_natCast,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (l : ℝ) + 3)]
      unfold C16; congr 2; ring
    have hterm : ∀ i ∈ T,
        ∑ ω : Ω, w ω * (if G ω then
            Real.sqrt (∑ z : X d l, (err i ω z) ^ 2) * Real.sqrt (∑ z : X d l, (Y ω z) ^ 2) else 0) ≤
          C16 d * ((l + 3 : ℝ) ^ (-(d : ℝ) / 2)) *
            Real.sqrt (∑ ω : Ω, w ω * (if G ω then ∑ z : X d l, (Y ω z) ^ 2 else 0)) := fun i hi => by
      have hcs := weighted_cs_ite w
        (fun ω => Real.sqrt (∑ z : X d l, (err i ω z) ^ 2))
        (fun ω => Real.sqrt (∑ z : X d l, (Y ω z) ^ 2))
        G hw_nn (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      have hAeq : ∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ z : X d l, (err i ω z) ^ 2)) ^ 2 else 0) =
          ∑ ω : Ω, w ω * (if G ω then ∑ z : X d l, (err i ω z) ^ 2 else 0) :=
        sum_congr rfl (fun ω _ => by
          by_cases hG : G ω
          · simp only [hG, ↓reduceIte, Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
          · simp [hG])
      have hBeq : ∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ z : X d l, (Y ω z) ^ 2)) ^ 2 else 0) =
          ∑ ω : Ω, w ω * (if G ω then ∑ z : X d l, (Y ω z) ^ 2 else 0) :=
        sum_congr rfl (fun ω _ => by
          by_cases hG : G ω
          · simp only [hG, ↓reduceIte, Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
          · simp [hG])
      rw [hAeq, hBeq] at hcs
      have herr := div_cutoff_error_eq13 hd hA hL w hw_nn hw_sum G B hp0 hp hsparse i (lam i)
        (hlam_nn i hi) (hlam_sum i hi) (hlam_supp i hi)
      calc _ ≤ Real.sqrt (C13 d * ((l + 3 : ℝ) ^ (-(d : ℤ)))) *
              Real.sqrt (∑ ω : Ω, w ω * (if G ω then ∑ z : X d l, (Y ω z) ^ 2 else 0)) :=
            hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt herr) (Real.sqrt_nonneg _))
        _ = _ := by rw [hsqrt_L]
    calc ∑ i ∈ T, ∑ ω : Ω, w ω * (if G ω then
            Real.sqrt (∑ z : X d l, (err i ω z) ^ 2) * Real.sqrt (∑ z : X d l, (Y ω z) ^ 2) else 0)
        ≤ ∑ _i ∈ T, (C16 d * ((l + 3 : ℝ) ^ (-(d : ℝ) / 2)) *
            Real.sqrt (∑ ω : Ω, w ω * (if G ω then ∑ z : X d l, (Y ω z) ^ 2 else 0))) := sum_le_sum hterm
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hsum_add : ∑ ω : Ω, w ω * (if G ω then
        |∑ i ∈ T, ∑ z : X d l, (if isRegularAt d l A i (B ω) then lam i ω z else 0) * Y ω z| else 0) ≤
      (∑ ω : Ω, w ω * (if G ω then
        Real.sqrt (∑ e : X d l × Fin d, (Jsum ω e) ^ 2) * Real.sqrt (fineHoleDirichlet d l (B ω) (Y ω)) else 0)) +
      ∑ ω : Ω, w ω * (if G ω then
        ∑ i ∈ T, Real.sqrt (∑ z : X d l, (err i ω z) ^ 2) * Real.sqrt (∑ z : X d l, (Y ω z) ^ 2) else 0) := by
    rw [← sum_add_distrib]
    refine sum_le_sum (fun ω _ => ?_)
    by_cases hG : G ω
    · simp only [hG, ↓reduceIte]
      have h1 := mul_le_mul_of_nonneg_left (hpt ω) (hw_nn ω)
      linarith
    · simp [hG]
  linarith

/-! ## Section 4: Sparse Total Flow Energy -/

noncomputable def C16s (d : ℕ) : ℝ :=
  C14' d * M0_sp d * (13 : ℝ) ^ α_sp + 6 * C15 d * M0_sp d * (3 : ℝ) ^ α_sp

lemma C16s_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C16s d := by
  unfold C16s M0_sp; have := C14'_pos hd; have := C15_pos hd
  have hM : (0 : ℝ) < max (2 * (d : ℝ)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  positivity

open Classical in
theorem sparse_total_flow_energy {Ω : Type*} [Fintype Ω] {d l A : ℕ} (hd : 3 ≤ d)
    (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (T : Finset (X d l)) (hTsp : IsSparseTorus d l (M0_sp d) α_sp T)
    (lam : X d l → Ω → X d l → ℝ)
    (hlam_nn : ∀ i ∈ T, ∀ ω z, 0 ≤ lam i ω z)
    (hlam_sum : ∀ i ∈ T, ∀ ω, ∑ z : X d l, lam i ω z ≤ 1) :
    let J : X d l → Ω → X d l × Fin d → ℝ := fun i ω => torusDetourFlow d l A hd i (B ω) (lam i ω)
    ∑ ω : Ω, w ω * (if G ω then ∑ e : X d l × Fin d, (∑ i ∈ T, J i ω e) ^ 2 else 0) ≤
      C16s d * (T.card : ℝ) * (A : ℝ) ^ α_sp := by
  classical
  have : NeZero (l + 3) := neZero_add_three l
  dsimp only
  set J : X d l → Ω → X d l × Fin d → ℝ := fun i ω => torusDetourFlow d l A hd i (B ω) (lam i ω)
  have hA1 : 1 ≤ A := by unfold A0 at hA; omega
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α_sp := by unfold α_sp; norm_num
  have hA_rpow_ge1 : (1 : ℝ) ≤ (A : ℝ) ^ α_sp :=
    Real.one_le_rpow (by exact_mod_cast hA1) (le_of_lt hα_pos)
  have hM0_nn : 0 ≤ M0_sp d := le_trans zero_le_one (le_max_right _ _)
  have hexpand : ∑ ω : Ω, w ω * (if G ω then ∑ e : X d l × Fin d, (∑ i ∈ T, J i ω e) ^ 2 else 0) ≤
      ∑ i ∈ T, ∑ j ∈ T, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) := by
    have hpt : ∀ ω : Ω, ∑ e : X d l × Fin d, (∑ i ∈ T, J i ω e) ^ 2 ≤
        ∑ i ∈ T, ∑ j ∈ T, |∑ e : X d l × Fin d, J i ω e * J j ω e| := fun ω => by
      have heq : ∑ e : X d l × Fin d, (∑ i ∈ T, J i ω e) ^ 2 =
          ∑ i ∈ T, ∑ j ∈ T, ∑ e : X d l × Fin d, J i ω e * J j ω e := by
        have h1 : ∀ e : X d l × Fin d, (∑ i ∈ T, J i ω e) ^ 2 = ∑ i ∈ T, ∑ j ∈ T, J i ω e * J j ω e := fun e => by
          rw [sq, sum_mul]; exact sum_congr rfl (fun _ _ => mul_sum _ _ _)
        simp_rw [h1]; rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
      rw [heq]; exact sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => le_abs_self _))
    have hswap : ∑ ω : Ω, w ω * (if G ω then ∑ i ∈ T, ∑ j ∈ T, |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) =
        ∑ i ∈ T, ∑ j ∈ T, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) := by
      have h1 : ∀ ω : Ω, w ω * (if G ω then ∑ i ∈ T, ∑ j ∈ T, |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) =
          ∑ i ∈ T, ∑ j ∈ T, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) := fun ω => by
        by_cases hG : G ω
        · simp only [hG, ↓reduceIte, mul_sum]
        · simp [hG]
      simp_rw [h1]; rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
    rw [← hswap]
    exact sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (by split_ifs; exact hpt ω; exact le_rfl) (hw_nn ω))
  have hrow : ∀ i ∈ T,
      ∑ j ∈ T, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) ≤
        C16s d * (A : ℝ) ^ α_sp := fun i hi => by
    let Tnear : Finset (X d l) := T.filter (fun j => torusDist d (l + 3) i j ≤ 12 * A)
    let Tfar : Finset (X d l) := T.filter (fun j => ¬ torusDist d (l + 3) i j ≤ 12 * A)
    rw [← sum_filter_add_sum_filter_not T (fun j => torusDist d (l + 3) i j ≤ 12 * A)]
    change (∑ j ∈ Tnear, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0)) +
      (∑ j ∈ Tfar, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0)) ≤ _
    have hnear_sum : ∑ j ∈ Tnear, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) ≤
        C14' d * M0_sp d * (13 : ℝ) ^ α_sp * (A : ℝ) ^ α_sp := by
      have hterm : ∀ j ∈ Tnear,
          ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) ≤ C14' d := fun j hj => by
        have hjT : j ∈ T := (mem_filter.mp hj).1
        have hpt : ∀ ω : Ω, |∑ e : X d l × Fin d, J i ω e * J j ω e| ≤
            Real.sqrt (∑ e : X d l × Fin d, (J i ω e) ^ 2) * Real.sqrt (∑ e : X d l × Fin d, (J j ω e) ^ 2) := fun ω => by
          have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (X d l × Fin d)) (J i ω) (J j ω)
          rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _)), ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hcs
        have hcs := weighted_cs_ite w
          (fun ω => Real.sqrt (∑ e : X d l × Fin d, (J i ω e) ^ 2))
          (fun ω => Real.sqrt (∑ e : X d l × Fin d, (J j ω e) ^ 2))
          G hw_nn (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
        have hsq : ∀ k ∈ T, ∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ e : X d l × Fin d, (J k ω e) ^ 2)) ^ 2 else 0) ≤ C14' d :=
          fun k hk => by
            have hrew : ∑ ω : Ω, w ω * (if G ω then (Real.sqrt (∑ e : X d l × Fin d, (J k ω e) ^ 2)) ^ 2 else 0) =
                ∑ ω : Ω, w ω * (if G ω then ∑ e : X d l × Fin d, (J k ω e) ^ 2 else 0) :=
              sum_congr rfl (fun ω _ => by
                by_cases hG : G ω
                · simp only [hG, ↓reduceIte, Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
                · simp [hG])
            rw [hrew]; exact single_flow_energy_unit hd hA hL w hw_nn hw_sum G B hp0 hp hsparse k (lam k)
              (hlam_nn k hk) (hlam_sum k hk)
        calc _ ≤ ∑ ω : Ω, w ω * (if G ω then
                Real.sqrt (∑ e : X d l × Fin d, (J i ω e) ^ 2) * Real.sqrt (∑ e : X d l × Fin d, (J j ω e) ^ 2) else 0) :=
              sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (by split_ifs; exact hpt ω; exact le_rfl) (hw_nn ω))
          _ ≤ Real.sqrt (C14' d) * Real.sqrt (C14' d) :=
              hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hsq i hi)) (Real.sqrt_le_sqrt (hsq j hjT))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          _ = C14' d := Real.mul_self_sqrt (le_of_lt (C14'_pos hd))
      have hcard : (Tnear.card : ℝ) ≤ M0_sp d * ((13 : ℝ) ^ α_sp * (A : ℝ) ^ α_sp) := by
        have h1 := hTsp i (12 * A)
        have h2 : (1 + ((12 * A : ℕ) : ℝ)) ^ α_sp ≤ (13 : ℝ) ^ α_sp * (A : ℝ) ^ α_sp := by
          rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg A)]
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show 1 + 12 * A ≤ 13 * A by omega))
            (le_of_lt hα_pos)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hM0_nn)
      calc ∑ j ∈ Tnear, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0)
          ≤ ∑ _j ∈ Tnear, C14' d := sum_le_sum hterm
        _ = (Tnear.card : ℝ) * C14' d := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (M0_sp d * ((13 : ℝ) ^ α_sp * (A : ℝ) ^ α_sp)) * C14' d :=
            mul_le_mul_of_nonneg_right hcard (le_of_lt (C14'_pos hd))
        _ = _ := by ring
    have hfar_sum : ∑ j ∈ Tfar, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) ≤
        6 * C15 d * M0_sp d * (3 : ℝ) ^ α_sp * (A : ℝ) ^ α_sp := by
      set k0 : ℕ := Nat.log 2 (12 * A)
      set Kmax : ℕ := max k0 (Nat.log 2 (l + 3))
      let Sh : ℕ → Finset (X d l) := fun k =>
        Tfar.filter (fun j => 2 ^ k ≤ torusDist d (l + 3) i j ∧ torusDist d (l + 3) i j < 2 ^ (k + 1))
      have hcover : Tfar ⊆ (Icc k0 Kmax).biUnion Sh := fun j hj => by
        have hgt : 12 * A < torusDist d (l + 3) i j := lt_of_not_ge (mem_filter.mp hj).2
        have hleL : torusDist d (l + 3) i j ≤ l + 3 := by
          unfold torusDist; apply Finset.sup_le; intro c _
          exact le_trans (min_le_left _ _) (le_of_lt (ZMod.val_lt _))
        set k := Nat.log 2 (torusDist d (l + 3) i j)
        exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨Nat.log_mono_right (le_of_lt hgt),
          le_trans (Nat.log_mono_right hleL) (le_max_right _ _)⟩,
          mem_filter.mpr ⟨hj, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩⟩
      let q1 : ℝ := (2 : ℝ) ^ (α_sp + 2 - (d : ℝ))
      let q2 : ℝ := (2 : ℝ) ^ (α_sp + 1 - (d : ℝ))
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hq1_le : q1 ≤ 3 / 4 := by
        have hexp : α_sp + 2 - (d : ℝ) ≤ -1 / 2 := by unfold α_sp; linarith
        have h1 : q1 ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        have h2 : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3 / 4 := by
          have hsq : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
            rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num),
              show (-1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one]; norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-1 / 2 : ℝ)]
        exact h1.trans h2
      have hq2_le : q2 ≤ 1 / 2 := by
        have hexp : α_sp + 1 - (d : ℝ) ≤ -1 := by unfold α_sp; linarith
        have h1 : q2 ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        rw [Real.rpow_neg_one] at h1; linarith
      have hshell_k : ∀ k ∈ Icc k0 Kmax,
          ∑ j ∈ Sh k, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) ≤
            (C15 d * M0_sp d * (3 : ℝ) ^ α_sp) * (q1 ^ k + (A : ℝ) ^ ((d : ℝ) / 2) * q2 ^ k) := fun k _ => by
        have hSh_card : ((Sh k).card : ℝ) ≤ M0_sp d * (3 : ℝ) ^ α_sp * ((2 : ℝ) ^ k) ^ α_sp := by
          have hsub : Sh k ⊆ T.filter (fun j => torusDist d (l + 3) i j ≤ 2 ^ (k + 1)) := fun j hj => by
            rcases mem_filter.mp hj with ⟨hjF, _, hlt⟩
            exact mem_filter.mpr ⟨(mem_filter.mp hjF).1, le_of_lt hlt⟩
          have h1 : ((Sh k).card : ℝ) ≤ M0_sp d * (1 + ((2 ^ (k + 1) : ℕ) : ℝ)) ^ α_sp :=
            (by exact_mod_cast card_le_card hsub : ((Sh k).card : ℝ) ≤ _).trans (hTsp i (2 ^ (k + 1)))
          have h2 : (1 + ((2 ^ (k + 1) : ℕ) : ℝ)) ^ α_sp ≤ (3 : ℝ) ^ α_sp * ((2 : ℝ) ^ k) ^ α_sp := by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
            have hnat : 1 + 2 ^ (k + 1) ≤ 3 * 2 ^ k := by
              have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ']; omega
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnat) (le_of_lt hα_pos)
          exact h1.trans (by have := mul_le_mul_of_nonneg_left h2 hM0_nn; linarith)
        have hterm_j : ∀ j ∈ Sh k,
            ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) ≤
              C15 d * (((2 : ℝ) ^ k) ^ (2 - (d : ℝ)) + (A : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ k) ^ (1 - (d : ℝ))) := fun j hj => by
          rcases mem_filter.mp hj with ⟨hjF, hge, _⟩
          have hjT : j ∈ T := (mem_filter.mp hjF).1
          have hsep : 12 * A < torusDist d (l + 3) i j := lt_of_not_ge (mem_filter.mp hjF).2
          have hcr := cross_flow_inner_eq15 hd hA hL w hw_nn hw_sum G B hp0 hp hsparse i j hsep
            (lam i) (lam j) (hlam_nn i hi) (hlam_sum i hi) (hlam_nn j hjT) (hlam_sum j hjT)
          have hgeR : (2 : ℝ) ^ k ≤ (torusDist d (l + 3) i j : ℝ) := by exact_mod_cast hge
          have h1 : (torusDist d (l + 3) i j : ℝ) ^ ((2 : ℤ) - d) ≤ ((2 : ℝ) ^ k) ^ (2 - (d : ℝ)) := by
            rw [← Real.rpow_intCast]; push_cast
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hgeR (by linarith)
          have h2 : (torusDist d (l + 3) i j : ℝ) ^ ((1 : ℤ) - d) ≤ ((2 : ℝ) ^ k) ^ (1 - (d : ℝ)) := by
            rw [← Real.rpow_intCast]; push_cast
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hgeR (by linarith)
          exact hcr.trans (mul_le_mul_of_nonneg_left
            (by exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (Nat.cast_nonneg A) _)))
            (le_of_lt (C15_pos hd)))
        have hpow_q1 : ((2 : ℝ) ^ k) ^ α_sp * ((2 : ℝ) ^ k) ^ (2 - (d : ℝ)) = q1 ^ k := by
          rw [← Real.rpow_add (by positivity), show α_sp + (2 - (d : ℝ)) = α_sp + 2 - (d : ℝ) by ring]
          dsimp only [q1]; rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (α_sp + 2 - (d : ℝ))) k, ← Real.rpow_mul (by norm_num), mul_comm]
        have hpow_q2 : ((2 : ℝ) ^ k) ^ α_sp * ((2 : ℝ) ^ k) ^ (1 - (d : ℝ)) = q2 ^ k := by
          rw [← Real.rpow_add (by positivity), show α_sp + (1 - (d : ℝ)) = α_sp + 1 - (d : ℝ) by ring]
          dsimp only [q2]; rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (α_sp + 1 - (d : ℝ))) k, ← Real.rpow_mul (by norm_num), mul_comm]
        calc ∑ j ∈ Sh k, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0)
            ≤ ((Sh k).card : ℝ) * (C15 d * (((2 : ℝ) ^ k) ^ (2 - (d : ℝ)) +
                (A : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ k) ^ (1 - (d : ℝ)))) := by
              simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm_j
          _ ≤ (M0_sp d * (3 : ℝ) ^ α_sp * ((2 : ℝ) ^ k) ^ α_sp) *
                (C15 d * (((2 : ℝ) ^ k) ^ (2 - (d : ℝ)) +
                  (A : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ k) ^ (1 - (d : ℝ)))) :=
              mul_le_mul_of_nonneg_right hSh_card (mul_nonneg (le_of_lt (C15_pos hd)) (by positivity))
          _ = (C15 d * M0_sp d * (3 : ℝ) ^ α_sp) *
                (((2 : ℝ) ^ k) ^ α_sp * ((2 : ℝ) ^ k) ^ (2 - (d : ℝ)) +
                  (A : ℝ) ^ ((d : ℝ) / 2) * (((2 : ℝ) ^ k) ^ α_sp * ((2 : ℝ) ^ k) ^ (1 - (d : ℝ)))) := by ring
          _ = _ := by rw [hpow_q1, hpow_q2]
      have hsum_q1 : ∑ k ∈ Icc k0 Kmax, q1 ^ k ≤ 4 * (A : ℝ) ^ α_sp := by
        have h1 : ∑ k ∈ Icc k0 Kmax, q1 ^ k ≤ ∑ k ∈ range (Kmax + 1), ((3 / 4 : ℝ)) ^ k :=
          (sum_le_sum (fun k _ => pow_le_pow_left₀ (by positivity) hq1_le k)).trans
            (sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (by have := (mem_Icc.mp hk).2; omega))
              (fun _ _ _ => by positivity))
        have h2 := h1.trans (geom_sum_three_quarters_le (Kmax + 1))
        linarith
      have hsum_q2 : (A : ℝ) ^ ((d : ℝ) / 2) * ∑ k ∈ Icc k0 Kmax, q2 ^ k ≤ 2 * (A : ℝ) ^ α_sp := by
        have hIcc : ∑ k ∈ Icc k0 Kmax, q2 ^ k = q2 ^ k0 * ∑ r ∈ range (Kmax - k0 + 1), q2 ^ r := by
          have hbij : Icc k0 Kmax = (range (Kmax - k0 + 1)).image (fun r => k0 + r) := by
            ext k; simp only [mem_Icc, mem_image, mem_range]
            exact ⟨fun ⟨h1, h2⟩ => ⟨k - k0, by omega, by omega⟩, fun ⟨r, hr, hkr⟩ => by omega⟩
          rw [hbij, sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]; simp_rw [pow_add]; rw [← mul_sum]
        have hq2_sum : ∑ r ∈ range (Kmax - k0 + 1), q2 ^ r ≤ 2 :=
          (sum_le_sum (fun r _ => pow_le_pow_left₀ (by positivity) hq2_le r)).trans (geom_sum_half_le _)
        have h2k0 : (A : ℝ) ≤ (2 : ℝ) ^ k0 := by
          have hlt : 12 * A < 2 ^ (k0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) (12 * A)
          rw [pow_succ'] at hlt
          exact_mod_cast (show A ≤ 2 ^ k0 by omega)
        have hq2_k0 : q2 ^ k0 ≤ (A : ℝ) ^ (α_sp + 1 - (d : ℝ)) := by
          have heq : q2 ^ k0 = ((2 : ℝ) ^ k0) ^ (α_sp + 1 - (d : ℝ)) := by
            dsimp only [q2]; rw [← Real.rpow_natCast _ k0, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (2 : ℝ) k0, ← Real.rpow_mul (by norm_num), mul_comm]
          rw [heq]; exact Real.rpow_le_rpow_of_nonpos hApos h2k0 (by unfold α_sp; linarith)
        have hApow : (A : ℝ) ^ ((d : ℝ) / 2) * (A : ℝ) ^ (α_sp + 1 - (d : ℝ)) ≤ (A : ℝ) ^ α_sp := by
          rw [← Real.rpow_add hApos]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hA1) (by linarith)
        rw [hIcc]
        calc (A : ℝ) ^ ((d : ℝ) / 2) * (q2 ^ k0 * ∑ r ∈ range (Kmax - k0 + 1), q2 ^ r)
            ≤ (A : ℝ) ^ ((d : ℝ) / 2) * (q2 ^ k0 * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2_sum (by positivity)) (by positivity)
          _ ≤ (A : ℝ) ^ ((d : ℝ) / 2) * ((A : ℝ) ^ (α_sp + 1 - (d : ℝ)) * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq2_k0 (by norm_num)) (by positivity)
          _ = 2 * ((A : ℝ) ^ ((d : ℝ) / 2) * (A : ℝ) ^ (α_sp + 1 - (d : ℝ))) := by ring
          _ ≤ 2 * (A : ℝ) ^ α_sp := mul_le_mul_of_nonneg_left hApow (by norm_num)
      have hnn : ∀ j : X d l, 0 ≤ ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) :=
        fun _ => sum_nonneg (fun ω _ => mul_nonneg (hw_nn ω) (by split_ifs; exact abs_nonneg _; exact le_rfl))
      calc ∑ j ∈ Tfar, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0)
          ≤ ∑ j ∈ (Icc k0 Kmax).biUnion Sh, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) :=
            sum_le_sum_of_subset_of_nonneg hcover (fun j _ _ => hnn j)
        _ ≤ ∑ k ∈ Icc k0 Kmax, ∑ j ∈ Sh k, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) :=
            sum_biUnion_le_nonneg hnn
        _ ≤ ∑ k ∈ Icc k0 Kmax, (C15 d * M0_sp d * (3 : ℝ) ^ α_sp) * (q1 ^ k + (A : ℝ) ^ ((d : ℝ) / 2) * q2 ^ k) :=
            sum_le_sum hshell_k
        _ = (C15 d * M0_sp d * (3 : ℝ) ^ α_sp) *
              ((∑ k ∈ Icc k0 Kmax, q1 ^ k) + (A : ℝ) ^ ((d : ℝ) / 2) * ∑ k ∈ Icc k0 Kmax, q2 ^ k) := by
            rw [← mul_sum, sum_add_distrib, ← mul_sum]
        _ ≤ (C15 d * M0_sp d * (3 : ℝ) ^ α_sp) * (4 * (A : ℝ) ^ α_sp + 2 * (A : ℝ) ^ α_sp) :=
            mul_le_mul_of_nonneg_left (by exact add_le_add hsum_q1 hsum_q2)
              (mul_nonneg (mul_nonneg (le_of_lt (C15_pos hd)) hM0_nn) (by positivity))
        _ = _ := by ring
    unfold C16s; linarith
  calc ∑ ω : Ω, w ω * (if G ω then ∑ e : X d l × Fin d, (∑ i ∈ T, J i ω e) ^ 2 else 0)
      ≤ ∑ i ∈ T, ∑ j ∈ T, ∑ ω : Ω, w ω * (if G ω then |∑ e : X d l × Fin d, J i ω e * J j ω e| else 0) := hexpand
    _ ≤ ∑ _i ∈ T, C16s d * (A : ℝ) ^ α_sp := sum_le_sum hrow
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowPairing
