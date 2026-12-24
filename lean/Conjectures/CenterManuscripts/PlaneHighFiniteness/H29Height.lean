import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H32Reduction
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H34VanishingChain

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/Height.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField IsDedekindDomain Module Real WittVanishing Size

noncomputable section

namespace PlaneModel

variable {F : Type} [Field F] [NumberField F] {D N m k : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
  {z : Fin 2 → F} {Λ β : ℝ} {S : Set (HeightOneSpectrum (𝓞 F))}

variable (F) in

def fieldErrorOfDegree (D : ℕ) : ℝ :=
  D ^ 2 ^ 45 * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * 2) + log (rootDiscr F)

theorem logDegreeRootDiscr_le_fieldErrorOfDegree (hD : 8 ≤ D) :
    logDegreeRootDiscr F ≤ fieldErrorOfDegree F D := by
  grw [fieldErrorOfDegree, ← le_self_pow₀ (one_le_one_add_log_finrank F) (by norm_num),
    ← le_self_pow₀ (mod_cast by omega) (by norm_num), ← hD]
  rfl

omit [NumberField F] in

theorem coneAtlas_sizeLE (hm : m < D) (hk : k + 4 * N < D) {C}
    (hG : G ∈ smallPolysOver (4 * N) C (Fin 2)) : (coneAtlas N m k G β).SizeLE D C where

  den _ := smallPolysOver_mono hm.pos subset_rfl (X_mem_smallPolysOver _)
  coord

    | _, _, .inl none => smallPolysOver_mono hm.pos subset_rfl (X_mem_smallPolysOver _)

    | _, _, .inl (some _) => smallPolysOver_mono hm subset_rfl <|
        mul_mem_smallPolyValues_add (X_pow_mem_smallPolysOver _ m) (X_mem_smallPolysOver _)

    | _, _, .inr _ => smallPolysOver_mono (show k + 1 + 4 * N ≤ D by omega) subset_rfl <|
        mul_mem_smallPolyValues_add (X_pow_mem_smallPolysOver ..) (rename_mem_smallPolysOver hG _)
  mult

    | _, none => by simpa using! one_mem_smallPolyValues
    | _, some _ => smallPolysOver_mono (show 4 * N ≤ D by omega) subset_rfl <|
        X_pow_mem_smallPolysOver ..

theorem inVanishingRange (hD : 2 ^ 9 ≤ D) (hN : N + 2 ≤ D) (hΛ : fieldErrorOfDegree F D ≤ Λ) {H : ℝ}
    (hH : D ^ (7 * 10 ^ 6) * Λ ≤ H) :
    InVanishingRange (.top F) 25 1 2 D ((N + 1) ^ 2 * Λ + logDegreeRootDiscr F) H := by

  have field_le : logDegreeRootDiscr F ≤ Λ :=
    (logDegreeRootDiscr_le_fieldErrorOfDegree (by omega)).trans hΛ
  have field_nonneg : 0 ≤ logDegreeRootDiscr F := zero_le_one.trans (one_le_logDegreeRootDiscr F)
  have nonneg : 0 ≤ Λ := field_nonneg.trans field_le
  have one_le : (1 : ℝ) ≤ D := mod_cast by omega

  have sum_le : (N + 1) ^ 2 * Λ + logDegreeRootDiscr F + logDegreeRootDiscr F ≤ D ^ 2 * Λ := by
    grw [field_le, ← hN, ← add_one_mul, ← add_one_mul]
    gcongr
    exact mod_cast by lia
  have small : D ^ (2 ^ 13 * ((1 + 3) ^ 2 * 25 * 2)) *
      ((N + 1) ^ 2 * Λ + logDegreeRootDiscr F + logDegreeRootDiscr F) ≤ H := by
    grw [sum_le, ← mul_assoc, ← pow_add, ← hH]
    gcongr
    norm_num

  have large : D ^ (2 ^ 35 * ((1 + 3) ^ 2 * 25 * 2)) * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * 2) ≤ H :=
    calc _ ≤ D ^ 2 ^ 45 * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le (by norm_num)) (by positivity)
      _ ≤ Λ := by grw [← hΛ, fieldErrorOfDegree, ← log_rootDiscr_nonneg F, add_zero]
      _ ≤ D ^ (7 * 10 ^ 6) * Λ := le_mul_of_one_le_left nonneg (one_le_pow₀ one_le)
      _ ≤ H := hH
  exact inVanishingRange_top two_pos (by omega) ⟨by omega, by omega⟩ (by positivity) large small

theorem inv_mul_log_iSup_mem_valueGroup (hm : m ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (dvd : ∀ l, v.ord (z l) < 0 → (m : ℤ) ∣ v.ord (z l)) :
    (m : ℝ)⁻¹ * log (⨆ o : Option (Fin 2), (Place.finite v).abs (o.elim 1 z)) ∈
      (Place.finite v).valueGroup := by

  obtain ⟨l, largest⟩ : ∃ l, (Place.finite v).abs (z l) = ⨆ l, (Place.finite v).abs (z l) :=
    exists_eq_ciSup_of_finite
  obtain ⟨k, order⟩ : (m : ℤ) ∣ (-v.ord (z l))⁺ := by
    obtain pole | regular := lt_or_ge (v.ord (z l)) 0
    · simpa [pole.le] using dvd l pole
    · simp [regular]
  rw [AbsoluteValue.log_iSup_elim_one, ← largest, Place.posLog_abs_finite, order]
  simp [mul_assoc, hm, Place.valueGroup]

omit [NumberField F] in

theorem abs_weight_coneCharts_le (hm : 1 ≤ m) (hN : 1 ≤ N) (hk : 4 * N * m ≤ k) (hD : k < D)
    (hβ : 0 ≤ β) : (∀ l, |(coneCharts N m k G β).coordWeight l| ≤ D * β) ∧
      |(coneCharts N m k G β).γ| ≤ D * β := by

  obtain ⟨two_le, m_le⟩ : 2 ≤ 4 * N * m ∧ m ≤ 4 * N * m := by
    constructor <;> nlinarith only [hm, hN]
  have bound {a : ℝ} (nonneg : 0 ≤ a) (le : a ≤ D) : |a * β| ≤ D * β := by
    grw [abs_of_nonneg (by positivity), le]
  have saving_le : (2 / k : ℝ) ≤ 4 * N * m :=
    (div_le_self zero_le_two (mod_cast by omega)).trans (mod_cast two_le)
  refine ⟨?_, bound (sub_nonneg.2 saving_le)
    ((sub_le_self _ (by positivity)).trans (mod_cast by omega))⟩
  exact fun
    | .inl none => show |β| ≤ D * β by simpa using bound zero_le_one (mod_cast by omega)
    | .inl (some _) => bound m.cast_nonneg (mod_cast by omega)
    | .inr _ => (abs_neg _).trans_le (bound (by positivity) (mod_cast hD))

theorem exists_hasLargeMultipliers_coneAtlas (hm : 1 ≤ m) (hN : 1 ≤ N) (hk : 4 * N * m ≤ k)
    (hD : k < D) (hS : S.Finite) (dvd : ∀ v ∉ S, ∀ l, v.ord (z l) < 0 → (m : ℤ) ∣ v.ord (z l))
    (field_le : truncatedCount S + logDegreeRootDiscr F ≤ Λ)
    (large : D ^ 3 * Λ ≤ affineAbsLogHeight z) (root : G.aeval z = 0) :
    ∃ β ≥ 0, affineAbsLogHeight z ≤ D * β ∧
      ∃ x, (coneAtlas N m k G β).HasLargeMultipliers (.top F) (D * β) (D * β / D ^ 2) x := by

  have m_le : m ≤ 4 * N * m := Nat.le_mul_of_pos_left m (by omega)
  set h := affineAbsLogHeight z
  have h_nonneg : 0 ≤ h := affineAbsLogHeight_nonneg z
  have nonneg : 0 ≤ Λ := by linarith [truncatedCount_nonneg (S := S), one_le_logDegreeRootDiscr F]
  obtain ⟨β, hβ : 0 ≤ β, β_eq⟩ : ∃ β ≥ 0, m * β = h + m * Λ :=
    ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have h_le : h ≤ m * β := β_eq ▸ le_add_of_nonneg_right (by positivity)
  have h_le_bound : h ≤ D * β := by grw [h_le, show m ≤ D by omega]

  have room : h + m * (truncatedCount S + logDegreeRootDiscr F) ≤ m * β := by grw [field_le, β_eq]
  obtain ⟨w, hw, abs_le : ∀ (o : Option (Fin 2)) (v : Place F),
      v.abs (w ^ m * o.elim 1 z) ≤ exp (v.arch * (m * β))⟩ := exists_abs_pow_mul_le (by omega) hS
    (fun v hv ↦ inv_mul_log_iSup_mem_valueGroup (by omega) (dvd v hv)) room

  set x : Option (Fin 2) ⊕ Unit → F := Sum.elim (·.elim w z) fun _ ↦ w⁻¹
  let ρ := coneCharts N m k G β
  have w_le (v : Place F) : v.abs w ≤ exp (v.arch * β) :=
    le_of_pow_le_pow_left₀ (Nat.ne_zero_of_lt hm) (exp_nonneg _)
      (by simpa [← exp_nat_mul, mul_left_comm] using abs_le none v)
  have coord_le (c) (v : Place F) :
      ∀ l, v.abs ((ρ.coord c l).aeval x) ≤ exp (v.arch * ρ.coordWeight l)
    | .inl none => by simpa [ρ, x] using w_le v
    | .inl (some l) => by simpa [ρ, x] using abs_le l v
    | .inr _ => by simp [ρ, MvPolynomial.aeval_rename, x, Function.comp_def, root, exp_nonneg]

  have multiplier_eq (o : Option (Fin 2)) : (ρ.multiplier o).aeval x = o.elim 1 z ^ (4 * N) := by
    cases o <;> simp [ρ, x]
  have loss_le := calc 4 * N * m * Λ
    _ ≤ D * Λ := mul_le_mul_of_nonneg_right (mod_cast by omega) nonneg
    _ ≤ D * β / D ^ 2 := (le_div_iff₀' (mod_cast Nat.pow_pos (by omega))).2 (by linarith)
  have surplus := calc D * β / D ^ 2
    _ = β / D := by rw [sq, mul_div_mul_left _ _ (mod_cast hD.ne_zero)]
    _ ≤ β / k := by
      gcongr
      exact mod_cast by omega
  have gain := calc (4 * N * m - 2 / k) * β + D * β / D ^ 2
    _ ≤ (4 * N : ℕ) * h := by
      push_cast
      linear_combination loss_le + 2 * surplus + 4 * N * β_eq
    _ = absLogHeight fun c ↦ (ρ.multiplier c).aeval x := by
      rw [funext multiplier_eq, absLogHeight_pow]
      rfl

  obtain ⟨chart, ne, mean⟩ := exists_absLogHeight_eq_placeAverage
    (fun c ↦ (ρ.multiplier c).aeval x) ⟨none, by simp [ρ]⟩

  obtain ⟨weight_le, γ_le⟩ := abs_weight_coneCharts_le (G := G) hm hN hk hD hβ
  have low : ∀ o, absLogHeight₁ (x (.inl o)) ≤ |ρ.coordWeight (.inl o)|
    | none => absLogHeight₁_le_abs_of_abs_le w_le
    | some l => (absLogHeight₁_le_affineAbsLogHeight z l).trans (h_le.trans (le_abs_self _))
  exact ⟨β, hβ, h_le_bound, x,
    { isPoint := by simp [Atlas.IsPoint, x, hw]
      height_le o := (low o).trans (weight_le _)
      abs_coordWeight_le _ := weight_le
      abs_γ_le _ := γ_le
      exists_chart _ := ⟨chart, fun v l ↦ OrderWithModulus.isNear_top (coord_le _ v l), ne,
        gain.trans_eq mean⟩ }⟩

variable {K : Type} [Field K] [Algebra F K] {E : MvPolynomial (Fin 2) F}
  (hyperbolic : IsOrbifoldHyperbolic N m (E.map (algebraMap F K)))
  (height_le : ∀ e, absLogHeight₁ (E.coeff e) ≤ Λ) (root : E.eval z = 0)
include hyperbolic height_le root

theorem IsOrbifoldHyperbolic.exists_small_integral_model :
    ∃ G ∈ smallPolysOver (4 * N)
        (Subring.logHouseBall ⊤ ((N + 1) ^ 2 * Λ + logDegreeRootDiscr F)) (Fin 2),
      IsOrbifoldHyperbolic N m (G.map (algebraMap (𝓞 F) K)) ∧ G.aeval z = 0 := by

  have degree_le : E.totalDegree ≤ N :=
    E.totalDegree_map_of_injective (algebraMap F K).injective ▸ hyperbolic.totalDegree_le
  have size_le : N * 2 + (1 + N) ≤ 4 * N := by lia [hyperbolic.pos]
  obtain ⟨c, c_ne, small⟩ := exists_C_mul_mem_smallPolysOver degree_le height_le size_le le_rfl
  obtain ⟨G, G_mem, G_eq⟩ := (image_map_smallPolysOver _).ge small

  have map_eq : G.map (algebraMap _ K) = .C (algebraMap F K c) * E.map (algebraMap F K) := by
    simpa [MvPolynomial.map_map] using! congr(($G_eq).map (algebraMap F K))
  have G_root : G.aeval z = 0 := by
    simpa [root, MvPolynomial.eval_map] using! congr(($G_eq).eval z)
  exact ⟨G, G_mem, map_eq ▸ hyperbolic.C_mul (by simpa), G_root⟩

theorem IsOrbifoldHyperbolic.affineAbsLogHeight_le [IsAlgClosed K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (hD : (8 * (m * N)) ^ 3 ≤ D) (hS : S.Finite)
    (hΛ : truncatedCount S + fieldErrorOfDegree F D ≤ Λ)
    (dvd : ∀ v ∉ S, ∀ l, v.ord (z l) < 0 → (m : ℤ) ∣ v.ord (z l)) :
    affineAbsLogHeight z ≤ D ^ (7 * 10 ^ 6) * Λ := by

  have hN := hyperbolic.pos
  have hm := hyperbolic.one_le
  obtain ⟨m_le, N_le, mul_le⟩ : m ≤ m * N ∧ N ≤ m * N ∧ m * N ≤ (m * N) ^ 3 :=
    ⟨Nat.le_mul_of_pos_right m hN, Nat.le_mul_of_pos_left N hm, Nat.le_self_pow three_ne_zero _⟩

  replace hD : 512 * (m * N) ^ 3 ≤ D := by simpa [mul_pow 8] using hD
  refine (le_total _ _).resolve_right
    fun (large : D ^ (7 * 10 ^ 6) * Λ ≤ affineAbsLogHeight z) ↦ ?_
  obtain ⟨G, hG, hyperbolic, root⟩ := hyperbolic.exists_small_integral_model height_le root

  set k := 160 * (m * N) ^ 3 with hk
  have field_le : truncatedCount S + logDegreeRootDiscr F ≤ Λ := by
    grw [logDegreeRootDiscr_le_fieldErrorOfDegree (D := D) (by omega), hΛ]
  have nonneg : 0 ≤ Λ := (absLogHeight₁_nonneg _).trans (height_le 0)
  have cube_le : D ^ 3 * Λ ≤ affineAbsLogHeight z := by
    grw [pow_le_pow_right₀ (mod_cast by omega) (show 3 ≤ 7 * 10 ^ 6 by norm_num), large]
  obtain ⟨β, β_nonneg, h_le, x, gains⟩ := exists_hasLargeMultipliers_coneAtlas (k := k) hm hN
    (by lia) (by omega) hS dvd field_le cube_le root
  let 𝒜 := coneAtlas N m k G β
  let house := (N + 1) ^ 2 * Λ + logDegreeRootDiscr F
  have range : InVanishingRange (.top F) 25 1 2 D house (D * β) :=
    inVanishingRange (by omega) (by omega)
      (hΛ.trans' (le_add_of_nonneg_left truncatedCount_nonneg)) (large.trans h_le)
  have width_le : 𝒜.width ≤ 25 := by simp [𝒜, Atlas.width]
  have size : 𝒜.SizeLE D (Subring.logHouseBall ⊤ house) :=
    coneAtlas_sizeLE (by omega) (by omega) hG

  obtain ⟨p₀, good⟩ := hyperbolic.good_reduction_of_large_prime.exists_forall_of_atTop
  obtain ⟨𝒯, lt : p₀ + k < 𝒯.p⟩ := Atlas.exists_vanishingChain range width_le size gains (p₀ + k)
  have reduced : IsOrbifoldHyperbolic N m ((G.map 𝒯.σ).map WittVector.constantCoeff) := by
    simpa only [MvPolynomial.map_map] using good 𝒯.p (by omega) _ _
  have degree_le : G.totalDegree ≤ N :=
    G.totalDegree_map_of_injective (FaithfulSMul.algebraMap_injective _ K) ▸
      hyperbolic.totalDegree_le

  have degree_large : 2 * k ≤ D ^ 2 := (Nat.le_self_pow two_ne_zero D).trans' (by omega)
  have le : 𝒯.p ≤ k := vanishingChain_prime_le 𝒯 reduced degree_le le_rfl degree_large β_nonneg
  omega

end PlaneModel
