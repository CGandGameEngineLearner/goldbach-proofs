import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H29Height
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H33SmallModel

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Mordell/PlaneCurve.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField IsDedekindDomain IntermediateField Module Real Curve Size Set

noncomputable section

namespace PlaneModel

variable {F : Type} [Field F] [NumberField F] {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
  {i : F →+* k} {D δ m n : ℕ} {Λ : ℝ}

variable {x y t : Ω} {p : Fin 2 → F} {S : Set (HeightOneSpectrum (𝓞 F))} {T : Finset F}

theorem absLogHeight₁_le_pow_mul_of_mem_smallPolyRoots (hD : 2 ≤ D) (card_lt : T.card < D)
    (one_le : 1 ≤ Λ) (height_le : ∀ c ∈ T, absLogHeight₁ c ≤ Λ) {a : F}
    (mem : a ∈ smallPolyRoots ((2 * D) ^ 33) T) : absLogHeight₁ a ≤ D ^ 68 * Λ :=
  calc absLogHeight₁ a ≤ 2 * (2 * D) ^ 33 * (T.card + 1) * Λ :=
        mod_cast absLogHeight₁_le_card_mul_of_mem_smallPolyRoots mem one_le height_le
    _ ≤ D * (D * D) ^ 33 * D * Λ := by gcongr <;> exact mod_cast by omega
    _ = D ^ 68 * Λ := by ring

variable [IsAlgClosed k]

theorem exists_mem_fibre_of_large_height {G : MvPolynomial (Fin 2) k} (model : IsPlaneModel G x y)
    (hG : G ∈ smallPolysOver D (i '' T) (Fin 2)) (card_lt : T.card + 1 < D)
    (one_le : 1 ≤ Λ) (height_le : ∀ c ∈ T, absLogHeight₁ c ≤ Λ) {P : Place k Ω}
    (above : ∀ l, P ∈ fibre k (![x, y] l) (i (p l))) {j : Fin 2}
    (large : ¬absLogHeight₁ (p j) ≤ D ^ 68 * Λ)
    (t_mem : t ∈ smallFractions D (planeGenerators (i '' T) x y)) :
    ∃ a, P ∈ fibre k t (i a) ∧ (absLogHeight₁ a ≤ Λ → t = algebraMap k Ω (i a)) := by

  classical
  have constant {u a} (mem : u ∈ smallFractions D (planeGenerators (i '' T) x y))
      (value : P ∈ fibre k u (i a)) (low : absLogHeight₁ a ≤ Λ) : u = algebraMap k Ω (i a) := by
    by_contra ne
    have root : p j ∈ smallPolyRoots ((2 * D) ^ 33) (insert a T : Finset F) := by
      rw [← map_mem_smallPolyRoots_iff i.injective, Finset.coe_insert, image_insert_eq]
      exact model.mem_smallPolyRoots_of_mem_fibre hG mem (coord_mem_smallFractions (by omega) j)
        value (above j) ne
    exact large <| absLogHeight₁_le_pow_mul_of_mem_smallPolyRoots (by omega)
      ((T.card_insert_le a).trans_lt card_lt) one_le (by simpa using ⟨low, height_le⟩) root

  have value {q} (hq : q ∈ smallPolyValues D (planeGenerators (i '' T) x y)) :
      ∃ a, P ∈ fibre k q (i a) := by
    obtain ⟨_, mem, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 hq
    obtain ⟨Q, -, rfl⟩ := (image_map_smallPolysOver i).ge mem
    exact ⟨Q.eval p, Q.map_eval i p ▸ P.aeval_mem_fibre above _⟩

  obtain ⟨_, hr, q, hq, unit, rfl⟩ := id t_mem
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (value hr) (value hq)
  have ne : b ≠ 0 := by
    rintro rfl
    have zero : q = algebraMap k Ω (i 0) :=
      constant (mem_smallFractions_of_mem_smallPolyValues hq) hb (by grind [absLogHeight₁_zero])
    exact unit.ne_zero (by simpa using zero)
  have quotient : P ∈ fibre k t (i (b⁻¹ * a)) := by
    simpa [unit.ne_zero] using mul_mem_fibre (inv_mem_fibre hb (by simpa)) ha
  exact ⟨_, quotient, constant t_mem quotient⟩

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] {H : ℝ} {G : MvPolynomial (Fin 2) F}
  (hG : IsPlaneModel (G.map i) x y) (degree_le : G.totalDegree ≤ δ)
  (height_le : ∀ e, absLogHeight₁ (G.coeff e) ≤ H)
include degree_le

omit [NumberField F] in

theorem card_coeffs_le : G.coeffs.card ≤ (δ + 1) ^ 2 := by
  classical
  exact Finset.card_image_le.trans (G.card_support_le_pow_of_totalDegree_le degree_le)

include hG height_le

theorem absLogHeight₁_le_of_finrank_lt (hp : G.eval p = 0) (ht : Transcendental k t)
    (ramified : (finrank k⟮t⟯ Ω : ℤ) < m * (2 * genus k Ω - 2 + (poles k t).support.card))
    (t_mem : t ∈ smallFractions (7 * δ) (planeGenerators (i '' G.coeffs) x y)) (hS : S.Finite)
    (dvd : ∀ P, (∀ l, P ∈ fibre k (![x, y] l) (i (p l))) → ∀ a, P ∈ fibre k t (i a) →
      ∀ v ∉ S, v.ord a < 0 → (m : ℤ) ∣ v.ord a) (j : Fin 2) :
    absLogHeight₁ (p j) ≤
      (15 * δ * m : ℕ) ^ (2 * 10 ^ 8) * (H + truncatedCount S + log (rootDiscr F)) +
        ((15 * δ * m : ℕ) * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by

  obtain ⟨D, hD⟩ : ∃ D, D = (15 * δ * m) ^ 24 := exists_eq
  have degree_le' := (G.totalDegree_map_of_injective i.injective).trans_le degree_le
  have δ_pos := hG.totalDegree_pos.trans_le degree_le'
  have G_mem : G.map i ∈ smallPolysOver (7 * δ) (i '' G.coeffs) (Fin 2) :=
    smallPolysOver_mono le_rfl (G.coe_coeffs_map i)
      (mem_smallPolysOver_coeffs degree_le' (show δ * 2 + (1 + δ) ≤ 7 * δ by omega))
  obtain ⟨s, s_mem, N, N_le, E', E'_mem, hyperbolic, equation : E'.aeval ![t, s ^ m] = 0⟩ :=
    exists_isOrbifoldHyperbolic ht ramified hG degree_le' G_mem t_mem hD.ge
  obtain ⟨E, E_mem, rfl⟩ := (image_map_smallPolysOver i).ge E'_mem

  have sq_le : (15 * δ) ^ 2 ≤ D :=
    calc _ ≤ (15 * δ) ^ 24 := Nat.pow_le_pow_right (by omega) (by simp)
      _ ≤ D := by grw [hD, ← hyperbolic.one_le, mul_one]
  obtain ⟨eight_le, δ_le, card_lt⟩ : 8 ≤ D ∧ 7 * δ ≤ D ∧ G.coeffs.card + 1 < D := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [sq_le, δ_pos, card_coeffs_le degree_le]
  have hH : 0 ≤ H := (absLogHeight₁_nonneg _).trans (height_le 0)
  have count_nonneg := truncatedCount_nonneg (S := S)
  set Λ := H + truncatedCount S + fieldErrorOfDegree F D
  obtain ⟨one_le, H_le, field_le⟩ :
      1 ≤ Λ ∧ H ≤ Λ ∧ truncatedCount S + fieldErrorOfDegree F D ≤ Λ := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [one_le_logDegreeRootDiscr F,
      logDegreeRootDiscr_le_fieldErrorOfDegree (F := F) eight_le]
  have coeff_le : ∀ c ∈ G.coeffs, absLogHeight₁ c ≤ Λ := by
    simp [MvPolynomial.coeffs, (height_le _).trans H_le]

  have one_le_pow (n : ℕ) : (1 : ℝ) ≤ D ^ n := one_le_pow₀ (mod_cast by omega)
  let Λ₁ := D ^ 68 * Λ
  let Λ₂ := D ^ (7 * 10 ^ 6) * Λ₁
  have le₁ : Λ ≤ Λ₁ := le_mul_of_one_le_left (by positivity) (one_le_pow _)
  have le₂ : Λ ≤ Λ₂ := le₁.trans (le_mul_of_one_le_left (by positivity) (one_le_pow _))
  have E_le (e) : absLogHeight₁ (E.coeff e) ≤ Λ₁ := by
    have root : E.coeff e ∈ smallPolyRoots (D ^ 33 + 1) G.coeffs :=
      mem_smallPolyRoots_succ_of_mem_smallPolyValues (coeff_mem_smallPolyValues E_mem e)
    have size_le : D ^ 33 + 1 ≤ (2 * D) ^ 33 := Nat.pow_lt_pow_left (by omega) (by simp)
    exact absLogHeight₁_le_pow_mul_of_mem_smallPolyRoots (by omega) card_lt.le one_le coeff_le
      (smallPolyRoots_mono size_le le_rfl root)

  suffices absLogHeight₁ (p j) ≤ D ^ 68 * Λ₂ by
    have pow_le {a b : ℕ} (le : 24 * a ≤ b) : (D : ℝ) ^ a ≤ (15 * δ * m : ℕ) ^ b := by
      rw [hD, Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Nat.mul_pos (by omega) hyperbolic.one_le)) le
    have one_le_log := one_le_one_add_log_finrank F
    have discr_nonneg := log_rootDiscr_nonneg F
    calc _ ≤ D ^ 68 * Λ₂ := this
      _ = D ^ (7 * 10 ^ 6 + 136) * (H + truncatedCount S + log (rootDiscr F)) +
          D ^ (7 * 10 ^ 6 + 136 + 2 ^ 45) * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * 2) := by
        simp only [Λ₂, Λ₁, Λ, fieldErrorOfDegree]
        generalize 1 + log (finrank ℚ F) = L
        ring
      _ ≤ _ := by
        grw [mul_pow, pow_le (b := 2 * 10 ^ 8) (by simp), pow_le (b := 10 ^ 15) (by simp),
          show 2 ^ 21 * 2 ≤ 10 ^ 15 by simp]

  by_contra large
  have := hG.isFunctionField
  obtain ⟨P, above⟩ : ∃ P : Place k Ω, ∀ l, P ∈ fibre k (![x, y] l) (i (p l)) :=
    hG.exists_mem_fibre (p := i ∘ p) (by simp [← MvPolynomial.eval₂_comp, hp])
  have values {u} (mem : u ∈ smallFractions D (planeGenerators (i '' G.coeffs) x y)) :
      ∃ a, P ∈ fibre k u (i a) ∧ (absLogHeight₁ a ≤ Λ₂ → u = algebraMap k Ω (i a)) :=
    exists_mem_fibre_of_large_height hG (smallPolysOver_mono δ_le le_rfl G_mem) card_lt
      (one_le.trans le₂) (fun c hc ↦ (coeff_le c hc).trans le₂) above large mem
  obtain ⟨a, ha, constant : absLogHeight₁ a ≤ Λ₂ → t = algebraMap k Ω (i a)⟩ :=
    values (smallFractions_mono δ_le le_rfl t_mem)
  obtain ⟨b, hb, -⟩ := values s_mem

  have root : E.eval ![a, b ^ m] = 0 := by
    have point : ∀ l, P ∈ fibre k (![t, s ^ m] l) ((i ∘ ![a, b ^ m]) l) :=
      Fin.forall_fin_two.2 ⟨ha, by simpa using pow_mem_fibre hb m⟩
    rw [← map_eq_zero i, E.map_eval, ← fibre.value_eq (P.aeval_mem_fibre point _), equation,
      map_zero]

  algebraize [i]
  have low : affineAbsLogHeight ![a, b ^ m] ≤ Λ₂ :=
    hyperbolic.affineAbsLogHeight_le E_le root N_le hS (field_le.trans le₁)
      fun v hv ↦ Fin.forall_fin_two.2 ⟨dvd P above a ha v hv, by simp⟩
  have t_eq : t = algebraMap k Ω (i a) :=
    constant ((absLogHeight₁_le_affineAbsLogHeight ![a, b ^ m] 0).trans low)
  exact ht (t_eq ▸ isAlgebraic_algebraMap _)

theorem absLogHeight₁_le_of_two_le_genus (genus : 2 ≤ genus k Ω)
    (hp : MvPolynomial.eval p G = 0) (j : Fin 2) :
    absLogHeight₁ (p j) ≤ (15 * δ) ^ (2 * 10 ^ 8) * (H + log (rootDiscr F)) +
      (15 * δ * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by

  have := hG.isFunctionField
  have degree_le' := (G.totalDegree_map_of_injective i.injective).trans_le degree_le
  have δ_pos := hG.totalDegree_pos.trans_le degree_le'
  have dx := hG.transcendental.diff_ne_zero
  obtain ⟨t, t_mem, ht, simple, -⟩ := exists_small_simplePoles hG degree_le' dx
    (coord_mem_smallFractions δ_pos 0) (Z := ∅) (by simp)

  have ramified : (finrank k⟮t⟯ Ω : ℤ) < 2 * Curve.genus k Ω - 2 + (poles k t).support.card := by
    lia [finrank_eq_card_support simple]

  have bound := absLogHeight₁_le_of_finrank_lt hG degree_le height_le hp (m := 1) ht
    (ramified := by simpa)
    (smallFractions_mono (by omega) subset_rfl t_mem) finite_empty
    (dvd := by simp) j
  rwa [mul_one, truncatedCount_empty, add_zero, Nat.cast_mul, Nat.cast_ofNat] at bound

theorem absLogHeight₁_le_of_places_at_infinity
    (card_infinite : {v : Place k Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n)
    (hyperbolic : 2 < 2 * genus k Ω + n) (hS : S.Finite)
    (hp : MvPolynomial.eval p G = 0) (integral : ∀ v ∉ S, ∀ j, v.valuation F (p j) ≤ 1)
    (j : Fin 2) :
    absLogHeight₁ (p j) ≤
      (225 * δ ^ 3) ^ (2 * 10 ^ 8) * (H + truncatedCount S + log (rootDiscr F)) +
        (225 * δ ^ 3 * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by

  have := hG.isFunctionField
  have degree_le' := (G.totalDegree_map_of_injective i.injective).trans_le degree_le
  classical
  let Z := (poles k x).support ∪ (poles k y).support
  have mem_iff {P} : P ∈ Z ↔ 1 < P.1 x ∨ 1 < P.1 y := by
    simp [Z, poles_apply, P.one_lt_valuation_iff]
  obtain rfl : Z.card = n := by simpa [← mem_iff] using card_infinite
  have card_le : Z.card ≤ δ + δ := by
    grw [Finset.card_union_le, card_support_poles_le, card_support_poles_le,
      hG.finrank_le_totalDegree, hG.finrank_snd_le_totalDegree, degree_le']

  have hδ : 2 ≤ δ := by
    have genus_lt : genus k Ω < δ ^ 2 := hG.genus_lt_totalDegree_sq.trans_le (by gcongr)
    nlinarith only [genus_lt, card_le, hyperbolic]

  let t := x + y ^ (δ + 1)
  have pole {P} (hP : P ∈ Z) : P.ord t < 0 := by
    have bounded : |P.ord x| < δ + 1 := by
      grw [P.abs_ord_le_finrank, hG.finrank_le_totalDegree, degree_le', ← lt_add_one]
    have distinct : P.1 x ≠ P.1 (y ^ (δ + 1)) := fun eq ↦ by
      have multiple : P.ord x = (δ + 1) * P.ord y := by simpa using P.1.ord_congr eq
      have x_unit : P.ord x = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, multiple⟩ bounded
      have y_unit : P.ord y = 0 := by nlinarith
      simp [mem_iff, P.one_lt_valuation_iff, x_unit, y_unit] at hP
    simpa [← P.one_lt_valuation_iff, t, P.1.map_add_of_distinct_val distinct, one_lt_pow_iff]
      using mem_iff.1 hP
  have le_card : Z.card ≤ (poles k t).support.card :=
    Finset.card_le_card fun P hP ↦ by simpa [poles_apply] using pole hP
  obtain ⟨P, x_pole⟩ := exists_one_lt_valuation_of_transcendental hG.transcendental
  have ht : Transcendental k t :=
    P.transcendental_of_ord_ne_zero (pole (mem_iff.2 (.inl x_pole))).ne

  have small : t ∈ smallFractions (7 * δ) (planeGenerators (i '' G.coeffs) x y) :=
    smallFractions_mono (by omega) subset_rfl <| add_mem_smallFractions
      (coord_mem_smallFractions one_pos 0)
      (pow_mem_smallFractions (coord_mem_smallFractions one_pos 1) (δ + 1))
  have degree_lt := calc finrank k⟮t⟯ Ω
    _ ≤ 7 * δ * (2 * δ) := by grw [hG.finrank_le_of_mem_smallFractions small, degree_le']
    _ < 15 * δ ^ 2 := by nlinarith

  have ramified := calc (finrank k⟮t⟯ Ω : ℤ)
    _ < (15 * δ ^ 2 : ℕ) * (1 : ℤ) := by simpa only [mul_one] using mod_cast degree_lt
    _ ≤ (15 * δ ^ 2 : ℕ) * (2 * genus k Ω - 2 + (poles k t).support.card) := by
      gcongr
      lia

  have no_pole {P a v} (above : ∀ l, P ∈ fibre k (![x, y] l) (i (p l)))
      (value : P ∈ fibre k t (i a)) (hv : v ∉ S) : 0 ≤ v.ord a := by
    have sum : P ∈ fibre k t (i (p 0 + p 1 ^ (δ + 1))) := by
      simpa using P.aeval_mem_fibre above (.X 0 + .X 1 ^ (δ + 1))
    obtain rfl : a = p 0 + p 1 ^ (δ + 1) := i.injective (fibre.unique value sum)
    have regular (l) : p l ∈ (v.valuation F).integer := integral v hv l
    exact v.ord_nonneg_iff.2 (add_mem (regular 0) (pow_mem (regular 1) _))

  have bound := absLogHeight₁_le_of_finrank_lt hG degree_le height_le hp ht ramified small hS
    (fun _ above _ value _ hv pole ↦ absurd (no_pole above value hv) pole.not_ge) j

  have parameter : ((15 * δ * (15 * δ ^ 2) : ℕ) : ℝ) = 225 * δ ^ 3 := by
    push_cast
    ring
  rwa [parameter] at bound

end PlaneModel
