import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Approximation/AdelicBox.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Module Real Function Matrix Size
open Subring (logHouseBall)

theorem NumberField.Place.abs_dotProduct_le {F ι : Type} [Field F] [NumberField F] [Fintype ι]
    (w : Place F) {x y : ι → F} {b : ℝ} (le : ∀ l, w.abs (x l) * w.abs (y l) ≤ exp b) :
    w.abs (x ⬝ᵥ y) ≤ exp (b + w.arch * log (Fintype.card ι)) := by
  grw [exp_add, mul_comm, exp_nat_mul, ← le_exp_log]
  exact w.abs.sum_le_card_pow_arch_mul (exp_nonneg b) fun l _ ↦ (map_mul ..).trans_le (le l)

theorem Real.mul_add_log_factorial_le {p m : ℕ} {x : ℝ} (hp : p ≤ m) (one_le : 1 ≤ x) :
    p * x + log p.factorial ≤ (m + 1) ^ 2 * x := by
  grw [log_factorial_le_sq, hp]
  nlinarith [mul_le_mul_of_nonneg_left one_le (sq_nonneg (m : ℝ)), m.cast_nonneg (α := ℝ)]

namespace Subspace

open NumberField

variable {F ι φ : Type} [Field F] [NumberField F] [Fintype ι]

noncomputable abbrev logSize (side : Place F → ι → ℝ) : ℝ := ∑ i, placeAverage (side · i)

variable [DecidableEq ι] {Λ η s : ℝ}

variable (F ι φ Λ) in

structure AdelicBox where

  A : φ → Matrix ι ι (𝓞 F)

  chart : Place F → φ

  side : Place F → ι → ℝ

  det_ne : ∀ c, ((A c).map (algebraMap _ F)).det ≠ 0

  A_mem : ∀ c i l, A c i l ∈ logHouseBall ⊤ Λ

  side_nonneg : ∀ w i, 0 ≤ side w i

  field_le : logDegreeRootDiscr F ≤ Λ

  primes_le : ∃ T, T.Finite ∧ truncatedCount T ≤ Λ ∧ ∀ v ∉ T, side (.finite v) = 0

namespace AdelicBox

variable (B : AdelicBox F ι φ Λ) {Y : Matrix ι ι F} {t : ι → ℝ} {μ : Place F → ℝ} {x y : ι → F}

def frame (c : φ) : Matrix ι ι F := (B.A c).map (algebraMap _ F)

def Fits (μ : Place F → ℝ) (x : ι → F) : Prop :=
  ∀ w i, w.abs ((B.frame (B.chart w) *ᵥ x) i) ≤ exp (B.side w i + μ w)

def IsShort (t : ι → ℝ) (Y : Matrix ι ι F) : Prop := ∀ a, B.Fits (·.arch * t a) (Y.col a)

include B in
theorem one_le : 1 ≤ Λ := (one_le_logDegreeRootDiscr F).trans B.field_le

include B in
theorem bound_nonneg : 0 ≤ Λ := zero_le_one.trans B.one_le

theorem hasFiniteSupport_side (i : ι) : (B.side · i).HasFiniteSupport := by

  obtain ⟨T, finite, -, outside : ∀ v ∉ T, B.side (.finite v) = 0⟩ := B.primes_le
  rw [Place.hasFiniteSupport_iff_comp_finite]
  exact finite.subset (support_subset_iff'.2 fun v hv ↦ by simp [outside v hv])

theorem logSize_nonneg : 0 ≤ logSize B.side :=
  Finset.sum_nonneg fun i _ ↦ placeAverage_nonneg (B.side_nonneg · i)

theorem abs_frame_le (w : Place F) (c i l) : w.abs (B.frame c i l) ≤ exp (w.arch * Λ) :=
  abs_le_of_mem_logHouseBall (B.A_mem c i l) w

theorem det_frame_ne_zero (c : φ) : (B.frame c).det ≠ 0 := B.det_ne c

theorem abs_det_submatrix_le {κ : Type} [Fintype κ] [DecidableEq κ] (le : Fintype.card κ ≤ (Fintype.card ι))
    (w : Place F) (c : φ) (r s : κ → ι) :
    w.abs ((B.frame c).submatrix r s).det ≤ exp (w.arch * (((Fintype.card ι) + 1) ^ 2 * Λ)) :=
  calc _ ≤ exp (w.arch * (Fintype.card κ * Λ + log (Fintype.card κ).factorial)) := by

        simpa [mul_add, mul_left_comm] using
          w.abs.det_le_exp (a := fun _ ↦ w.arch * Λ) (b := 0) (by simp [B.abs_frame_le])
    _ ≤ _ := by grw [mul_add_log_factorial_le le B.one_le]

variable [Fintype φ]

def error (_ : AdelicBox F ι φ Λ) : ℝ := ((Fintype.card φ) + 2) * ((Fintype.card ι) + 1) ^ 2 * Λ

theorem two_mul_le_error : 2 * ((Fintype.card ι) + 1) ^ 2 * Λ ≤ (error B) := by
  grw [error, ← ((Fintype.card φ)).cast_nonneg, zero_add]
  exact B.bound_nonneg

theorem add_log_le_error : Λ + log (Fintype.card ι) ≤ (error B) := by
  grw [log_le_self ((Fintype.card ι)).cast_nonneg, ← B.two_mul_le_error]
  nlinarith [mul_le_mul_of_nonneg_left B.one_le ((Fintype.card ι)).cast_nonneg, sq_nonneg ((Fintype.card ι) : ℝ), B.one_le]

theorem le_error : Λ ≤ (error B) := le_mul_of_one_le_left (by positivity [B.one_le]) (by bound)

theorem error_pos : 0 < (error B) := by linarith [B.one_le, B.le_error]

variable (Y t) in

structure IsMinkowskiBasis : Prop where

  det_ne : Y.det ≠ 0

  short : B.IsShort t Y

  sum_le : logSize B.side + ∑ i, t i ≤ (error B)

theorem exists_abs_cramer_le : ∃ δ : Place F → ℝ, δ.HasFiniteSupport ∧ (∀ w, 0 ≤ δ w) ∧
    placeAverage δ + (Fintype.card ι) * Λ ≤ (error B) ∧ ∀ {Y t μ x}, B.IsShort t Y → B.Fits μ x → ∀ (w : Place F) i,
      w.abs (cramer Y x i) ≤ exp (∑ k, B.side w k + w.arch * (∑ a, t a - t i) + μ w + δ w) := by

  have finiteArch := Place.hasFiniteSupport_arch (K := F)
  let D (c : φ) := (B.frame c).det⁻¹
  have one_le := B.one_le
  have finiteD := (Place.hasFiniteSupport_log_iSup_abs D).posLog
  refine ⟨fun w ↦ log⁺ (⨆ c, w.abs (D c)) + w.arch * log ((Fintype.card ι)).factorial, by fun_prop,
    fun w ↦ add_nonneg posLog_nonneg (by positivity), ?mean, fun {Y t μ x} short fits w i ↦ ?bound⟩
  case mean =>
    have D_le (c) : absLogHeight₁ (D c) ≤ ((Fintype.card ι) + 1) ^ 2 * Λ :=
      calc _ = absLogHeight₁ (B.frame c).det := absLogHeight₁_inv _
        _ ≤ _ := (absLogHeight₁_le_placeAverage (fun w ↦ by positivity)
          (B.abs_det_submatrix_le le_rfl · c id id)).trans_eq (placeAverage_arch_mul _)
    calc _ = affineAbsLogHeight D + ((Fintype.card ι) * Λ + log ((Fintype.card ι)).factorial) := by
          rw [placeAverage_add, placeAverage_arch_mul, affineAbsLogHeight_eq_placeAverage]
          ring
      _ ≤ (Fintype.card φ) * (((Fintype.card ι) + 1) ^ 2 * Λ) + ((Fintype.card ι) + 1) ^ 2 * Λ := by
          grw [affineAbsLogHeight_le_mul le_rfl D_le, mul_add_log_factorial_le le_rfl one_le]
      _ ≤ ((Fintype.card φ) + 2) * ((Fintype.card ι) + 1) ^ 2 * Λ := by nlinarith
  case bound =>
    let A := B.frame (B.chart w)
    have entry_le (k a) : w.abs ((A * Y.updateCol i x) k a) ≤
        exp (B.side w k + update (w.arch * t ·) i (μ w) a) := by
      obtain rfl | ne := eq_or_ne a i
      · simpa [Matrix.mul_apply] using! fits w k
      · simpa [Matrix.mul_apply, ne] using! short a w k
    calc _ = w.abs (A * Y.updateCol i x).det * w.abs (D (B.chart w)) := by
          rw [← map_mul, det_mul, mul_comm A.det, mul_inv_cancel_right₀ (B.det_frame_ne_zero _)]
          rfl
      _ ≤ exp (∑ k, B.side w k + ∑ a, update (w.arch * t ·) i (μ w) a +
            w.arch * log ((Fintype.card ι)).factorial) * exp (log⁺ (⨆ c, w.abs (D c))) := by
          grw [w.abs.det_le_exp entry_le, w.abs_le_exp_posLog_iSup D]
      _ = _ := by

          simp [← exp_add, Finset.sum_update_of_mem, ← Finset.mul_sum]
          ring

variable {B}

theorem cramer_eq_zero (short : B.IsShort t Y) (fits : B.Fits μ x) (finite : μ.HasFiniteSupport)
    {i : ι} (lt : placeAverage μ + (logSize B.side + ∑ a, t a + (error B)) < t i) : cramer Y x i = 0 := by

  have finiteArch := Place.hasFiniteSupport_arch (K := F)
  have finiteSide := B.hasFiniteSupport_side
  obtain ⟨δ, δ_finite, -, mean_le, cramer_le⟩ := B.exists_abs_cramer_le
  by_contra ne
  have nonneg := placeAverage_nonneg_of_abs_le ne (cramer_le short fits · i)
  rw [placeAverage_add, placeAverage_add, placeAverage_add, placeAverage_sum,
    placeAverage_arch_mul] at nonneg
  linarith [show 0 ≤ (Fintype.card ι) * Λ by positivity [B.one_le]]

theorem IsShort.nonneg [Nonempty ι] (short : B.IsShort t Y) (hY : Y.det ≠ 0) :
    0 ≤ logSize B.side + ∑ a, t a + (error B) := by

  obtain ⟨i⟩ := ‹Nonempty ι›
  by_contra! neg
  apply hY
  calc Y.det = cramer Y (Y.col i) i := congrArg det (Y.updateCol_eq_self i).symm
    _ = 0 := cramer_eq_zero short (short i) (Place.hasFiniteSupport_arch.mul_left (fun _ ↦ t i)) (by simpa using neg)

theorem height_le (fits : B.Fits (·.arch * s) y) :
    (y ≠ 0 → absLogHeight y ≤ logSize B.side + (error B) + s) ∧
      (0 ≤ s → affineAbsLogHeight y ≤ logSize B.side + (error B) + s) := by

  have finiteArch := Place.hasFiniteSupport_arch (K := F)
  have finiteSide := B.hasFiniteSupport_side
  obtain ⟨δ, δ_finite, δ_nonneg, mean_le, cramer_le⟩ := B.exists_abs_cramer_le
  have one_le := B.one_le
  have units : B.IsShort (fun _ ↦ Λ) 1 := fun a w i ↦ by
    grw [← B.side_nonneg]
    simpa [← Matrix.mul_apply, mulVec, dotProduct] using B.abs_frame_le w _ i a
  let β (w : Place F) := ∑ i, B.side w i + w.arch * ((Fintype.card ι) * Λ) + w.arch * s + δ w
  have local_le (w : Place F) (l) : w.abs (y l) ≤ exp (β w) := by
    have le := cramer_le units fits w l
    grw [sub_le_self _ (by positivity)] at le
    simpa using le
  have finiteBeta : β.HasFiniteSupport := by unfold β; fun_prop
  have average_le : placeAverage β ≤ logSize B.side + (error B) + s := by
    rw [placeAverage_add, placeAverage_add, placeAverage_add, placeAverage_sum,
      placeAverage_arch_mul, placeAverage_arch_mul]
    linarith
  refine ⟨fun ne ↦ (absLogHeight_le_placeAverage ne local_le).trans average_le, fun nonneg ↦ ?_⟩
  have β_nonneg (w) : 0 ≤ β w := by positivity [δ_nonneg w, Fintype.sum_nonneg (B.side_nonneg w)]
  grw [affineAbsLogHeight_le_placeAverage β_nonneg local_le, average_le]

theorem exists_isMinkowskiBasis (side_mem : ∀ w i, B.side w i ∈ w.valueGroup) :
    ∃ Y t, B.IsMinkowskiBasis Y t := by

  let N : AdelicNorm F (ι → F) ι :=
    { forms w := (B.frame (B.chart w)).toLin'
      side := B.side
      injective _ := mulVec_injective_of_det_ne_zero (B.det_frame_ne_zero _)
      finite_range := (Set.finite_range _).subset <|
        Set.range_comp_subset_range B.chart fun c ↦ (B.frame c).toLin'
      hasFiniteSupport_side := .pi B.hasFiniteSupport_side
      side_mem }
  have one_le := B.one_le
  obtain ⟨y, t, short, minkowski : ∑ a, t a ≤ N.height ⊤ + ((Fintype.card ι) + 1) ^ 2 * logDegreeRootDiscr F⟩ :=
    N.exists_basis_isShort_sum_le_height (ι := ι) (by simp)
  have finite := hasFiniteSupport_log_abs_apply (fun c ↦ (B.frame c).det) B.chart
  have log_le (w : Place F) : log (w.abs (B.frame (B.chart w)).det) ≤ w.arch * (((Fintype.card ι) + 1) ^ 2 * Λ) :=
    (log_le_iff_le_exp (w.abs.pos (B.det_ne _))).2 (B.abs_det_submatrix_le le_rfl w _ id id)
  have finiteArch := Place.hasFiniteSupport_arch (K := F)
  have finiteSide := B.hasFiniteSupport_side
  have volume := calc N.height ⊤
    _ = placeAverage fun w ↦ log (w.abs (B.frame (B.chart w)).det) - ∑ i, B.side w i := by
        simp [AdelicNorm.height_top_eq, N]
    _ ≤ ((Fintype.card ι) + 1) ^ 2 * Λ - logSize B.side := by
        grw [placeAverage_sub, placeAverage_sum, placeAverage_mono log_le, placeAverage_arch_mul]
  refine ⟨(Pi.basisFun F ι).toMatrix y, t, ((Pi.basisFun F ι).isUnit_det y).ne_zero,
    fun a ↦ N.isShort_iff.1 (short a), ?_⟩

  calc logSize B.side + ∑ a, t a ≤ 2 * ((Fintype.card ι) + 1) ^ 2 * Λ := by
        grw [minkowski, volume, B.field_le]
        linarith
    _ ≤ (error B) := B.two_mul_le_error

end AdelicBox

variable (F ι φ) in

structure FormSystem where

  frame : φ → Matrix ι ι F

  independent : ∀ c, LinearIndependent F (frame c)

  places : Finset (Place F)

  chart : Place F → φ

namespace FormSystem

variable (S : FormSystem F ι φ) (x : ι → F)

noncomputable abbrev value (w : Place F) (i : ι) : F := S.frame (S.chart w) i ⬝ᵥ x

open Classical in

noncomputable def proximity (w : Place F) (i : ι) : ℝ :=
  if w ∈ S.places then (log (⨆ l, w.abs (x l)) - log (w.abs (S.value x w i)))⁺ else 0

omit [DecidableEq ι] in
theorem le_proximity {w : Place F} (hw : w ∈ S.places) (i : ι) :
    log (⨆ l, w.abs (x l)) - log (w.abs (S.value x w i)) ≤ S.proximity x w i :=
  (le_posPart _).trans_eq (ite_eq_left hw).symm

omit [DecidableEq ι] in
theorem hasFiniteSupport_proximity (i : ι) : (S.proximity x · i).HasFiniteSupport :=
  S.places.finite_toSet.subset fun _ ↦ not_imp_comm.1 fun off ↦ ite_eq_right off

variable (height_le : ∀ c i, affineAbsLogHeight (S.frame c i) ≤ η)
  (data_le : η + logDegreeRootDiscr F ≤ Λ)
include height_le data_le

omit [DecidableEq ι] in

theorem exists_integral_form (f i) : ∃ c ∈ logHouseBall (F := F) ⊤ Λ, (c : F) ≠ 0 ∧
    ∃ a : ι → 𝓞 F, (∀ l, a l ∈ logHouseBall ⊤ Λ) ∧ ∀ l, (a l : F) = c * S.frame f i l := by

  obtain ⟨c, c_ne, mem⟩ :=
    exists_mul_mem_logHouseBall ((add_le_add_left (height_le f i) _).trans data_le)
  obtain ⟨c, c_mem, rfl⟩ := mul_one c ▸ mem none
  choose a a_mem a_eq using fun l ↦ mem (some l)
  exact ⟨c, c_mem, c_ne, a, a_mem, a_eq⟩

theorem exists_box [Fintype φ] (hη : 0 ≤ η)
    (primes_le : truncatedCount {v | .finite v ∈ S.places} ≤ Λ) :
    ∃ (B : AdelicBox F ι φ Λ) (μ : Place F → ℝ), (∀ f i, absLogHeight (B.frame f i) ≤ η) ∧
      (∀ w i, B.side w i ∈ w.valueGroup) ∧
      logSize B.side = ((Fintype.card ι) - 1) * logSize (S.proximity x) ∧ B.Fits μ x ∧ μ.HasFiniteSupport ∧
      placeAverage μ ≤ absLogHeight x - logSize (S.proximity x) + B.error := by

  choose c c_mem c_ne A A_mem A_eq using S.exists_integral_form height_le data_le
  have frame_eq (f) : (of (A f)).map (algebraMap _ F) = of fun i l ↦ c f i * S.frame f i l :=
    Matrix.ext (A_eq f)
  have finiteArch := Place.hasFiniteSupport_arch (K := F)
  have finitePr := S.hasFiniteSupport_proximity x
  have finiteLg := Place.hasFiniteSupport_log_iSup_abs x
  let P (w : Place F) := ∑ i, S.proximity x w i
  have finiteP : P.HasFiniteSupport := by unfold P; fun_prop
  have nonneg (w i) : 0 ≤ S.proximity x w i := by simp [proximity, ite_nonneg]
  let B : AdelicBox F ι φ Λ :=
    { A f := of (A f)
      chart := S.chart
      side w i := P w - S.proximity x w i
      det_ne f := by
        rw [frame_eq, det_mul_column]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ c_ne f i) <| IsUnit.ne_zero <|
          (isUnit_iff_isUnit_det _).1 (linearIndependent_row_iff_isUnit.1 (S.independent f))
      A_mem
      side_nonneg w i := sub_nonneg.2 (Finset.single_le_sum (fun i _ ↦ nonneg w i) (by simp))
      field_le := (le_add_of_nonneg_left (by positivity)).trans data_le
      primes_le := ⟨_, S.places.finite_toSet.preimage fun _ _ _ _ ↦ Place.finite.inj, primes_le,
        by simp +contextual [P, proximity, funext_iff]⟩ }
  refine ⟨B, fun w ↦ log (⨆ l, w.abs (x l)) - P w + w.arch * (Λ + log (Fintype.card ι)),
    fun f i ↦ ?frames, fun w i ↦ ?mem, ?volume, fun w i ↦ ?fits, by fun_prop, ?mean⟩
  case frames =>
    rw [AdelicBox.frame, frame_eq]
    calc _ = absLogHeight (S.frame f i) := absLogHeight_const_mul _ (c_ne f i)
      _ ≤ η := (absLogHeight_le_affineAbsLogHeight _).trans (height_le f i)
  case mem =>
    have mem (i) : S.proximity x w i ∈ w.valueGroup := by
      simp [proximity, posPart_def, max_def, ite_mem, sub_mem, w.log_iSup_abs_mem, w.log_abs_mem]
    exact sub_mem (sum_mem fun i _ ↦ mem i) (mem i)
  case volume =>
    have mean_eq (i) : placeAverage (B.side · i) =
        logSize (S.proximity x) - placeAverage (S.proximity x · i) := by
      rw [placeAverage_sub, placeAverage_sum]
    simp [logSize, mean_eq, sub_mul]
  case fits =>
    change w.abs ((B.frame (S.chart w) *ᵥ x) i) ≤ exp (P w - S.proximity x w i + _)
    obtain eq | eq : S.proximity x w i = 0 ∨
        S.proximity x w i = log (⨆ l, w.abs (x l)) - log (w.abs (S.value x w i)) := by
      grind [proximity, posPart_def]
    ·
      calc _ ≤ exp (w.arch * Λ + log (⨆ l, w.abs (x l)) + w.arch * log (Fintype.card ι)) :=
            w.abs_dotProduct_le fun l ↦ by grw [B.abs_frame_le, w.abs_le_exp_log_iSup x l, exp_add]
        _ = _ := by rw [eq]; ring_nf
    ·
      calc _ = w.abs (c (S.chart w) i) * w.abs (S.value x w i) := by
            rw [← map_mul, AdelicBox.frame, frame_eq]
            exact congrArg _ (smul_dotProduct (c _ i : F) (S.frame _ i) x)
        _ ≤ exp (w.arch * (Λ + log (Fintype.card ι))) * exp (log (w.abs (S.value x w i))) := by
            grw [abs_le_of_mem_logHouseBall (c_mem ..), ← le_exp_log,
              ← log_natCast_nonneg, add_zero]
        _ = _ := by rw [eq, ← exp_add]; ring_nf
  case mean =>
    grw [placeAverage_add, placeAverage_sub, placeAverage_sum, placeAverage_arch_mul,
      absLogHeight_eq_placeAverage, B.add_log_le_error]

end FormSystem

end Subspace
