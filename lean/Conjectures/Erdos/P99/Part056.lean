import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part037
import Conjectures.Erdos.P99.Part039
import Conjectures.Erdos.P99.Part042
import Conjectures.Erdos.P99.Part047
import Conjectures.Erdos.P99.Part048
import Conjectures.Erdos.P99.Part052
import Conjectures.Erdos.P99.Part053
import Conjectures.Erdos.P99.Part054

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- Erdos99Lean.ConvexPerimeter
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def supportFn (K : Set R2d) (u : R2d) : ℝ :=
  sSup ((fun x : R2d => inner ℝ x u) '' K)
noncomputable def convexPerimeter (K : Set R2d) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFn K (Erdos99.unitVec θ)
noncomputable def inRadius (K : Set R2d) : ℝ :=
  sSup {r : ℝ | ∃ c : R2d, Metric.closedBall c r ⊆ K}
noncomputable def planeArea (K : Set R2d) : ℝ :=
  (MeasureTheory.volume K).toReal
theorem exists_closedBall_zero {K : Set R2d} (hK : Bornology.IsBounded K) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ Metric.closedBall 0 R := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : R2d)).1 hK
  exact ⟨max R 0, le_max_right _ _, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
theorem bddAbove_inner_image {K : Set R2d} (hK : Bornology.IsBounded K) (u : R2d) :
    BddAbove ((fun x : R2d => inner ℝ x u) '' K) := by
  obtain ⟨R, -, hR⟩ := exists_closedBall_zero hK
  refine ⟨R * ‖u‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR hx)
  show inner ℝ x u ≤ R * ‖u‖
  calc inner ℝ x u ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
    _ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right hx' (norm_nonneg u)
theorem inner_le_supportFn {K : Set R2d} (hK : Bornology.IsBounded K) {x : R2d} (hx : x ∈ K) (u : R2d) :
    inner ℝ x u ≤ supportFn K u :=
  le_csSup (bddAbove_inner_image hK u) ⟨x, hx, rfl⟩
theorem supportFn_le {K : Set R2d} (hne : K.Nonempty) {u : R2d} {a : ℝ} (h : ∀ x ∈ K, inner ℝ x u ≤ a) :
    supportFn K u ≤ a := by
  unfold supportFn
  apply csSup_le (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx
theorem dirWidth_eq_supportFn_add {K : Set R2d} (hne : K.Nonempty) (hK : Bornology.IsBounded K) (u : R2d) :
    dirWidth K u = supportFn K u + supportFn K (-u) := by
  apply le_antisymm
  · unfold dirWidth
    apply csSup_le ((hne.prod hne).image _)
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hx' : x ∈ K := hx
    have hy' : y ∈ K := hy
    show inner ℝ (x - y) u ≤ supportFn K u + supportFn K (-u)
    have h1 := inner_le_supportFn hK hx' u
    have h2 := inner_le_supportFn hK hy' (-u)
    rw [inner_sub_left]
    rw [inner_neg_right] at h2
    linarith
  · have key : ∀ y ∈ K, inner ℝ y (-u) ≤ dirWidth K u - supportFn K u := by
      intro y hy
      have h : supportFn K u ≤ dirWidth K u - inner ℝ y (-u) := by
        apply supportFn_le hne
        intro x hx
        have h3 := inner_le_dirWidth hK hx hy u
        rw [inner_sub_left] at h3
        rw [inner_neg_right]
        linarith
      linarith
    have h4 := supportFn_le hne key
    linarith
theorem supportFn_le_add {K : Set R2d} (hne : K.Nonempty) {R : ℝ} (hR : K ⊆ Metric.closedBall 0 R) (u v : R2d) :
    supportFn K u ≤ supportFn K v + R * ‖u - v‖ := by
  have hK : Bornology.IsBounded K := Metric.isBounded_closedBall.subset hR
  apply supportFn_le hne
  intro x hx
  have h1 := inner_le_supportFn hK hx v
  have h2 : inner ℝ x (u - v) ≤ R * ‖u - v‖ :=
    (real_inner_le_norm x (u - v)).trans
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 (hR hx)) (norm_nonneg _))
  rw [inner_sub_right] at h2
  linarith
theorem continuous_supportFn {K : Set R2d} (hne : K.Nonempty) (hK : Bornology.IsBounded K) :
    Continuous (supportFn K) := by
  obtain ⟨R, hR0, hR⟩ := exists_closedBall_zero hK
  have hL : LipschitzWith (Real.toNNReal R) (supportFn K) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.coe_toNNReal R hR0, Real.dist_eq, dist_eq_norm]
    have h1 := supportFn_le_add hne hR u v
    have h2 := supportFn_le_add hne hR v u
    rw [norm_sub_rev v u] at h2
    rw [abs_le]
    constructor <;> linarith
  exact hL.continuous
theorem continuous_unitVec : Continuous Erdos99.unitVec := by
  unfold Erdos99.unitVec
  fun_prop
theorem unitVec_add_pi (θ : ℝ) : Erdos99.unitVec (θ + Real.pi) = -Erdos99.unitVec θ := by
  ext i
  fin_cases i <;> simp [Erdos99.unitVec, Real.cos_add_pi, Real.sin_add_pi]
theorem barbier {K : Set R2d} (hne : K.Nonempty) (hK : Bornology.IsBounded K) {D : ℝ}
    (hw : ∀ u : R2d, ‖u‖ = 1 → dirWidth K u = D) : convexPerimeter K = Real.pi * D := by
  have hf : Continuous (fun θ : ℝ => supportFn K (Erdos99.unitVec θ)) :=
    (continuous_supportFn hne hK).comp continuous_unitVec
  have hg : Continuous (fun θ : ℝ => supportFn K (Erdos99.unitVec (θ + Real.pi))) :=
    hf.comp (continuous_add_const Real.pi)
  have hsum : ∀ θ : ℝ,
      supportFn K (Erdos99.unitVec θ) + supportFn K (Erdos99.unitVec (θ + Real.pi)) = D := by
    intro θ
    rw [unitVec_add_pi, ← dirWidth_eq_supportFn_add hne hK]
    exact hw _ (Erdos99.norm_unitVec θ)
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) =
      (∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec θ)) +
        ∫ θ in Real.pi..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) =
      ∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec (θ + Real.pi)) := by
    have e := intervalIntegral.integral_comp_add_right (fun θ => supportFn K (Erdos99.unitVec θ))
      (a := 0) (b := Real.pi) Real.pi
    simp only [zero_add] at e
    rw [e, show Real.pi + Real.pi = 2 * Real.pi by ring]
  have h3 : (∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec θ)) +
      ∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec (θ + Real.pi)) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (supportFn K (Erdos99.unitVec θ) + supportFn K (Erdos99.unitVec (θ + Real.pi))) :=
    (intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  unfold convexPerimeter
  rw [h1, h2, h3]
  simp only [hsum]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
theorem dirWidth_le_diam {K : Set R2d} (hne : K.Nonempty) (hK : Bornology.IsBounded K) {u : R2d} (hu : ‖u‖ = 1) :
    dirWidth K u ≤ Metric.diam K := by
  unfold dirWidth
  apply csSup_le ((hne.prod hne).image _)
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  have hx' : x ∈ K := hx
  have hy' : y ∈ K := hy
  show inner ℝ (x - y) u ≤ Metric.diam K
  calc inner ℝ (x - y) u ≤ ‖x - y‖ * ‖u‖ := real_inner_le_norm _ _
    _ = dist x y := by rw [hu, mul_one, dist_eq_norm]
    _ ≤ Metric.diam K := Metric.dist_le_diam_of_mem hK hx' hy'
theorem convexPerimeter_eq_integral_dirWidth {K : Set R2d} (hne : K.Nonempty) (hK : Bornology.IsBounded K) :
    convexPerimeter K = ∫ θ in (0 : ℝ)..Real.pi, dirWidth K (Erdos99.unitVec θ) := by
  have hf : Continuous (fun θ : ℝ => supportFn K (Erdos99.unitVec θ)) :=
    (continuous_supportFn hne hK).comp continuous_unitVec
  have hg : Continuous (fun θ : ℝ => supportFn K (Erdos99.unitVec (θ + Real.pi))) :=
    hf.comp (continuous_add_const Real.pi)
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) =
      (∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec θ)) +
        ∫ θ in Real.pi..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) =
      ∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec (θ + Real.pi)) := by
    have e := intervalIntegral.integral_comp_add_right (fun θ => supportFn K (Erdos99.unitVec θ))
      (a := 0) (b := Real.pi) Real.pi
    simp only [zero_add] at e
    rw [e, show Real.pi + Real.pi = 2 * Real.pi by ring]
  have h3 : (∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec θ)) +
      ∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec (θ + Real.pi)) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (supportFn K (Erdos99.unitVec θ) + supportFn K (Erdos99.unitVec (θ + Real.pi))) :=
    (intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  unfold convexPerimeter
  rw [h1, h2, h3]
  apply intervalIntegral.integral_congr
  intro θ _
  show supportFn K (Erdos99.unitVec θ) + supportFn K (Erdos99.unitVec (θ + Real.pi)) =
    dirWidth K (Erdos99.unitVec θ)
  rw [unitVec_add_pi, dirWidth_eq_supportFn_add hne hK]
theorem convexPerimeter_le_pi_mul_diam {K : Set R2d} (hne : K.Nonempty) (hK : Bornology.IsBounded K) :
    0 ≤ convexPerimeter K ∧ convexPerimeter K ≤ Real.pi * Metric.diam K := by
  rw [convexPerimeter_eq_integral_dirWidth hne hK]
  have hc : Continuous (fun θ : ℝ => dirWidth K (Erdos99.unitVec θ)) :=
    (((continuous_supportFn hne hK).comp continuous_unitVec).add
      ((continuous_supportFn hne hK).comp continuous_unitVec.neg)).congr
      (fun θ => (dirWidth_eq_supportFn_add hne hK (Erdos99.unitVec θ)).symm)
  constructor
  · apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro θ _
    obtain ⟨k, hk⟩ := hne
    have h0 := inner_le_dirWidth hK hk hk (Erdos99.unitVec θ)
    rwa [sub_self, inner_zero_left] at h0
  · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.pi_pos.le
      (hc.intervalIntegrable 0 Real.pi)
      ((continuous_const (y := Metric.diam K)).intervalIntegrable 0 Real.pi)
      (fun θ _ => dirWidth_le_diam hne hK (Erdos99.norm_unitVec θ))
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
theorem convexPerimeter_mono {K K' : Set R2d} (hne : K.Nonempty) (hK' : Bornology.IsBounded K') (hKK' : K ⊆ K') :
    convexPerimeter K ≤ convexPerimeter K' := by
  have hK : Bornology.IsBounded K := hK'.subset hKK'
  have hne' : K'.Nonempty := hne.mono hKK'
  unfold convexPerimeter
  apply intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith [Real.pi_pos])
    (((continuous_supportFn hne hK).comp continuous_unitVec).intervalIntegrable 0 (2 * Real.pi))
    (((continuous_supportFn hne' hK').comp continuous_unitVec).intervalIntegrable 0 (2 * Real.pi))
  intro θ _
  exact supportFn_le hne (fun x hx => inner_le_supportFn hK' (hKK' hx) _)
theorem supportFn_closedBall (c : R2d) {r : ℝ} (hr : 0 ≤ r) (u : R2d) :
    supportFn (Metric.closedBall c r) u = inner ℝ c u + r * ‖u‖ := by
  apply le_antisymm
  · apply supportFn_le ⟨c, Metric.mem_closedBall_self hr⟩
    intro x hx
    have hxc : ‖x - c‖ ≤ r := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 hx
    have h1 : inner ℝ (x - c) u ≤ r * ‖u‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxc (norm_nonneg u))
    rw [inner_sub_left] at h1
    linarith
  · rcases eq_or_ne u 0 with hu | hu
    · rw [hu, inner_zero_right, norm_zero, mul_zero, add_zero]
      have h0 := inner_le_supportFn (K := Metric.closedBall c r) Metric.isBounded_closedBall
        (Metric.mem_closedBall_self hr) (0 : R2d)
      rwa [inner_zero_right] at h0
    · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hn' : ‖u‖ ≠ 0 := hn.ne'
      have hxm : c + (r / ‖u‖) • u ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr hn.le), div_mul_cancel₀ r hn']
      have hval : inner ℝ (c + (r / ‖u‖) • u) u = inner ℝ c u + r * ‖u‖ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          div_mul_cancel₀ r hn']
      rw [← hval]
      exact inner_le_supportFn Metric.isBounded_closedBall hxm u
theorem convexPerimeter_closedBall (c : R2d) {r : ℝ} (hr : 0 ≤ r) :
    convexPerimeter (Metric.closedBall c r) = 2 * Real.pi * r := by
  unfold convexPerimeter
  have e : ∀ θ : ℝ, supportFn (Metric.closedBall c r) (Erdos99.unitVec θ) =
      c 0 * Real.cos θ + c 1 * Real.sin θ + r := by
    intro θ
    rw [supportFn_closedBall c hr, Erdos99.norm_unitVec, mul_one, Erdos99.inner_unitVec]
  simp only [e]
  have hi1 : IntervalIntegrable (fun θ : ℝ => c 0 * Real.cos θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => c 1 * Real.sin θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ : ℝ => c 0 * Real.cos θ + c 1 * Real.sin θ) MeasureTheory.volume 0
      (2 * Real.pi) := hi1.add hi2
  have hi4 : IntervalIntegrable (fun _ : ℝ => r) MeasureTheory.volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi3 hi4, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos, integral_sin,
    intervalIntegral.integral_const]
  simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_zero, Real.cos_two_pi, smul_eq_mul]
  ring
theorem dirWidth_closedBall (c : R2d) {r : ℝ} (hr : 0 ≤ r) {u : R2d} (hu : ‖u‖ = 1) :
    dirWidth (Metric.closedBall c r) u = 2 * r := by
  rw [dirWidth_eq_supportFn_add ⟨c, Metric.mem_closedBall_self hr⟩ Metric.isBounded_closedBall,
    supportFn_closedBall c hr, supportFn_closedBall c hr, inner_neg_right, norm_neg, hu]
  ring
theorem le_of_closedBall_subset {c c' : R2d} {r R : ℝ} (hr : 0 ≤ r)
    (h : Metric.closedBall c r ⊆ Metric.closedBall c' R) : r ≤ R := by
  have he : ‖Erdos99.unitVec 0‖ = 1 := Erdos99.norm_unitVec 0
  have h1 : c + r • Erdos99.unitVec 0 ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hr]
  have h2 : c - r • Erdos99.unitVec 0 ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hr]
  have h3 := Metric.mem_closedBall.1 (h h1)
  have h4 := Metric.mem_closedBall.1 (h h2)
  have h5 : dist (c + r • Erdos99.unitVec 0) (c - r • Erdos99.unitVec 0) = 2 * r := by
    have e : c + r • Erdos99.unitVec 0 - (c - r • Erdos99.unitVec 0) = (2 * r) • Erdos99.unitVec 0 := by
      rw [two_mul, add_smul]
      abel
    rw [dist_eq_norm, e, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h6 := dist_triangle_right (c + r • Erdos99.unitVec 0) (c - r • Erdos99.unitVec 0) c'
  linarith
theorem bddAbove_inRadii {K : Set R2d} (hK : Bornology.IsBounded K) :
    BddAbove {r : ℝ | ∃ c : R2d, Metric.closedBall c r ⊆ K} := by
  obtain ⟨R, hR0, hR⟩ := exists_closedBall_zero hK
  refine ⟨R, ?_⟩
  rintro r ⟨c, hc⟩
  rcases lt_or_ge r 0 with h | h
  · linarith
  · exact le_of_closedBall_subset h (hc.trans hR)
theorem le_inRadius {K : Set R2d} (hK : Bornology.IsBounded K) {c : R2d} {r : ℝ}
    (h : Metric.closedBall c r ⊆ K) : r ≤ inRadius K :=
  le_csSup (bddAbove_inRadii hK) ⟨c, h⟩
theorem half_dist_le_encRadius {K : Set R2d} (hK : Bornology.IsBounded K) {x y : R2d} (hx : x ∈ K)
    (hy : y ∈ K) : dist x y / 2 ≤ encRadius K := by
  apply le_csInf
  · obtain ⟨R, -, hR⟩ := exists_closedBall_zero hK
    exact ⟨R, 0, hR⟩
  · rintro r ⟨c, hc⟩
    have h1 := Metric.mem_closedBall.1 (hc hx)
    have h2 := Metric.mem_closedBall.1 (hc hy)
    have h3 := dist_triangle_right x y c
    linarith
theorem dist_le_of_constWidth {K : Set R2d} (hne : K.Nonempty) (hK : Bornology.IsBounded K) {D : ℝ}
    (hw : ∀ u : R2d, ‖u‖ = 1 → dirWidth K u = D) : 0 ≤ D ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D := by
  obtain ⟨k, hk⟩ := hne
  have hD : 0 ≤ D := by
    have h0 := inner_le_dirWidth hK hk hk (Erdos99.unitVec 0)
    rw [sub_self, inner_zero_left, hw _ (Erdos99.norm_unitVec 0)] at h0
    exact h0
  exact ⟨hD, fun x hx y hy => dist_le_of_dirWidth_le hK hD (fun v hv => (hw v hv).le) hx hy⟩
theorem subset_closedBall_of_closedBall_subset {K : Set R2d} {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    {c : R2d} {r : ℝ} (hr : 0 ≤ r) (h : Metric.closedBall c r ⊆ K) : K ⊆ Metric.closedBall c (D - r) := by
  intro y hy
  rw [Metric.mem_closedBall]
  rcases eq_or_ne y c with hyc | hyc
  · rw [hyc, dist_self]
    have he : ‖Erdos99.unitVec 0‖ = 1 := Erdos99.norm_unitVec 0
    have h1 : c + r • Erdos99.unitVec 0 ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr]
    have h2 : c - r • Erdos99.unitVec 0 ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr]
    have h3 := hD _ (h h1) _ (h h2)
    have h5 : dist (c + r • Erdos99.unitVec 0) (c - r • Erdos99.unitVec 0) = 2 * r := by
      have e : c + r • Erdos99.unitVec 0 - (c - r • Erdos99.unitVec 0) = (2 * r) • Erdos99.unitVec 0 := by
        rw [two_mul, add_smul]
        abel
      rw [dist_eq_norm, e, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · have hn : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
    set u : R2d := (1 / ‖y - c‖) • (y - c) with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hn)]
      exact one_div_mul_cancel hn.ne'
    have hyu : inner ℝ (y - c) u = ‖y - c‖ := by
      rw [hu, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, one_div_mul_cancel hn.ne',
        one_mul]
    have hz : c - r • u ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu1, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr]
    have hyz := hD y hy _ (h hz)
    have h1 : inner ℝ (y - (c - r • u)) u ≤ dist y (c - r • u) := by
      rw [dist_eq_norm]
      have h0 := real_inner_le_norm (y - (c - r • u)) u
      rwa [hu1, mul_one] at h0
    have h2 : inner ℝ (y - (c - r • u)) u = ‖y - c‖ + r := by
      have e1 : y - (c - r • u) = (y - c) + r • u := by abel
      rw [e1, inner_add_left, real_inner_smul_left, hyu, real_inner_self_eq_norm_sq, hu1]
      ring
    rw [dist_eq_norm]
    linarith
theorem inRadius_le_sub {K : Set R2d} (hne : K.Nonempty) {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    inRadius K ≤ D - encRadius K := by
  obtain ⟨k, hk⟩ := hne
  have hRD : encRadius K ≤ D := encRadius_le ⟨k, hk⟩ (fun y hy => Metric.mem_closedBall.2 (hD y hy k hk))
  unfold inRadius
  apply csSup_le
  · refine ⟨0, k, ?_⟩
    rw [Metric.closedBall_zero]
    exact Set.singleton_subset_iff.2 hk
  · rintro r ⟨c, hc⟩
    rcases lt_or_ge r 0 with h | h
    · linarith
    · have h2 := encRadius_le ⟨k, hk⟩ (subset_closedBall_of_closedBall_subset hD h hc)
      linarith
theorem closedBall_subset_of_constWidth {K : Set R2d} (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K)
    {D : ℝ} (hw : ∀ u : R2d, ‖u‖ = 1 → dirWidth K u = D) {o : R2d} {R : ℝ}
    (hKR : K ⊆ Metric.closedBall o R) : Metric.closedBall o (D - R) ⊆ K := by
  intro x hx
  by_contra hxK
  obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv x
  have hsep := (norm_eq_iInf_iff_real_inner_le_zero hconv hpK).1 hp
  have hxp : x - p ≠ 0 := by
    intro h0
    apply hxK
    rw [sub_eq_zero.1 h0]
    exact hpK
  have he : 0 < ‖x - p‖ := norm_pos_iff.2 hxp
  set u : R2d := (1 / ‖x - p‖) • (x - p) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 he)]
    exact one_div_mul_cancel he.ne'
  have hxpu : inner ℝ (x - p) u = ‖x - p‖ := by
    rw [hu, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, one_div_mul_cancel he.ne',
      one_mul]
  have hside : ∀ a ∈ K, inner ℝ (a - p) u ≤ 0 := by
    intro a ha
    rw [hu, real_inner_smul_right, real_inner_comm (x - p) (a - p)]
    exact mul_nonpos_of_nonneg_of_nonpos (one_div_pos.2 he).le (hsep a ha)
  have hbd : Bornology.IsBounded K := hK.isBounded
  have hSne : ((fun q : R2d × R2d => inner ℝ (q.1 - q.2) u) '' (K ×ˢ K)).Nonempty := (hne.prod hne).image _
  have hlt : D - ‖x - p‖ < dirWidth K u := by
    rw [hw u hu1]
    linarith
  obtain ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hab⟩ := exists_lt_of_lt_csSup hSne hlt
  have ha' : a ∈ K := ha
  have hb' : b ∈ K := hb
  have hab' : D - ‖x - p‖ < inner ℝ (a - b) u := hab
  have h1 := hside a ha'
  have h2 : inner ℝ (x - b) u = inner ℝ (x - p) u + inner ℝ (a - b) u - inner ℝ (a - p) u := by
    simp only [inner_sub_left]
    ring
  have h3 : inner ℝ (x - b) u ≤ ‖x - b‖ := by
    have h0 := real_inner_le_norm (x - b) u
    rwa [hu1, mul_one] at h0
  have h4 : ‖x - b‖ ≤ D := by
    rw [← dist_eq_norm]
    have hxo : dist x o ≤ D - R := Metric.mem_closedBall.1 hx
    have hbo : dist b o ≤ R := Metric.mem_closedBall.1 (hKR hb')
    have h5 := dist_triangle x o b
    rw [dist_comm o b] at h5
    linarith
  linarith
theorem constWidth_incircle {K : Set R2d} (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K) {D : ℝ}
    (hw : ∀ u : R2d, ‖u‖ = 1 → dirWidth K u = D) :
    Metric.closedBall (encCentre K) (D - encRadius K) ⊆ K ∧ inRadius K = D - encRadius K := by
  have hsub := closedBall_subset_of_constWidth hne hK hconv hw (encCentre_spec hK hne)
  obtain ⟨-, hD⟩ := dist_le_of_constWidth hne hK.isBounded hw
  exact ⟨hsub, le_antisymm (inRadius_le_sub hne hD) (le_inRadius hK.isBounded hsub)⟩
theorem interior_nonempty_of_closedBall_subset {K : Set R2d} {c : R2d} {r : ℝ} (hr : 0 < r)
    (h : Metric.closedBall c r ⊆ K) : (interior K).Nonempty :=
  ⟨c, interior_mono h (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr))⟩
end Erdos99Lean
end

section -- E99Hoop.Slim.S02.PSmall
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02
open E99Hoop.PairCert
noncomputable section
def rowT (F A q : Nat) : Nat := catL F (mapL (fun y : Nat => digN F A (Nat.mod (Nat.mul q y) 48)) (iota 0 48))
def trigF (P : Par) : Trig :=
  (fun q : Pr => (fun A B : Nat => Trig.mk (mapL (rowT P.F A) (iota 0 5)) (mapL (rowT P.F B) (iota 0 5))
      (mapL (fun q : Nat => Nat.sub (Nat.mul (Nat.mul 2 P.tt) (rep P.F 48)) (rowT P.F B q)) (iota 0 5)))
    (rowC P.F P.tt 12 q.re q.im) (rowSn P.F P.tt 12 q.re q.im)) (quarter P.F P.tt 2 12 1)
def xsT (F : Nat) (tr : Trig) : List XRow :=
  (fun f : Nat → Nat → List Nat => mapL (fun x : Nat => XRow.mk (f (nthL 0 tr.c 1) x) (f (nthL 0 tr.s 1) x)) (iota 0 25))
    (fun A x => mapL (fun p : Nat => digN F A (Nat.mod (Nat.mul p x) 48)) (iota 0 5))
def fG (g : List Pr) : List Nat := @List.rec Pr (fun _ => List Nat) List.nil (fun x _ ih => List.cons x.re (List.cons x.im ih)) g
def fC (c : List (List Pr)) : List Nat := @List.rec (List Pr) (fun _ => List Nat) List.nil (fun g _ ih => appL (fG g) ih) c
def fT (T : Circ) : List Nat := @List.rec (List (List Pr)) (fun _ => List Nat) List.nil (fun c _ ih => appL (fC c) ih) T
def cutR (w x s : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul w s)) (Nat.sub (Nat.pow 2 w) 1)
def dG (w x n s : Nat) : List Pr := @Nat.rec (fun _ => Nat → List Pr) (fun _ => List.nil) (fun _ ih s => List.cons (Pr.mk (cutR w x s) (cutR w x (Nat.add s 1))) (ih (Nat.add s 2))) n s
def dC (w x : Nat) (z : List Nat) (s : Nat) : List (List Pr) :=
  @List.rec Nat (fun _ => Nat → List (List Pr)) (fun _ => List.nil) (fun a _ ih s => List.cons (dG w x a s) (ih (Nat.add s (Nat.mul 2 a)))) z s
def dT (w x : Nat) (z : List Nat) (n s : Nat) : Circ :=
  @Nat.rec (fun _ => Nat → Circ) (fun _ => List.nil) (fun _ ih s => List.cons (dC w x z s) (ih (Nat.add s (Nat.mul 2 (sumL z))))) n s
theorem fG_eq (g : List Pr) : fG g = g.flatMap fun v => [v.re, v.im] := by
  induction g with
  | nil => rfl
  | cons v g ih => rw [List.flatMap_cons, ← ih]; rfl
theorem fC_eq (c : List (List Pr)) : fC c = c.flatMap fG := by
  induction c with
  | nil => rfl
  | cons g c ih => rw [List.flatMap_cons, ← ih, ← appL_eq]; rfl
theorem fT_eq (T : Circ) : fT T = T.flatMap fC := by
  induction T with
  | nil => rfl
  | cons c T ih => rw [List.flatMap_cons, ← ih, ← appL_eq]; rfl
theorem fG_len (g : List Pr) : (fG g).length = 2 * g.length := by
  induction g with
  | nil => rfl
  | cons v g ih => show (fG g).length + 1 + 1 = 2 * (g.length + 1); omega
theorem fC_len (c : List (List Pr)) : (fC c).length = 2 * sumL (c.map List.length) := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    show (appL (fG g) (fC c)).length = 2 * (g.length + sumL (c.map List.length))
    rw [appL_eq, List.length_append, fG_len, ih, mul_add]
def St (w x s : ℕ) (l : List ℕ) : Prop := mapL (cutR w x) (iota s l.length) = l
theorem st_app {w x : ℕ} : ∀ (l m : List ℕ) (s : ℕ), St w x s (l ++ m) → St w x s l ∧ St w x (s + l.length) m
  | [], _, _, h => ⟨rfl, h⟩
  | a :: l, m, s, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj (h : cutR w x s :: mapL (cutR w x) (iota (s + 1) (l ++ m).length) = a :: (l ++ m))
    obtain ⟨i1, i2⟩ := st_app l m (s + 1) h2
    refine ⟨congrArg₂ List.cons h1 i1, ?_⟩
    rw [List.length_cons, show s + (l.length + 1) = s + 1 + l.length by omega]
    exact i2
theorem st_cat {w x z : ℕ} : ∀ (l : List ℕ) (s : ℕ), x >>> (w * s) = catL w (l ++ [z]) → (∀ a ∈ l, a < 2 ^ w) → St w x s l ∧ x >>> (w * (s + l.length)) = z
  | [], s, h, _ => ⟨rfl, by simpa [catL_cons, catL_nil] using h⟩
  | a :: l, s, h, hb => by
    have ha := hb a List.mem_cons_self
    rw [List.cons_append, catL_cons] at h
    have h1 : cutR w x s = a := by
      show (x >>> (w * s)) &&& (2 ^ w - 1) = a
      rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have h2 : x >>> (w * (s + 1)) = catL w (l ++ [z]) := by
      rw [Nat.mul_succ, Nat.shiftRight_add, h, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
    obtain ⟨i1, i2⟩ := st_cat l (s + 1) h2 fun b hb' => hb b (List.mem_cons_of_mem _ hb')
    exact ⟨congrArg₂ List.cons h1 i1, by rw [List.length_cons, show s + (l.length + 1) = s + 1 + l.length by omega]; exact i2⟩
theorem dG_eq {w x : ℕ} : ∀ (g : List Pr) (s : ℕ), St w x s (fG g) → dG w x g.length s = g
  | [], _, _ => rfl
  | ⟨a, b⟩ :: g, s, h => by
    obtain ⟨h1, h2⟩ := List.cons.inj (h : cutR w x s :: cutR w x (s + 1) :: mapL (cutR w x) (iota (s + 2) (fG g).length) = a :: b :: fG g)
    obtain ⟨h3, h4⟩ := List.cons.inj h2
    exact congrArg₂ List.cons (congrArg₂ Pr.mk h1 h3) (dG_eq g (s + 2) h4)
theorem dC_eq {w x : ℕ} : ∀ (c : List (List Pr)) (s : ℕ), St w x s (fC c) → dC w x (c.map List.length) s = c
  | [], _, _ => rfl
  | g :: c, s, h => by
    rw [show fC (g :: c) = fG g ++ fC c from appL_eq _ _] at h
    obtain ⟨i, j⟩ := st_app _ _ _ h
    rw [fG_len] at j
    exact congrArg₂ List.cons (dG_eq g s i) (dC_eq c _ j)
theorem dT_eq {w x : ℕ} {z : List ℕ} : ∀ (T : Circ) (s : ℕ), (∀ c ∈ T, c.map List.length = z) → St w x s (fT T) → dT w x z T.length s = T
  | [], _, _, _ => rfl
  | c :: T, s, hz, h => by
    have e := hz c List.mem_cons_self
    rw [show fT (c :: T) = fC c ++ fT T from appL_eq _ _] at h
    obtain ⟨i, j⟩ := st_app _ _ _ h
    rw [fC_len, e] at j
    have k := dC_eq c s i
    rw [e] at k
    exact congrArg₂ List.cons k (dT_eq T _ (fun c hc => hz c (List.mem_cons_of_mem _ hc)) j)
theorem circ_small {P : Par} (hP : P.Good) {W : List (List PairCert.Wave)} (h5 : W.length = 5) {T : Circ} {td : Dig} (h : CircHolds P W T td) (hb : CircBd P W td) :
    ∀ c ∈ T, c.map List.length = W.map List.length ∧ ∀ g ∈ c, ∀ v ∈ g, v.re < 2 ^ (P.F * P.n) ∧ v.im < 2 ^ (P.F * P.n) := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
  have hr' : r < P.mm := h.1 ▸ hr
  obtain ⟨L, H⟩ := h.2 r hr'
  rw [List.getD_eq_getElem _ _ hr] at L H
  constructor
  · refine List.ext_getElem (by rw [List.length_map, List.length_map, L, h5]) fun p h1 h2 => ?_
    rw [List.length_map] at h1 h2
    have := (H p (by omega)).1
    rw [List.getD_eq_getElem _ _ h1, waveNum, List.getD_eq_getElem _ _ h2] at this
    rw [List.getElem_map, List.getElem_map, this]
  · intro g hg v hv
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hg
    have hp' : p < 5 := L ▸ hp
    obtain ⟨L2, H2⟩ := H p hp'
    rw [List.getD_eq_getElem _ _ hp] at L2 H2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hi' : i < waveNum W p := L2 ▸ hi
    obtain ⟨u1, u2⟩ := H2 i hi'
    rw [List.getD_eq_getElem _ _ hi] at u1 u2
    have hF : (2 : ℤ) * 2 ^ P.sm < 2 ^ P.F := by
      have := hP.smsw
      rw [← pow_succ']
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have key : ∀ j < P.n, |(td r p i j).1| < 2 ^ P.sm ∧ |(td r p i j).2| < 2 ^ P.sm := fun j hj => by
      have h0 := hb r hr' j hj
      have h1 := Finset.single_le_sum (f := fun i => |(td r p i j).1| + |(td r p i j).2|) (fun _ _ => by positivity) (Finset.mem_range.2 hi')
      have h2 := Finset.single_le_sum (f := fun p => ∑ i ∈ Finset.range (waveNum W p), (|(td r p i j).1| + |(td r p i j).2|))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_range.2 hp')
      have h3 := abs_nonneg (td r p i j).1
      have h4 := abs_nonneg (td r p i j).2
      have h5 : (0 : ℤ) < 2 ^ P.sm := by positivity
      constructor <;> linarith
    exact ⟨u1.lt (fun j hj => by have := (abs_lt.1 (key j hj).1).1; linarith) fun j hj => by have := (abs_lt.1 (key j hj).1).2; linarith,
      u2.lt (fun j hj => by have := (abs_lt.1 (key j hj).2).1; linarith) fun j hj => by have := (abs_lt.1 (key j hj).2).2; linarith⟩
structure Lay where
  P : Par
  Q : Par
  k : CP
  J : Nat
  b : Nat
  m : Nat
  M : Nat
  M' : Nat
  en : Nat
  ed : Nat
  rest : Nat
def layC (J rest : Nat) : Lay :=
  ⟨⟨64, 32, 3 * 2 ^ (J - 3), 30, 24, 28, 20, 54586, 30, 7, 11⟩, ⟨128, 32, 3 * 2 ^ (J - 3), 60, 10, 61, 34, 1024, 62, 7, 11⟩, ⟨64, 32, 12, 50, 58, 50, 64, 64, 30⟩,
    J, 16, 3 * 2 ^ (J - 4), 5, 9, 4, 25, rest⟩
def layF (L J rest : Nat) : Lay :=
  ⟨⟨128, 32, 3 * 2 ^ (J - 3), 62, 50, 60, 39, 274877906944, 61, L, 40⟩, ⟨192, 32, 3 * 2 ^ (J - 3), 96, 10, 89, 68, 1024, 90, L, 40⟩,
    ⟨96, 32, 3 * 2 ^ (L - 5), 88, 89 + L, 75, 93, 128, 62⟩, J, 16, 3 * 2 ^ (J - 4), 10, 12, 1, 2, rest⟩
variable (l : Lay) (gs : List (List PairCert.Wave))
def Lay.G : Glob := globF l.P l.J l.b l.m l.M (trigF l.P) gs
def Lay.H : Glob := globF l.Q l.J l.b l.m l.M' (Trig.mk List.nil List.nil List.nil) gs
def encL (T : List IntWave) : Nat :=
  (fun (w : Nat) (G : Glob) => catL w (appL G.tr.c (appL G.tr.s (appL G.tr.s' (List.cons (catL (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc))
    (List.cons G.sinT (List.cons G.cosT (fT (circF l.Q l.k (l.H gs) (groupsI T)))))) List.nil))))) (Nat.mul l.P.F 48) (l.G gs)
def decG (y : Nat) : Glob :=
  (fun (w v z : Nat) (G : Glob) => Glob.mk (cutR v z 0) (cutR v z 1) G.cs G.sn G.cl G.sl G.one G.zero
      (Trig.mk (mapL (cutR w y) (iota 0 5)) (mapL (cutR w y) (iota 5 5)) (mapL (cutR w y) (iota 10 5))) G.groups)
    (Nat.mul l.P.F 48) (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (Nat.shiftRight y (Nat.mul (Nat.mul l.P.F 48) 15)) (l.G gs)
def decT (y : Nat) : Circ :=
  dT (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc)) (Nat.shiftRight y (Nat.mul (Nat.mul l.P.F 48) 15)) [3, 6, 7, 4, 1] (Nat.div (Nat.mul 12 (Nat.pow 2 l.P.L)) (Nat.mul l.P.c l.P.nc)) 2
abbrev NumOK (Q : Par) (k : CP) (P : Par) : Prop :=
  (6 ∣ Q.n ∧ Q.L ≤ 20 ∧ Q.su ≤ 90 ∧ k.b0 * k.m0 = 3 * 2 ^ Q.L ∧ 0 < k.b0 ∧ k.b0 ≤ 448 ∧ k.s + 2 ≤ k.F0 ∧ k.s ≤ 100 ∧ k.bc = k.s + Q.L + 1 ∧ 1 ≤ k.t ∧ k.t ≤ k.a + k.s + 21 ∧ 20 ≤ k.sm ∧
    Q.L + k.sg ≤ Q.sm + 4 ∧ Q.sm + 3 + k.t ≤ Q.F ∧ Q.sx + k.sg = k.sm + 1 + Q.sm ∧ k.sm + 5 ≤ k.sg ∧ k.sm + Q.L + 12 ≤ Q.se ∧ k.sm + 2 * Q.L + 4 ≤ k.s ∧ k.sm + Q.L + 3 ≤ k.a ∧
    Q.sx + 13 ≤ Q.se ∧ Q.sx + 5 ≤ k.F ∧ k.F * (Q.c + 1) ≤ 48 * Q.F ∧ k.sm ≤ Q.sx) ∧ k.sm ≤ 62 ∧ P.F = k.F ∧ P.sm = k.sm ∧ P.c = Q.c ∧ P.nc = Q.nc ∧ P.L = Q.L
abbrev AllOK (cn : KConst) (a10 : Nat) : Prop :=
  smallOK l.P cn a10 (l.G gs) (xsT l.P.F (trigF l.P)) l.M l.J l.b l.m l.en l.ed l.rest = true ∧ powOK l.Q (l.H gs) l.M' l.J l.b l.m = true ∧ goodOK l.Q = true ∧ NumOK l.Q l.k l.P ∧
    allL (fun x : Nat => Nat.blt x (Nat.pow 2 (Nat.mul l.P.F 48))) (appL (l.G gs).tr.c (appL (l.G gs).tr.s (l.G gs).tr.s')) = true ∧
      Nat.blt (l.G gs).sinT (Nat.pow 2 (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc))) = true ∧ Nat.blt (l.G gs).cosT (Nat.pow 2 (Nat.mul l.P.F (Nat.mul l.P.c l.P.nc))) = true
variable {l} {gs}
theorem tab_of {T : List IntWave} {C : StepConst} {cn : KConst} {a10 : ℕ} (hcn : cn.Is C) (h10 : C.a10 = (a10 : ℝ) / 1000) (hT : ∀ p < 5, ∀ w ∈ (groupsI T).getD p [], WOK w)
    (hWs : WavesOK (groupsW T)) (hS : ∀ β : ℝ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) (hgs : wavesOf (groupsW T) = gs)
    (hz : gs.map List.length = [3, 6, 7, 4, 1]) (h : AllOK l gs cn a10) {y : ℕ} (hy : encL l gs T = y) {eT : ℝ} (he : eT = (l.en : ℝ) / l.ed) :
    TabOK T C l.P (decG l gs y) (decT l y) (xsT l.P.F (decG l gs y).tr) eT (3 / 10) l.rest := by
  obtain ⟨h1, h2, h3, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩, c1, c2⟩, b1, b2, b3⟩ := h
  have hQ := good_of h3
  have hP : l.P.Good := by
    simp only [smallOK, Bool.and_eq_true] at h1
    exact good_of h1.1.1.1
  obtain ⟨td, d1, d2, d3⟩ := circF_sound hT hWs hS ⟨hQ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10', a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩ c1 (pow_of hQ h2)
    (show (l.H gs).groups = wavesOf (groupsW T) from hgs.symm) c2
  rw [hgs] at d1 d2
  have hs := circ_small hP (by simpa using congrArg List.length hz) d1 d2
  rw [hz] at hs
  generalize hU : circF l.Q l.k (l.H gs) (groupsI T) = U at d1 hs
  have h0 : y >>> (l.P.F * 48 * 0) = catL (l.P.F * 48) (((l.G gs).tr.c ++ ((l.G gs).tr.s ++ (l.G gs).tr.s')) ++ [catL (l.P.F * l.P.n) ((l.G gs).sinT :: (l.G gs).cosT :: fT U)]) := by
    rw [mul_zero, Nat.shiftRight_zero, ← hy, ← hU, List.append_assoc, List.append_assoc, ← appL_eq, ← appL_eq, ← appL_eq]
    rfl
  obtain ⟨u1, u2⟩ := st_cat _ 0 h0 fun a ha => by
    rw [allL_eq, List.all_eq_true, appL_eq, appL_eq] at b1
    exact Nat.blt_eq.mp (b1 a ha)
  obtain ⟨v1, v2⟩ := st_app _ _ _ u1
  obtain ⟨v2, v3⟩ := st_app _ _ _ v2
  replace u2 : y >>> (l.P.F * 48 * 15) = _ := u2
  have h0' : (y >>> (l.P.F * 48 * 15)) >>> (l.P.F * l.P.n * 0) = catL (l.P.F * l.P.n) (((l.G gs).sinT :: (l.G gs).cosT :: fT U) ++ [0]) := by
    rw [mul_zero, Nat.shiftRight_zero, u2, catL_append]
    simp [catL_cons, catL_nil]
  obtain ⟨x1, -⟩ := st_cat _ 0 h0' fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Nat.blt_eq.mp b2
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Nat.blt_eq.mp b3
    simp only [fT_eq, fC_eq, fG_eq, List.mem_flatMap] at ha
    obtain ⟨c, hc, g, hg, v, hv, ha⟩ := ha
    obtain ⟨k1, k2⟩ := (hs c hc).2 g hg v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  obtain ⟨x1, x2⟩ := List.cons.inj x1
  obtain ⟨x2, x3⟩ := List.cons.inj x2
  have eT : decT l y = U := by
    have := dT_eq U 2 (fun c hc => (hs c hc).1) x3
    rw [d1.1] at this
    exact this
  have eG : decG l gs y = l.G gs := by
    have key : ∀ (G : Glob) {a b : ℕ} {c s s' : List ℕ}, a = G.sinT → b = G.cosT → c = G.tr.c → s = G.tr.s → s' = G.tr.s' →
        Glob.mk a b G.cs G.sn G.cl G.sl G.one G.zero ⟨c, s, s'⟩ G.groups = G := by
      rintro G _ _ _ _ _ rfl rfl rfl rfl rfl
      rfl
    exact key (l.G gs) x1 x2 v1 v2 v3
  rw [eG, eT]
  exact tabOK_of hcn h10 he hgs.symm h1 ⟨td, by rw [show (l.G gs).groups = gs from rfl]; exact ⟨d1, d2, d3⟩⟩ fun i => hS _
def gR : List (List PairCert.Wave) :=
  [[⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩], [⟨0, true⟩, ⟨1, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨2, false⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨2, false⟩, ⟨4, true⟩], [⟨1, true⟩, ⟨2, true⟩, ⟨0, true⟩, ⟨3, true⟩], [⟨2, true⟩]]
def gA : List (List PairCert.Wave) :=
  [[⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩], [⟨1, true⟩, ⟨0, true⟩, ⟨2, true⟩, ⟨1, false⟩, ⟨3, true⟩, ⟨2, false⟩], [⟨1, true⟩, ⟨2, true⟩, ⟨0, true⟩, ⟨3, true⟩, ⟨1, false⟩, ⟨4, true⟩, ⟨2, false⟩], [⟨2, true⟩, ⟨1, true⟩, ⟨3, true⟩, ⟨0, true⟩], [⟨2, true⟩]]
theorem tab_R (h : AllOK l gR kR 859) {y : ℕ} (hy : encL l gR tableR = y) {eT : ℝ} (he : eT = (l.en : ℝ) / l.ed) :
    TabOK tableR constR l.P (decG l gR y) (decT l y) (xsT l.P.F (decG l gR y).tr) eT (3 / 10) l.rest :=
  tab_of kR_is (by norm_num [constR]) (by decide +kernel) wavesOK_R CT.gsum_R wavesOf_R rfl h hy he
theorem tab_A (h : AllOK l gA kA 772) {y : ℕ} (hy : encL l gA tableA = y) {eT : ℝ} (he : eT = (l.en : ℝ) / l.ed) :
    TabOK tableA constA l.P (decG l gA y) (decT l y) (xsT l.P.F (decG l gA y).tr) eT (3 / 10) l.rest :=
  tab_of kA_is (by norm_num [constA]) (by decide +kernel) wavesOK_A CT.gsum_A wavesOf_A rfl h hy he
end
end E99Hoop.Slim.S02
end

section -- E99Hoop.Slim.S02.LEd
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Sound
namespace Ed
theorem getD_mapL {α β : Type} (f : α → β) (l : List α) {e : ℕ} (d : α) (d' : β) (h : e < l.length) : (mapL f l).getD e d' = f (l.getD e d) := by
  rw [mapL_eq, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map, List.getD_eq_getElem _ _ h]
theorem circR_in {a : ℕ} (ha : a ≤ 1048576) : 1 / 2 ≤ circR (π / 6 + ang a) ∧ circR (π / 6 + ang a) ≤ 1 := by
  have h1 := Num.sin_lo ha
  have h2 := Real.sin_le_one (π / 6 + ang a)
  have h3 : 0 < 2 * Real.sin (π / 6 + ang a) := by linarith
  unfold circR
  rw [div_le_div_iff₀ (by norm_num) h3, div_le_iff₀ h3]
  constructor <;> linarith
theorem q_lt {Ws : List (List WaveCoef)} (h : WavesOK Ws) : ∀ g ∈ wavesOf Ws, ∀ w ∈ g, w.q < 5 := by
  intro g hg w hw
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hg'
  rw [← List.getD_eq_getElem Ws [] hp] at hw'
  exact Nat.lt_succ_of_le ((h.2 p (by rw [← h.1]; exact hp)).2 w' hw').2
theorem rec_Dc {A : Lvl} {B : ℕ → Lvl → Lvl} {D : ℕ} (hA : A.Dc = D) (hB : ∀ n x, (B n x).Dc = D) (n : ℕ) : (@Nat.rec (fun _ => Lvl) A B n).Dc = D := by
  cases n with
  | zero => exact hA
  | succ n => exact hB _ _
end Ed
theorem eStmt : EStmt := by
  intro Ws P G circ gs l L T h
  unfold levS levC at h
  rw [andB_iff, andB_iff] at h
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  have ha : L.a ≤ 1048576 := ble_iff.1 h1
  obtain ⟨M, hM⟩ := T.pow
  obtain ⟨R0, R1⟩ := Ed.circR_in ha
  have h5 : G.groups.length = 5 := by rw [T.groups, wavesOf, List.length_map]; exact T.waves.1
  have hq : ∀ g ∈ G.groups, ∀ w ∈ g, w.q < 5 := by rw [T.groups]; exact Ed.q_lt T.waves
  have hl : (offsOf P L).length = L.fs.length := by rw [offsOf, mapL_eq, List.length_map]
  have hO := off_of ha h2 ⟨0, 0, 0⟩
  have H := fun (e : ℕ) (he : e < (offsOf P L).length) =>
    eStage P G M (circR (π / 6 + ang L.a)) ((offsOf P L).getD e ⟨0, 0, 0⟩) T.good hM R0 R1 (hO e he).1 (hO e he).2 h5 hq
  choose! ed hed using H
  refine ⟨ed, fun e he => ?_, fun e he => (hed e he).2.2⟩
  rw [← hl] at he
  rw [esL, Ed.getD_mapL _ _ ⟨0, 0, 0⟩ _ he]
  exact ⟨(hed e he).1, (hed e he).2.1⟩
theorem lvl_Dc (st Dc : ℕ) (ps : List S04.Pan) : (lvlOf st Dc ps).Dc = Dc := by
  unfold lvlOf
  beta_reduce
  refine Ed.rec_Dc (D := Dc) ?_ (fun _ _ => ?_) _ <;> rfl
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.S02.LInt
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03
namespace LInt
open LPack
theorem mapL_getD {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) (d' : β) (hi : i < l.length) : (mapL f l).getD i d' = f (l.getD i d) := by
  rw [mapL_eq]
  exact getD_mapX f l i d d' hi
theorem nth_map {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) (d' : β) (hi : i < l.length) : nthL d' (mapL f l) i = f (l.getD i d) := by
  rw [nthL_eq, mapL_getD f l i d d' hi]
theorem len_map {α β : Type} (f : α → β) (l : List α) : (mapL f l).length = l.length := by rw [mapL_eq, List.length_map]
theorem nth_lt {α β : Type} {f : α → β} {l : List α} {i : ℕ} {d' : β} (h : nthL d' (mapL f l) i ≠ d') : i < l.length := by
  by_contra hc
  apply h
  rw [nthL_eq, List.getD_eq_default _ _ (by rw [len_map]; omega)]
theorem all_mem {α : Type} {f : α → Bool} {l : List α} (h : allL f l = true) {x : α} (hx : x ∈ l) : f x = true := by
  rw [allL_eq, List.all_eq_true] at h
  exact h x hx
theorem getD_mem {α : Type} {l : List α} {i : ℕ} (d : α) (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi
variable {groups : List (List PairCert.Wave)} {n : ℕ}
theorem lane (hg : groups.length = 5) (hn : 0 < n) {p i j : ℕ} (hp : p < 5) (hi : i < waveNum groups p) (hj : j < n) (im : Bool) :
    ∃ D < 2 * kwOf groups * n, ∀ v : Bool → ℕ → ℕ → ℕ → ℤ, wd groups n v D = v im p i j := by
  obtain ⟨a, b⟩ := (slotStmt groups).1 p (by rw [hg]; exact hp) i hi
  have hN : ∀ e < 2 * kwOf groups, e * n + j < 2 * kwOf groups * n := fun e he => by
    calc e * n + j < e * n + n := Nat.add_lt_add_left hj _
      _ = (e + 1) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n he
  have q1 : ∀ e, (e * n + j) / n = e := fun e => by rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
  have q2 : ∀ e, (e * n + j) % n = j := fun e => by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  cases im
  · refine ⟨(slot0 groups p + i) * n + j, hN _ (by omega), fun v => ?_⟩
    unfold wd
    rw [q1, q2, Nat.mod_eq_of_lt a, b, decide_eq_false (by omega)]
  · refine ⟨(kwOf groups + (slot0 groups p + i)) * n + j, hN _ (by omega), fun v => ?_⟩
    unfold wd
    rw [q1, q2, Nat.add_mod_left, Nat.mod_eq_of_lt a, b, decide_eq_true (by omega)]
theorem undig (z : ℕ → ℤ) : ∃ z' : ℕ → ℕ → ℕ → ℤ × ℤ, ∀ D < 2 * kwOf groups * n, wd groups n (fun im p i j => part im (z' p i j)) D = z D := by
  refine ⟨fun p i j => (z ((slot0 groups p + i) * n + j), z ((kwOf groups + (slot0 groups p + i)) * n + j)), fun D hD => ?_⟩
  have h1 : D / n < 2 * kwOf groups := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hD)
  have hk : 0 < kwOf groups := by have := Nat.zero_le (D / n); omega
  obtain ⟨-, -, s⟩ := (slotStmt groups).2.1 (D / n % kwOf groups) (Nat.mod_lt _ hk)
  unfold wd
  by_cases h : kwOf groups ≤ D / n
  · rw [decide_eq_true h]
    show z ((kwOf groups + (slot0 groups (waveAt2 groups (D / n % kwOf groups)).1 + (waveAt2 groups (D / n % kwOf groups)).2)) * n + D % n) = z D
    rw [s, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' h, Nat.div_add_mod']
  · rw [decide_eq_false h]
    show z ((slot0 groups (waveAt2 groups (D / n % kwOf groups)).1 + (waveAt2 groups (D / n % kwOf groups)).2) * n + D % n) = z D
    rw [s, Nat.mod_eq_of_lt (by omega), Nat.div_add_mod']
theorem wd_all {R : ℤ → Prop} (hg : groups.length = 5) (hn : 0 < n) {v : Bool → ℕ → ℕ → ℕ → ℤ} (h : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < n, ∀ im : Bool, R (v im p i j)) :
    ∀ D < 2 * kwOf groups * n, R (wd groups n v D) := fun _ hD =>
  h _ (ProdW.wd_idx slotStmt hg hD).1 _ (ProdW.wd_idx slotStmt hg hD).2 _ (Nat.mod_lt _ hn) _
theorem trn_wd (hn : 0 < n) (v : Bool → ℕ → ℕ → ℕ → ℤ) (s : ℕ) : trn n s (wd groups n v) = wd groups n (fun im p i j => v im p i ((j + s) % n)) := by
  funext D
  exact ProdW.wd_rot groups hn v D _ (Nat.mod_lt _ hn)
theorem ctD_wd (hn : 0 < n) (v : Bool → ℕ → ℕ → ℕ → ℤ) : ctD n (wd groups n v) = wd groups n (fun im p i j => ct6 n (v im p i) j) := by
  funext D
  unfold ctD
  rw [trn_wd hn, trn_wd hn]
  rfl
theorem recD_wd (hn : 0 < n) (v : Bool → ℕ → ℕ → ℕ → ℕ → ℤ) (r : List Tm) (D : ℕ) :
    recD n (fun s => wd groups n (fun im p i j => ct6 n (v im p i s) j)) r D = wd groups n (fun im p i j => rcV n (v im p i) r j) D := by
  unfold recD
  show _ = (r.map _).sum
  apply congrArg List.sum
  refine List.map_congr_left fun t _ => ?_
  rw [trn_wd hn]
  rfl
variable {P : Par} {l : LP}
theorem bR_cast (P : Par) (l : LP) (Dc : ℕ) : ((bR P l Dc : ℕ) : ℤ) = (l.kR : ℤ) + 56 * 2 ^ P.sx * Dc := by
  have h : bR P l Dc = l.kR + 56 * 2 ^ P.sx * Dc := rfl
  exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h
theorem bR_le {Dc : ℕ} (hR : PackRoom P l Dc) : 32 * ((bR P l Dc : ℕ) : ℤ) ≤ 2 ^ P.F ∧ 40 * 2 ^ P.sx * (l.Wm : ℤ) ≤ ((bR P l Dc : ℕ) : ℤ) := by
  have S0 : (0 : ℤ) < 2 ^ P.sx := by positivity
  have a : (2 : ℤ) ^ P.sx * Dc ≤ 2 ^ P.sx * l.Wm := mul_le_mul_of_nonneg_left (by exact_mod_cast hR.Dc_le) S0.le
  have a1 : (96 : ℤ) * 2 ^ P.sx * l.Wm ≤ l.kR := by exact_mod_cast hR.kR_lo
  have a2 : (64 : ℤ) * l.kR ≤ 2 ^ P.F := by exact_mod_cast hR.kR_hi
  have a3 : (0 : ℤ) ≤ 2 ^ P.sx * Dc := by positivity
  rw [bR_cast]
  constructor <;> linarith
theorem cutZ (hK : CutStmt) (hG : P.Good) (hg : groups.length = 5) {Dc c up x : ℕ} (hR : PackRoom P l Dc)
    (hc : c = 1 ∧ up = (conN (conW P (kwOf groups)) P l Dc).up1 ∨ c = 3 ∧ up = (conN (conW P (kwOf groups)) P l Dc).up3) {X : Bool → ℕ → ℕ → ℕ → ℤ}
    (hx : IsPack P.F (2 * kwOf groups * P.n) x (fun D => wd groups P.n X D + ((c * bR P l Dc : ℕ) : ℤ)))
    (hX : ∀ D < 2 * kwOf groups * P.n, |wd groups P.n X D| ≤ ((c * bR P l Dc : ℕ) : ℤ))
    (hn : nodeC (conN (conW P (kwOf groups)) P l Dc) (cutQ (conN (conW P (kwOf groups)) P l Dc) l up x) = true) :
    ∃ z : ℕ → ℕ → ℕ → ℤ × ℤ, ZHolds P l groups (nodeZ (conN (conW P (kwOf groups)) P l Dc) (cutQ (conN (conW P (kwOf groups)) P l Dc) l up x)) z ∧
      ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, 2 * |2 ^ l.m1 * part im (z p i j) - X im p i j| ≤ 2 ^ l.m1 := by
  obtain ⟨z0, h1, h2⟩ := hK P (kwOf groups) l Dc c up x _ hG hR hc hx hX hn
  obtain ⟨z, hz⟩ := undig (groups := groups) (n := P.n) z0
  have h3 : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool,
      -2 ^ l.bw ≤ part im (z p i j) ∧ part im (z p i j) < 2 ^ l.bw ∧ 2 * |2 ^ l.m1 * part im (z p i j) - X im p i j| ≤ 2 ^ l.m1 := by
    intro p hp i hi j hj im
    obtain ⟨D, hD, hv⟩ := lane hg hG.n_pos hp hi hj im
    have h4 := h2 D hD
    rw [← hz D hD, hv, hv X] at h4
    exact h4
  refine ⟨z, ⟨h1.congr fun D hD => ?_, fun p hp i hi j hj im => ⟨(h3 p hp i hi j hj im).1, (h3 p hp i hi j hj im).2.1⟩⟩, fun p hp i hi j hj im => (h3 p hp i hi j hj im).2.2⟩
  rw [← hz D hD]
  rfl
def RecP (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (Dc : ℕ) (v : Bool → ℕ → ℕ → ℕ → ℕ → ℤ) (x : ℕ) (r : List Tm) : Prop :=
  IsPack P.F (2 * kwOf groups * P.n) x (fun D => wd groups P.n (fun im p i j => rcV P.n (v im p i) r j) D + ((bR P l Dc : ℕ) : ℤ)) ∧
    ∀ D < 2 * kwOf groups * P.n, |wd groups P.n (fun im p i j => rcV P.n (v im p i) r j) D| ≤ ((bR P l Dc : ℕ) : ℤ)
theorem recP (hRe : RecStmt) (hG : P.Good) {Dc : ℕ} (hR : PackRoom P l Dc) {v : Bool → ℕ → ℕ → ℕ → ℕ → ℤ} {xs : List ℕ}
    (hxs : ∀ i < xs.length, IsPack P.F (2 * kwOf groups * P.n) (xs.getD i 0) (fun D => wd groups P.n (fun im p i' j => ct6 P.n (v im p i' i) j) D + 56 * 2 ^ P.sx) ∧
      ∀ D < 2 * kwOf groups * P.n, |wd groups P.n (fun im p i' j => ct6 P.n (v im p i' i) j) D| ≤ 40 * 2 ^ P.sx)
    {r : List Tm} (hr : recOK l P.n xs.length Dc r = true) :
    RecP P l groups Dc v (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l Dc) xs r) r := by
  obtain ⟨a, b⟩ := hRe P (kwOf groups) l Dc xs (fun s => wd groups P.n (fun im p i j => ct6 P.n (v im p i s) j)) r hG hR hxs hr
  refine ⟨a.congr fun D _ => by rw [recD_wd hG.n_pos, bR_cast], fun D hD => ?_⟩
  have h := b D hD
  rw [recD_wd hG.n_pos] at h
  exact h.trans (bR_le hR).2
theorem aOf_ge (μ z : ℕ) : μ * z ≤ 2 ^ 60 * aOf μ z := by
  have e : aOf μ z = μ * z / 2 ^ 60 + 1 := by
    show ((μ * z) >>> 60) + 1 = _
    rw [Nat.shiftRight_eq_div_pow]
  rw [e]
  generalize μ * z = m
  omega
theorem aOf_sum (μ a b c d : ℕ) : μ * (a + b + c + d) ≤ 2 ^ 60 * (aOf μ a + aOf μ b + aOf μ c + aOf μ d) := by
  have h1 := aOf_ge μ a
  have h2 := aOf_ge μ b
  have h3 := aOf_ge μ c
  have h4 := aOf_ge μ d
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4
theorem vint_add (ct sn : ℕ → ℤ) (a b : ℕ → ℕ → ℕ → ℤ × ℤ) (x y j : ℕ) :
    Vint groups ct sn (fun p i j => a p i j + b p i j) 1 x y j = Vint groups ct sn a 1 x y j + Vint groups ct sn b 1 x y j := by
  have h : ∀ p, Yint groups ct sn (fun p i j => a p i j + b p i j) p y j = Yint groups ct sn a p y j + Yint groups ct sn b p y j := fun p => by
    apply Prod.ext
    · simp only [Yint, Prod.fst_add, Prod.snd_add]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [Yint, Prod.fst_add, Prod.snd_add]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  unfold Vint
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h p]
  simp only [Prod.fst_add, Prod.snd_add]
  ring
theorem part_add (im : Bool) (a b : ℤ × ℤ) : part im (a + b) = part im a + part im b := by cases im <;> rfl
def muN (P : Par) (l : LP) : ℕ := Nat.mul (Nat.mul 6 (Nat.pow 2 (Nat.sub P.sx l.m1))) l.tt
variable {L : Lvl} {td : Dig} {ed : Dig} {xs : List ℕ}
theorem testA (hK : CutStmt) (hP : PosStmt) (hG : P.Good) (hgr : GrpOK groups) (hR : PackRoom P l L.Dc) (hT : TransRoom P l) (hθ : 4 * (thMax P l L.Dc + 1) ≤ 2 ^ P.F)
    (hrec : ∀ r, r ∈ L.rP ∨ r ∈ L.rM ∨ r ∈ L.rV → RecP P l groups L.Dc (sdV P td ed L) (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs r) r) {d : Nd}
    (h : ndA (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) (cT P l (kwOf groups) 0)
      (dT P l groups 0 (Nat.sub (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.succ (thMax P l L.Dc)))) l (muN P l) P.n (Nat.add (Nat.mul L.Dc L.m) l.er)
      (mapL (kapR l.e1 (kapsOf P L)) L.rP) (mapL (kapR l.e1 (kapsOf P L)) L.rM) (mapL (kapR l.e1 (kapsOf P L)) L.rV)
      (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rP) (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rM)
      (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rV) d = true) : TestInt P l L groups td ed d := by
  obtain ⟨a, q⟩ := and_iff.1 h
  obtain ⟨a1, a⟩ := and_iff.1 a
  obtain ⟨a2, a⟩ := and_iff.1 a
  obtain ⟨a3, a4⟩ := and_iff.1 a
  replace a1 := Nat.le_of_ble_eq_true a1
  replace a2 := Nat.le_of_ble_eq_true a2
  replace a3 := Nat.le_of_ble_eq_true a3
  replace a4 := Nat.le_of_ble_eq_true a4
  have x1 : d.x < L.rP.length := nth_lt (Nat.pos_iff_ne_zero.1 a2)
  have x2 : d.y < L.rM.length := nth_lt (Nat.pos_iff_ne_zero.1 a3)
  have x3 : d.v < L.rV.length := nth_lt (Nat.pos_iff_ne_zero.1 a4)
  obtain ⟨q1, q2⟩ := and_iff.1 q
  rw [nth_map _ _ _ [] _ x1] at a2
  rw [nth_map _ _ _ [] _ x2] at a3
  rw [nth_map _ _ _ [] _ x3] at a4
  rw [nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3] at q1
  rw [nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3, nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3] at q2
  obtain ⟨p1, b1⟩ := hrec _ (Or.inl (getD_mem [] x1))
  obtain ⟨p2, b2⟩ := hrec _ (Or.inr (Or.inl (getD_mem [] x2)))
  obtain ⟨p3, b3⟩ := hrec _ (Or.inr (Or.inr (getD_mem [] x3)))
  obtain ⟨r1, -⟩ := bR_le hR
  have F1 : (0 : ℤ) < 2 ^ P.F := by positivity
  have p4 := (p1.add p2).add (rotz hG p3 (fun D hD => by have := abs_le.1 (b3 D hD); constructor <;> linarith) a1)
  rw [trn_wd hG.n_pos] at p4
  have e : ∀ D, wd groups P.n (fun im p i j => tsV P.n (sdV P td ed L im p i) L d j) D = wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rP.getD d.x []) j) D +
      wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rM.getD d.y []) j) D +
      wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) ((j + d.s) % P.n)) D := fun _ => rfl
  obtain ⟨z, hz, hc⟩ := cutZ (c := 3) (X := fun im p i j => tsV P.n (sdV P td ed L im p i) L d j) hK hG hgr.len hR (Or.inr ⟨rfl, rfl⟩)
    (p4.congr fun D _ => by rw [e]; push_cast; ring)
    (fun D hD => by
      have c1 := abs_le.1 (b1 D hD)
      have c2 := abs_le.1 (b2 D hD)
      have c3 : |trn P.n d.s (wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) j)) D| ≤ ((bR P l L.Dc : ℕ) : ℤ) := b3 _ (idx hG.n_pos hD d.s)
      rw [trn_wd hG.n_pos] at c3
      have c3 := abs_le.1 c3
      rw [e, abs_le]
      push_cast
      constructor <;> linarith) q1
  have M0 : (0 : ℤ) < 2 ^ l.m1 := by positivity
  exact ⟨x1, x2, x3, a1, a2, a3, a4, _, z, aOf_ge (muN P l) _, fun p hp i hi j hj im => (hc p hp i hi j hj im).trans (by linarith), hP P groups l _ _ _ z hG hgr hT hθ hz q2⟩
def e0B (P : Par) (l : LP) : ℕ := Nat.add (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.pow 2 (Nat.sub (Nat.add l.m2 (Nat.div P.F 2)) 5))
theorem tabP (hK : CutStmt) (hTa : TabStmt) (hG : P.Good) (hgr : GrpOK groups) {Dc θ ac μ : ℕ} (hR : PackRoom P l Dc) (hT : TransRoom P l) (hTR : TabRoom P l)
    {v : Bool → ℕ → ℕ → ℕ → ℕ → ℤ} {ks : List ℕ} {r : List Tm}
    (hrec : RecP P l groups Dc v (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l Dc) xs r) r)
    (h : (tabO (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l Dc) (cT P l (kwOf groups) l.ext) (cB P l θ ac) l (dT P l groups l.ext (e0B P l)) μ xs ks r).ok = true) :
    1 ≤ kapR l.e1 ks r ∧ ∃ z : ℕ → ℕ → ℕ → ℤ × ℤ,
      (∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, 2 * |2 ^ l.m1 * part im (z p i j) - rcV P.n (v im p i) r j| ≤ 2 ^ l.m1) ∧
      TabHolds P l groups z (aOf μ (kapR l.e1 ks r))
        (tabO (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l Dc) (cT P l (kwOf groups) l.ext) (cB P l θ ac) l (dT P l groups l.ext (e0B P l)) μ xs ks r).T := by
  obtain ⟨a1, a⟩ := and_iff.1 h
  obtain ⟨a2, a⟩ := and_iff.1 a
  obtain ⟨a3, a4⟩ := and_iff.1 a
  obtain ⟨z, hz, hc⟩ := cutZ (c := 1) (X := fun im p i j => rcV P.n (v im p i) r j) hK hG hgr.len hR (Or.inl ⟨rfl, rfl⟩) (by rw [one_mul]; exact hrec.1) (by rw [one_mul]; exact hrec.2) a2
  exact ⟨Nat.le_of_ble_eq_true a1, z, hc, hTa P groups l _ _ θ ac z hG hgr hT hTR hz (Nat.le_of_ble_eq_true a3) a4⟩
theorem ok_lt {α : Type} {f : α → TabR} {l : List α} {i : ℕ} (h : (nthL (TabR.mk false 0) (mapL f l) i).ok = true) : i < l.length := by
  refine nth_lt (f := f) (d' := TabR.mk false 0) fun hc => ?_
  rw [hc] at h
  exact Bool.false_ne_true h
theorem testB (hK : CutStmt) (hTa : TabStmt) (hTr : TripStmt) (hG : P.Good) (hgr : GrpOK groups) (hR : PackRoom P l L.Dc) (hT : TransRoom P l) (hTR : TabRoom P l)
    (hrec : ∀ r, r ∈ L.rP ∨ r ∈ L.rM ∨ r ∈ L.rV → RecP P l groups L.Dc (sdV P td ed L) (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs r) r) {d : Nd}
    {B : ConB} (hB : B = cB P l (thMax P l L.Dc) (aOf (muN P l) (Nat.add (Nat.mul L.Dc L.m) l.er))) {f : List Tm → TabR}
    (hf : f = tabO (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) (cT P l (kwOf groups) l.ext) B l (dT P l groups l.ext (e0B P l)) (muN P l) xs (kapsOf P L))
    (h : ndB (cT P l (kwOf groups) l.ext) B (mapL (fun r : List Tm => addC B (f r)) L.rP) (mapL f L.rM) (mapL f L.rV) d = true) : TestInt P l L groups td ed d := by
  obtain ⟨a, q⟩ := and_iff.1 h
  obtain ⟨a1, a⟩ := and_iff.1 a
  obtain ⟨a2, a⟩ := and_iff.1 a
  obtain ⟨a3, a4⟩ := and_iff.1 a
  have s1 : d.s ≤ l.ext := Nat.le_of_ble_eq_true a1
  have x1 := ok_lt a2
  have x2 := ok_lt a3
  have x3 := ok_lt a4
  rw [nth_map _ _ _ [] _ x1] at a2
  rw [nth_map _ _ _ [] _ x2] at a3
  rw [nth_map _ _ _ [] _ x3] at a4
  rw [nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3] at q
  subst hf
  subst hB
  obtain ⟨k1, z1, c1, t1⟩ := tabP hK hTa hG hgr hR hT hTR (hrec _ (Or.inl (getD_mem [] x1))) a2
  obtain ⟨k2, z2, c2, t2⟩ := tabP hK hTa hG hgr hR hT hTR (hrec _ (Or.inr (Or.inl (getD_mem [] x2)))) a3
  obtain ⟨k3, z3, c3, t3⟩ := tabP hK hTa hG hgr hR hT hTR (hrec _ (Or.inr (Or.inr (getD_mem [] x3)))) a4
  refine ⟨x1, x2, x3, s1.trans hT.ext, k1, k2, k3, _, fun p i j => z1 p i j + z2 p i j + z3 p i ((j + d.s) % P.n), aOf_sum (muN P l) _ _ _ _, fun p hp i hi j hj im => ?_,
    fun x y j hx hy hj => ?_⟩
  · have e1 := c1 p hp i hi j hj im
    have e2 := c2 p hp i hi j hj im
    have e3 := c3 p hp i hi ((j + d.s) % P.n) (Nat.mod_lt _ hG.n_pos) im
    have e4 := abs_add_le ((2 ^ l.m1 * part im (z1 p i j) - rcV P.n (sdV P td ed L im p i) (L.rP.getD d.x []) j) +
      (2 ^ l.m1 * part im (z2 p i j) - rcV P.n (sdV P td ed L im p i) (L.rM.getD d.y []) j))
      (2 ^ l.m1 * part im (z3 p i ((j + d.s) % P.n)) - rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) ((j + d.s) % P.n))
    have e5 := abs_add_le (2 ^ l.m1 * part im (z1 p i j) - rcV P.n (sdV P td ed L im p i) (L.rP.getD d.x []) j)
      (2 ^ l.m1 * part im (z2 p i j) - rcV P.n (sdV P td ed L im p i) (L.rM.getD d.y []) j)
    have e6 : 2 ^ l.m1 * part im (z1 p i j + z2 p i j + z3 p i ((j + d.s) % P.n)) - tsV P.n (sdV P td ed L im p i) L d j =
        (2 ^ l.m1 * part im (z1 p i j) - rcV P.n (sdV P td ed L im p i) (L.rP.getD d.x []) j) +
        (2 ^ l.m1 * part im (z2 p i j) - rcV P.n (sdV P td ed L im p i) (L.rM.getD d.y []) j) +
        (2 ^ l.m1 * part im (z3 p i ((j + d.s) % P.n)) - rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) ((j + d.s) % P.n)) := by
      rw [part_add, part_add]
      unfold tsV
      ring
    beta_reduce
    rw [e6]
    linarith
  · have e := hTr P groups l z1 z2 z3 _ _ _ _ _ _ d.s _ _ hG hT hTR t1 t2 t3 s1 q x y j hx hy hj
    have e1 : Vz l groups (fun p i j => z1 p i j + z2 p i j + z3 p i ((j + d.s) % P.n)) x y j = Vz l groups z1 x y j + Vz l groups z2 x y j + Vz l groups z3 x y ((j + d.s) % P.n) := by
      unfold Vz
      rw [vint_add _ _ (fun p i j => z1 p i j + z2 p i j) (fun p i j => z3 p i ((j + d.s) % P.n)), vint_add]
      rfl
    rw [e1]
    exact e
theorem fits {tab : List Cs} {st sa ne : ℕ} {offs : List Off} {s : Sd} (hl : lenL offs = ne) (h : sdOK tab (Nat.add 20 P.ff) st sa offs s = true) : SdFits P ne s := by
  obtain ⟨a, b⟩ := and_iff.1 h
  obtain ⟨a1, a⟩ := and_iff.1 a
  obtain ⟨a2, a⟩ := and_iff.1 a
  obtain ⟨a3, -⟩ := and_iff.1 a
  obtain ⟨b, c⟩ := and_iff.1 b
  obtain ⟨b1, b2⟩ := and_iff.1 b
  obtain ⟨-, c⟩ := and_iff.1 c
  have c1 : Nat.ble (Nat.succ s.B) (Nat.mul 3 (Nat.pow 2 (Nat.add 20 P.ff))) = true := (and_iff.1 c).1
  rw [hl] at b1 b2
  exact ⟨Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, Nat.le_of_ble_eq_true a3, Nat.le_of_succ_le (Nat.le_of_ble_eq_true c1), Nat.le_of_ble_eq_true b1, Nat.le_of_ble_eq_true b2⟩
theorem sides (hS : SideStmt) (hC : CtlStmt) {G : Glob} {circ : Circ} (hG : P.Good) (hgr : GrpOK G.groups) (hR : PackRoom P l L.Dc)
    (hCi : CircHolds P G.groups circ td) (hCb : CircBd P G.groups td)
    (hE : ∀ e < L.fs.length, ETabHolds P G.groups ((esL P G (offsOf P L)).getD e []) (ed e) ∧ EBd P G.groups (ed e))
    (hok : ∀ s ∈ sdsOf P L, SdFits P L.fs.length s)
    (hxs : xs = mapL (fun d : Sd => ctlT (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc)
      (sideW (conW P (kwOf G.groups)) P.con (tvOf P G.groups circ) (ewsOf P G.groups (esL P G (offsOf P L))) d)) (sdsOf P L)) :
    ∀ i < xs.length, IsPack P.F (2 * kwOf G.groups * P.n) (xs.getD i 0) (fun D => wd G.groups P.n (fun im p i' j => ct6 P.n (sdV P td ed L im p i' i) j) D + 56 * 2 ^ P.sx) ∧
      ∀ D < 2 * kwOf G.groups * P.n, |wd G.groups P.n (fun im p i' j => ct6 P.n (sdV P td ed L im p i' i) j) D| ≤ 40 * 2 ^ P.sx := by
  intro i hi
  have hi' : i < (sdsOf P L).length := by rw [hxs, len_map] at hi; exact hi
  have hle : (esL P G (offsOf P L)).length = L.fs.length := by unfold esL offsOf; rw [len_map, len_map]
  have h9 : ∀ g ∈ G.groups, g.length ≤ 9 := fun g hg => by
    have h1 := hgr.even g hg
    have h2 := hgr.odd g hg
    have h3 := g.length_eq_length_filter_add fun w : PairCert.Wave => decide (w.q % 2 = 0)
    have h4 : (g.filter fun w : PairCert.Wave => !decide (w.q % 2 = 0)) = g.filter fun w : PairCert.Wave => decide (w.q % 2 = 1) :=
      List.filter_congr fun w _ => by
        rcases Nat.mod_two_eq_zero_or_one w.q with e | e <;> simp [e]
    rw [h4] at h3
    omega
  obtain ⟨a, b⟩ := hS P G.groups circ td (esL P G (offsOf P L)) ed ((sdsOf P L).getD i ⟨0, 0, 0, 0, 0, 0⟩) hG hgr.len h9 hCi hCb (by rw [hle]; exact hE)
    (by rw [hle]; exact hok _ (getD_mem _ hi'))
  have c := hC P (kwOf G.groups) _ l L.Dc (wd G.groups P.n fun im p i' j => sdV P td ed L im p i' i j) hG hR a (wd_all (R := fun z => |z| ≤ 3 * 2 ^ P.sx) hgr.len hG.n_pos b)
  rw [ctD_wd hG.n_pos] at c
  rw [hxs, mapL_getD _ _ i ⟨0, 0, 0, 0, 0, 0⟩ 0 hi']
  exact c
end LInt
open LPack LInt
theorem intStmt (hS : SideStmt) (hC : CtlStmt) (hR : RecStmt) (hK : CutStmt) (hP : PosStmt) (hT : TabStmt) (hD : TripStmt) : IntStmt := by
  intro P G circ l L td ed hG hgr hRo hTr hTa hθ hCi hCb hE h
  have ek : lenL (flatL G.groups) = kwOf G.groups := (slotStmt G.groups).2.2
  have es : esW (conW P (kwOf G.groups)) P.con G (offsOf P L) = ewsOf P G.groups (esL P G (offsOf P L)) := by
    unfold esW ewsOf esL
    rw [mapL_eq, mapL_eq, mapL_eq, List.map_map]
    rfl
  unfold levOK at h
  rw [ek] at h
  obtain ⟨h1, h2⟩ := and_iff.1 h
  have h1 : levS P l L = true := h1
  refine ⟨h1, fun e he d hd => ?_⟩
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = mapL (fun d : Sd => ctlT (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc)
      (sideW (conW P (kwOf G.groups)) P.con (tvOf P G.groups circ) (esW (conW P (kwOf G.groups)) P.con G (offsOf P L)) d)) (sdsOf P L) := ⟨_, rfl⟩
  have h3 : @Nat.rec (fun _ => Bool) (runA (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) P l G.groups (muN P l) P.n xs (kapsOf P L) L)
      (fun _ _ => runB (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) P l G.groups (muN P l) P.n xs (kapsOf P L) L) L.md = true := by
    rw [hxs]
    exact h2
  rw [es] at hxs
  obtain ⟨-, b⟩ := and_iff.1 h1
  obtain ⟨b1, b⟩ := and_iff.1 b
  obtain ⟨b2, b⟩ := and_iff.1 b
  obtain ⟨b3, b4⟩ := and_iff.1 b
  have hl : xs.length = lenL L.sd := by rw [hxs, len_map, PackW.lenL_eq]; unfold sdsOf; rw [len_map]
  have hsd := sides hS hC hG hgr hRo hCi hCb hE (fun s hs => fits (by rw [PackW.lenL_eq]; unfold offsOf; rw [len_map]) (all_mem b1 hs)) hxs
  have hrec : ∀ r, r ∈ L.rP ∨ r ∈ L.rM ∨ r ∈ L.rV →
      RecP P l G.groups L.Dc (sdV P td ed L) (recW (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) xs r) r := fun r hr => by
    refine recP hR hG hRo hsd ?_
    rw [hl]
    rcases hr with hr | hr | hr
    · exact all_mem b2 hr
    · exact all_mem b3 hr
    · exact all_mem b4 hr
  cases hm : L.md with
  | zero =>
    rw [hm] at h3
    have h4 : runA (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) P l G.groups (muN P l) P.n xs (kapsOf P L) L = true := h3
    unfold runA at h4
    have h5 := all_mem h4 he
    have h6 := all_mem (l := e.nds) h5 hd
    exact testA hK hP hG hgr hRo hTr hθ hrec h6
  | succ m =>
    rw [hm] at h3
    have h4 : runB (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) P l G.groups (muN P l) P.n xs (kapsOf P L) L = true := h3
    unfold runB at h4
    have h5 := all_mem h4 he
    have h6 := all_mem (l := e.nds) h5 hd
    exact testB hK hT hD hG hgr hRo hTr hTa hrec rfl rfl h6
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.S18.LevReal
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S18
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev
noncomputable section
namespace LRe
def ca (groups : List (List PairCert.Wave)) (ct sn : ℕ → ℤ) (x y p i : ℕ) : ℤ :=
  ct (((groups.getD p []).getD i ⟨0, true⟩).q * y) * ct (p * x) -
    ((groups.getD p []).getD i ⟨0, true⟩).sg * sn (((groups.getD p []).getD i ⟨0, true⟩).q * y) * sn (p * x)
def cb (groups : List (List PairCert.Wave)) (ct sn : ℕ → ℤ) (x y p i : ℕ) : ℤ :=
  -(ct (((groups.getD p []).getD i ⟨0, true⟩).q * y) * sn (p * x)) -
    ((groups.getD p []).getD i ⟨0, true⟩).sg * sn (((groups.getD p []).getD i ⟨0, true⟩).q * y) * ct (p * x)
def VL (groups : List (List PairCert.Wave)) (ct sn : ℕ → ℤ) (x y : ℕ) (g : Bool → ℕ → ℕ → ℤ) : ℤ :=
  ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (ca groups ct sn x y p i * g false p i + cb groups ct sn x y p i * g true p i)
variable (groups : List (List PairCert.Wave)) (ct sn : ℕ → ℤ) (x y : ℕ)
theorem vint_VL (z : ℕ → ℕ → ℕ → ℤ × ℤ) (j : ℕ) : Vint groups ct sn z 1 x y j = VL groups ct sn x y fun im p i => part im (z p i j) := by
  unfold Vint Yint VL
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [one_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show part false (z p i j) = (z p i j).1 from rfl, show part true (z p i j) = (z p i j).2 from rfl]
  unfold ca cb
  ring
theorem VL_sub (g h : Bool → ℕ → ℕ → ℤ) : VL groups ct sn x y (fun im p i => g im p i - h im p i) = VL groups ct sn x y g - VL groups ct sn x y h := by
  unfold VL
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
theorem VL_add (g h : Bool → ℕ → ℕ → ℤ) : VL groups ct sn x y (fun im p i => g im p i + h im p i) = VL groups ct sn x y g + VL groups ct sn x y h := by
  unfold VL
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
theorem VL_mul (c : ℤ) (g : Bool → ℕ → ℕ → ℤ) : VL groups ct sn x y (fun im p i => c * g im p i) = c * VL groups ct sn x y g := by
  unfold VL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
theorem VL_zero : VL groups ct sn x y (fun _ _ _ => 0) = 0 := by
  unfold VL
  exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ => by ring
theorem VL_ct6 (n : ℕ) (G : Bool → ℕ → ℕ → ℕ → ℤ) (j : ℕ) :
    VL groups ct sn x y (fun im p i => ct6 n (G im p i) j) = ct6 n (fun j => VL groups ct sn x y fun im p i => G im p i j) j := by
  unfold ct6
  rw [VL_sub groups ct sn x y (fun im p i => 8 * G im p i j - G im p i ((j + 1) % n)) (fun im p i => G im p i ((j + (n - 1)) % n)),
    VL_sub groups ct sn x y (fun im p i => 8 * G im p i j) (fun im p i => G im p i ((j + 1) % n)), VL_mul groups ct sn x y 8 (fun im p i => G im p i j)]
theorem rcV_cons (n : ℕ) (v : ℕ → ℕ → ℤ) (t : Tm) (r : List Tm) (j : ℕ) : rcV n v (t :: r) j = t.z * ct6 n (v t.i) ((j + t.r) % n) + rcV n v r j := by
  unfold rcV
  rw [List.map_cons, List.sum_cons]
theorem VL_rcV (n : ℕ) (G : Bool → ℕ → ℕ → ℕ → ℕ → ℤ) (r : List Tm) (j : ℕ) :
    VL groups ct sn x y (fun im p i => rcV n (G im p i) r j) = rcV n (fun s j => VL groups ct sn x y fun im p i => G im p i s j) r j := by
  induction r with
  | nil => exact VL_zero groups ct sn x y
  | cons t r ih =>
    simp only [rcV_cons]
    rw [VL_add groups ct sn x y (fun im p i => t.z * ct6 n (G im p i t.i) ((j + t.r) % n)) (fun im p i => rcV n (G im p i) r j), ih,
      VL_mul groups ct sn x y t.z (fun im p i => ct6 n (G im p i t.i) ((j + t.r) % n)), VL_ct6 groups ct sn x y n (fun im p i => G im p i t.i)]
theorem VL_tsV (n : ℕ) (G : Bool → ℕ → ℕ → ℕ → ℕ → ℤ) (L : Lvl) (d : S02.Lev.Nd) (j : ℕ) :
    VL groups ct sn x y (fun im p i => tsV n (G im p i) L d j) = tsV n (fun s j => VL groups ct sn x y fun im p i => G im p i s j) L d j := by
  unfold tsV
  rw [VL_add groups ct sn x y (fun im p i => rcV n (G im p i) (L.rP.getD d.x []) j + rcV n (G im p i) (L.rM.getD d.y []) j)
      (fun im p i => rcV n (G im p i) (L.rV.getD d.v []) ((j + d.s) % n)),
    VL_add groups ct sn x y (fun im p i => rcV n (G im p i) (L.rP.getD d.x []) j) (fun im p i => rcV n (G im p i) (L.rM.getD d.y []) j), VL_rcV, VL_rcV, VL_rcV]
theorem sg_abs (w : PairCert.Wave) : |w.sg| ≤ 1 := by
  unfold PairCert.Wave.sg
  split_ifs <;> simp
theorem c_le {a b c d g T : ℤ} (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T) (hg : |g| ≤ 1) :
    |a * b - g * c * d| ≤ 2 * T ^ 2 ∧ |-(a * b) - g * c * d| ≤ 2 * T ^ 2 := by
  have hT : 0 ≤ T := (abs_nonneg _).trans ha
  have h1 : |a * b| ≤ T * T := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hT
  have h2 : |g * c * d| ≤ 1 * T * T := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hg hc (abs_nonneg _) zero_le_one) hd (abs_nonneg _) (by linarith)
  obtain ⟨p1, p2⟩ := abs_le.1 h1
  obtain ⟨q1, q2⟩ := abs_le.1 h2
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
theorem VL_abs {T B : ℤ} (hc : ∀ k : ℕ, |ct k| ≤ T ∧ |sn k| ≤ T) (g : Bool → ℕ → ℕ → ℤ)
    (hg : ∀ p < 5, ∀ i < waveNum groups p, ∀ im : Bool, 2 * |g im p i| ≤ B) :
    |VL groups ct sn x y g| ≤ 2 * T ^ 2 * B * ((∑ p ∈ Finset.range 5, waveNum groups p : ℕ) : ℤ) := by
  have h : ∀ p ∈ Finset.range 5, |∑ i ∈ Finset.range (waveNum groups p), (ca groups ct sn x y p i * g false p i + cb groups ct sn x y p i * g true p i)| ≤
      2 * T ^ 2 * B * (waveNum groups p : ℤ) := by
    intro p hp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * T ^ 2 * B) fun i hi => ?_).trans (le_of_eq ?_))
    · have g1 := hg p (Finset.mem_range.1 hp) i (Finset.mem_range.1 hi) false
      have g2 := hg p (Finset.mem_range.1 hp) i (Finset.mem_range.1 hi) true
      have sg := sg_abs ((groups.getD p []).getD i ⟨0, true⟩)
      have k1 : |ca groups ct sn x y p i| ≤ 2 * T ^ 2 := (c_le (hc _).1 (hc _).1 (hc _).2 (hc _).2 sg).1
      have k2 : |cb groups ct sn x y p i| ≤ 2 * T ^ 2 := (c_le (hc _).1 (hc _).2 (hc _).2 (hc _).1 sg).2
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have m1 := mul_le_mul_of_nonneg_right k1 (abs_nonneg (g false p i))
      have m2 := mul_le_mul_of_nonneg_right k2 (abs_nonneg (g true p i))
      have m3 := mul_le_mul_of_nonneg_left (show |g false p i| + |g true p i| ≤ B by linarith) (show 0 ≤ 2 * T ^ 2 by positivity)
      linarith
    · rw [Finset.card_range, nsmul_eq_mul]
      ring
  unfold VL
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans (le_of_eq ?_))
  rw [Nat.cast_sum, Finset.mul_sum]
theorem card_waves {Ws : List (List WaveCoef)} (h : Ws.length = 5) : ∑ p ∈ Finset.range 5, waveNum (wavesOf Ws) p = Ws.flatten.length := by
  have h1 := Round.flat_sum h (fun _ : WaveCoef => (1 : ℝ))
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, Round.pairs, Finset.sum_sigma] at h1
  have h2 : ((∑ p ∈ Finset.range 5, waveNum (wavesOf Ws) p : ℕ) : ℝ) = (Ws.flatten.length : ℝ) := by
    rw [h1, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Round.wavesOf_num, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast h2
theorem per_mod {n : ℕ} {f : ℤ → ℝ} (h : Function.Periodic f (n : ℤ)) (m : ℕ) : f ((m % n : ℕ) : ℤ) = f (m : ℤ) := by
  rw [← h.nat_mul (m / n) ((m % n : ℕ) : ℤ)]
  congr 1
  exact_mod_cast Nat.mod_add_div' m n
theorem per_int {n : ℕ} {f : ℤ → ℝ} (h : Function.Periodic f (n : ℤ)) (x k : ℤ) : f (x + k * (n : ℤ)) = f x := by
  have h1 := h.int_mul k x
  rwa [Int.cast_id] at h1
theorem stepU_turn(ws : List WaveCoef) (θ : ℝ) (z : R2d) : stepU ws (θ + 2 * π) z = stepU ws θ z := by
  unfold stepU
  simp only [e_add_two_pi]
theorem sideVal_turn (ws : List WaveCoef) (m : R2d) (t B : ℝ) : Sound.sideVal ws m (t + 2 * π + π / 2) B = Sound.sideVal ws m (t + π / 2) B := by
  have a1 : t + 2 * π + π / 2 + B = t + π / 2 + B + 2 * π := by ring
  have a2 : t + 2 * π + π / 2 - B = t + π / 2 - B + 2 * π := by ring
  unfold Sound.sideVal
  rw [a1, a2]
  simp only [stepU_turn, e_add_two_pi]
theorem gs_turn (ws : List WaveCoef) (O : R2d) (R u v : ℝ) : S04.Gs ws O R (u + 2 * π) (v + 2 * π) = S04.Gs ws O R u v := by
  have h1 : (v + 2 * π - (u + 2 * π)) / 2 = (v - u) / 2 := by ring
  have h2 : (u + 2 * π + (v + 2 * π)) / 2 = (u + v) / 2 + 2 * π := by ring
  have h3 : v + 2 * π - (u + 2 * π) = v - u := by ring
  unfold S04.Gs
  rw [h1, h2, h3, e_add_two_pi, sideVal_turn]
theorem sdG_per (ws : List WaveCoef) (O : R2d) (R : ℝ) {n : ℕ} (hn : 0 < n) (s : Sd) : Function.Periodic (sdG ws O R n s) (n : ℤ) := by
  intro t
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : 2 * π / (n : ℝ) * n = 2 * π := div_mul_cancel₀ _ hn'
  have e1 : 2 * π / (n : ℝ) * ((t + (n : ℤ) : ℤ) : ℝ) + ang s.p1 = 2 * π / n * t + ang s.p1 + 2 * π := by
    push_cast
    linear_combination h
  have e2 : 2 * π / (n : ℝ) * (t : ℝ) + ang s.p1 + 2 * π + 2 * ang s.A = 2 * π / n * t + ang s.p1 + 2 * ang s.A + 2 * π := by ring
  unfold sdG
  rw [e1, e2, gs_turn]
theorem ctR_per {n : ℕ} {f : ℤ → ℝ} (h : Function.Periodic f (n : ℤ)) : Function.Periodic (ctR f) (n : ℤ) := by
  intro t
  unfold ctR
  rw [show t + (n : ℤ) - 1 = t - 1 + n by ring, show t + (n : ℤ) + 1 = t + 1 + n by ring, h t, h (t - 1), h (t + 1)]
theorem recR_per {n : ℕ} {f : ℕ → ℤ → ℝ} (h : ∀ i : ℕ, Function.Periodic (f i) (n : ℤ)) (r : List Tm) : Function.Periodic (recR f r) (n : ℤ) := by
  intro t
  unfold recR
  refine congrArg List.sum (List.map_congr_left fun τ _ => ?_)
  rw [show t + (n : ℤ) + (τ.r : ℤ) = t + τ.r + n by ring, h τ.i]
theorem ct6_near {n : ℕ} (hn : 0 < n) {S E : ℝ} (v : ℕ → ℤ) {f : ℤ → ℝ} (sh : ℝ) (hf : Function.Periodic f (n : ℤ))
    (h : ∀ j < n, |(v j : ℝ) / S - (f j + sh)| ≤ E) {j : ℕ} (hj : j < n) : |((ct6 n v j : ℤ) : ℝ) / (6 * S) - (ctR f j + sh)| ≤ 5 / 3 * E := by
  have h1 := h j hj
  have h2 := h ((j + 1) % n) (Nat.mod_lt _ hn)
  have h3 := h ((j + (n - 1)) % n) (Nat.mod_lt _ hn)
  rw [per_mod hf, show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; rfl] at h2
  rw [per_mod hf, show ((j + (n - 1) : ℕ) : ℤ) = (j : ℤ) - 1 + n by omega, hf] at h3
  have e1 : ((ct6 n v j : ℤ) : ℝ) / (6 * S) = (8 * ((v j : ℝ) / S) - (v ((j + 1) % n) : ℝ) / S - (v ((j + (n - 1)) % n) : ℝ) / S) / 6 := by
    unfold ct6
    push_cast
    ring
  rw [e1, ctR]
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  obtain ⟨c1, c2⟩ := abs_le.1 h3
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem comb (r : List Tm) (g X sh κ : Tm → ℝ) (D : ℝ) (h : ∀ t ∈ r, |X t - (g t + sh t)| ≤ D ∧ |κ t - 2 ^ 60 * (1 - sh t)| ≤ 3) :
    2 ^ 60 * (r.map fun t : Tm => (t.z : ℝ) * g t).sum ≤ 2 ^ 60 * (r.map fun t : Tm => (t.z : ℝ) * X t).sum + (r.map fun t : Tm => (t.z : ℝ) * κ t).sum -
      2 ^ 60 * (r.map fun t : Tm => (t.z : ℝ)).sum + (2 ^ 60 * D + 3) * (r.map fun t : Tm => (t.w : ℝ)).sum := by
  induction r with
  | nil => simp
  | cons t r ih =>
    have ih' := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    have hw : (0 : ℝ) ≤ t.w := Nat.cast_nonneg _
    have hz : (t.z : ℝ) = t.w ∨ (t.z : ℝ) = -t.w := by
      unfold Tm.z
      split_ifs <;> simp
    have key : 2 ^ 60 * ((t.z : ℝ) * g t) ≤ 2 ^ 60 * ((t.z : ℝ) * X t) + (t.z : ℝ) * κ t - 2 ^ 60 * (t.z : ℝ) + (2 ^ 60 * D + 3) * (t.w : ℝ) := by
      rcases hz with e | e <;> rw [e]
      · have k := mul_le_mul_of_nonneg_left (show 2 ^ 60 * (g t - X t + 1) - κ t ≤ 2 ^ 60 * D + 3 by linarith) hw
        linarith
      · have k := mul_le_mul_of_nonneg_left (show 2 ^ 60 * (X t - g t - 1) + κ t ≤ 2 ^ 60 * D + 3 by linarith) hw
        linarith
    simp only [List.map_cons, List.sum_cons]
    linarith
theorem sumS_real (f : Tm → ℕ) (r : List Tm) :
    ((sumS false f r : ℕ) : ℝ) - ((sumS true f r : ℕ) : ℝ) = (r.map fun t : Tm => if t.ng = true then -((f t : ℕ) : ℝ) else ((f t : ℕ) : ℝ)).sum ∧
      ((sumS false f r : ℕ) : ℝ) + ((sumS true f r : ℕ) : ℝ) = (r.map fun t : Tm => ((f t : ℕ) : ℝ)).sum := by
  induction r with
  | nil => simp [sumS]
  | cons t r ih =>
    obtain ⟨i1, i2⟩ := ih
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← i1, ← i2]
    obtain ⟨i, k, ng, w⟩ := t
    cases ng with
    | false =>
      have a : sumS false f (⟨i, k, false, w⟩ :: r) = f ⟨i, k, false, w⟩ + sumS false f r := rfl
      have b : sumS true f (⟨i, k, false, w⟩ :: r) = sumS true f r := rfl
      rw [a, b, Nat.cast_add, if_neg Bool.false_ne_true]
      constructor <;> ring
    | true =>
      have a : sumS false f (⟨i, k, true, w⟩ :: r) = sumS false f r := rfl
      have b : sumS true f (⟨i, k, true, w⟩ :: r) = f ⟨i, k, true, w⟩ + sumS true f r := rfl
      rw [a, b, Nat.cast_add, if_pos rfl]
      constructor <;> ring
theorem kap_real {e1 Dc : ℕ} {ks : List ℕ} {r : List Tm} (hk : 1 ≤ kapR e1 ks r) (hw : sumS false Tm.w r = Dc + sumS true Tm.w r) :
    ((kapR e1 ks r : ℕ) : ℝ) = 1 + (r.map fun t : Tm => (t.z : ℝ) * ((ks.getD t.i 0 : ℕ) : ℝ)).sum + e1 * (r.map fun t : Tm => (t.w : ℝ)).sum ∧
      (r.map fun t : Tm => (t.z : ℝ)).sum = Dc := by
  obtain ⟨a1, -⟩ := sumS_real (fun t : Tm => Nat.mul t.w (nthL 0 ks t.i)) r
  obtain ⟨b1, b2⟩ := sumS_real Tm.w r
  have c1 : (r.map fun t : Tm => if t.ng = true then -((Nat.mul t.w (nthL 0 ks t.i) : ℕ) : ℝ) else ((Nat.mul t.w (nthL 0 ks t.i) : ℕ) : ℝ)).sum =
      (r.map fun t : Tm => (t.z : ℝ) * ((ks.getD t.i 0 : ℕ) : ℝ)).sum := by
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [Nat.mul_eq, nthL_eq, Nat.cast_mul]
    unfold Tm.z
    split_ifs
    · rw [Int.cast_neg, Int.cast_natCast]
      ring
    · rw [Int.cast_natCast]
  have c2 : (r.map fun t : Tm => if t.ng = true then -((t.w : ℕ) : ℝ) else ((t.w : ℕ) : ℝ)).sum = (r.map fun t : Tm => (t.z : ℝ)).sum := by
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    unfold Tm.z
    split_ifs
    · rw [Int.cast_neg, Int.cast_natCast]
    · rw [Int.cast_natCast]
  rw [c1] at a1
  rw [c2] at b1
  have ek : kapR e1 ks r = sumS false (fun t : Tm => Nat.mul t.w (nthL 0 ks t.i)) r + e1 * (sumS false Tm.w r + sumS true Tm.w r) + 1 -
      sumS true (fun t : Tm => Nat.mul t.w (nthL 0 ks t.i)) r := rfl
  rw [ek] at hk ⊢
  have hw' : ((sumS false Tm.w r : ℕ) : ℝ) = Dc + ((sumS true Tm.w r : ℕ) : ℝ) := by exact_mod_cast hw
  constructor
  · rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, b2, Nat.cast_one, ← a1]
    ring
  · linarith
theorem rcV_div (n : ℕ) (V : ℕ → ℕ → ℤ) (r : List Tm) (j : ℕ) (S : ℝ) :
    (r.map fun t : Tm => (t.z : ℝ) * (((ct6 n (V t.i) ((j + t.r) % n) : ℤ) : ℝ) / (6 * S))).sum = ((rcV n V r j : ℤ) : ℝ) / (6 * S) := by
  induction r with
  | nil => simp [rcV]
  | cons t r ih =>
    rw [List.map_cons, List.sum_cons, ih, rcV_cons, Int.cast_add, Int.cast_mul]
    ring
theorem rec_one {n ns Dc e1 : ℕ} (hn : 0 < n) {S D : ℝ} {ks : List ℕ} (V : ℕ → ℕ → ℤ) {g : ℕ → ℤ → ℝ} {sh : ℕ → ℝ} (hg : ∀ i : ℕ, Function.Periodic (g i) (n : ℤ))
    {r : List Tm} (hr : ∀ t ∈ r, t.i < ns) (hw : sumS false Tm.w r = Dc + sumS true Tm.w r) (hk : 1 ≤ kapR e1 ks r)
    (hV : ∀ i < ns, ∀ j < n, |((ct6 n (V i) j : ℤ) : ℝ) / (6 * S) - (g i j + sh i)| ≤ D) (hκ : ∀ i < ns, |((ks.getD i 0 : ℕ) : ℝ) - 2 ^ 60 * (1 - sh i)| ≤ 3)
    (he : 2 ^ 60 * D + 3 ≤ e1) (j : ℕ) :
    2 ^ 60 * recR g r j ≤ 2 ^ 60 * (((rcV n V r j : ℤ) : ℝ) / (6 * S)) + ((kapR e1 ks r : ℕ) : ℝ) - 2 ^ 60 * Dc := by
  have c := comb r (fun t : Tm => g t.i ((j : ℤ) + (t.r : ℤ))) (fun t : Tm => ((ct6 n (V t.i) ((j + t.r) % n) : ℤ) : ℝ) / (6 * S)) (fun t : Tm => sh t.i)
    (fun t : Tm => ((ks.getD t.i 0 : ℕ) : ℝ)) D (fun t ht => by
      refine ⟨?_, hκ _ (hr t ht)⟩
      have h1 := hV t.i (hr t ht) ((j + t.r) % n) (Nat.mod_lt _ hn)
      rwa [per_mod (hg t.i), Nat.cast_add] at h1)
  obtain ⟨k1, k2⟩ := kap_real hk hw
  rw [rcV_div, k2] at c
  have c' : 2 ^ 60 * recR g r j ≤ _ := c
  have sw : 0 ≤ (r.map fun t : Tm => (t.w : ℝ)).sum := List.sum_nonneg fun z hz => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
    exact Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_right he sw
  linarith
theorem recOK_ex {l : LP} {n ns Dc : ℕ} {r : List Tm} (h : recOK l n ns Dc r = true) : (∀ t ∈ r, t.i < ns) ∧ sumS false Tm.w r = Dc + sumS true Tm.w r := by
  unfold recOK at h
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  exact ⟨fun t ht => ble_iff.1 (andB_iff.1 (allL_mem _ _ h1 t ht)).1, Nat.eq_of_beq_eq_true (andB_iff.1 h2).1⟩
theorem getD_mem {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d : α) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h
theorem getD_mapL {α β : Type} (f : α → β) (l : List α) {i : ℕ} (h : i < l.length) (d : α) (d' : β) : (mapL f l).getD i d' = f (l.getD i d) := by
  rw [mapL_eq, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getD_eq_getElem _ _ h]
theorem fin {q a t K A Z T Dc V er : ℝ} (hq : 0 < q) (ha : 0 < a) (ht : 0 < t) (h1 : T ≤ a * V + 2 * t ^ 2 * (3 * a) * K) (h2 : V + t * A ≤ 18 * Dc * q * (t * t))
    (h3 : 6 * q * t * Z ≤ 2 ^ 60 * A) (h4 : 2 ^ 60 * (K / q) ≤ er) : 2 ^ 60 * (T / (6 * (q * a * t ^ 2))) ≤ 3 * 2 ^ 60 * Dc - Z + er := by
  have k : T / (6 * (q * a * t ^ 2)) ≤ 3 * Dc - Z / 2 ^ 60 + K / q := by
    rw [div_le_iff₀ (by positivity)]
    have e0 : K / q * q = K := div_mul_cancel₀ _ hq.ne'
    have e1 : (3 * Dc - Z / 2 ^ 60 + K / q) * (6 * (q * a * t ^ 2)) = 18 * Dc * q * a * t ^ 2 - Z / 2 ^ 60 * (6 * q * a * t ^ 2) + 6 * K * a * t ^ 2 := by
      linear_combination (6 * a * t ^ 2) * e0
    have g1 := mul_le_mul_of_nonneg_left h2 ha.le
    have g2 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ a * t / 2 ^ 60 by positivity)
    rw [e1]
    linarith
  linarith
end LRe
open LRe
theorem realStmt : RealStmt := by
  intro Ws P C D1 gs l L td ed hP hW hO hBd hnode hgs0 hgs1 hsu hL hlev hEd d hT x y hx hy t
  obtain ⟨eT, heT0, heT1, hTr, herr⟩ := hL.err
  have htt := hL.tt_lo
  have hn : 0 < P.n := Nat.mul_pos (by have := hP.c_lo; omega) hP.nc_pos
  have hN : 0 < 2 * l.H := by have := hL.trans.H_pos; omega
  unfold levS levC at hlev
  obtain ⟨h1, h2⟩ := andB_iff.1 hlev
  obtain ⟨hsd, h3⟩ := andB_iff.1 h2
  obtain ⟨hrP, h4⟩ := andB_iff.1 h3
  obtain ⟨hrM, hrV⟩ := andB_iff.1 h4
  have ha : L.a ≤ 1048576 := ble_iff.1 (andB_iff.1 h1).1
  rw [S03.PackW.lenL_eq] at hrP hrM hrV
  clear hlev h1 h2 h3 h4
  have hlen : (sdsOf P L).length = L.sd.length := by
    unfold sdsOf
    rw [mapL_eq, List.length_map]
  obtain ⟨j, k, hj, rfl⟩ : ∃ (j : ℕ) (k : ℤ), j < P.n ∧ t = (j : ℤ) + k * (P.n : ℤ) := by
    have hn' : (0 : ℤ) < (P.n : ℤ) := by exact_mod_cast hn
    have e1 := Int.toNat_of_nonneg (Int.emod_nonneg t hn'.ne')
    refine ⟨(t % (P.n : ℤ)).toNat, t / (P.n : ℤ), ?_, ?_⟩
    · have e2 := Int.emod_lt_of_pos t hn'
      omega
    · rw [e1]
      linarith [Int.mul_ediv_add_emod t (P.n : ℤ), mul_comm (P.n : ℤ) (t / (P.n : ℤ))]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = circR (π / 6 + ang L.a) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 ^ P.sx * (l.tt : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V : ℕ → ℕ → ℤ, V = fun s j => Vint (wavesOf Ws) (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H))
      (Xint P td ed [cP P ((sdsOf P L).getD s ⟨0, 0, 0, 0, 0, 0⟩), cM P ((sdsOf P L).getD s ⟨0, 0, 0, 0, 0, 0⟩)]) 1 x y j := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → ℤ → ℝ, g = fun i => ctR (sdG Ws.flatten (S04.gridN (2 * l.H) x y) R P.n (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩)) := ⟨_, rfl⟩
  have hg : ∀ i : ℕ, Function.Periodic (g i) (P.n : ℤ) := fun i => by
    rw [hgd]
    exact ctR_per (sdG_per _ _ _ hn _)
  have hside : ∀ i < L.sd.length,
      (∀ j < P.n, |((V i j : ℤ) : ℝ) / S - (sdG Ws.flatten (S04.gridN (2 * l.H) x y) R P.n (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩) j + shr R (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩).A)| ≤
        ESide P C D1 eT gs l.tt Ws.flatten.length) ∧
      |(((kapsOf P L).getD i 0 : ℕ) : ℝ) - 2 ^ 60 * (1 - shr R (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩).A)| ≤ 3 := by
    intro i hi
    have hi' : i < (sdsOf P L).length := by rwa [hlen]
    have hs1 := allL_mem _ _ hsd _ (getD_mem hi' ⟨0, 0, 0, 0, 0, 0⟩)
    obtain ⟨f1, f2, f3, f4, f5⟩ := sd_of (P := P) ha (by have := hL.ff_hi; omega) hs1
    have hget : (sdsOf P L).getD i ⟨0, 0, 0, 0, 0, 0⟩ = fillB (tabAt (Nat.add 21 P.ff)) (saOf L) (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩) := by
      unfold sdsOf
      exact getD_mapL _ _ hi _ _
    have eA : ((sdsOf P L).getD i ⟨0, 0, 0, 0, 0, 0⟩).A = (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩).A := by rw [hget, fillB]
    have ep : ((sdsOf P L).getD i ⟨0, 0, 0, 0, 0, 0⟩).p1 = (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩).p1 := by rw [hget, fillB]
    constructor
    · intro j hj
      have h := realSideStmt P Ws C D1 td ed (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) l.tt (2 * l.H) eT gs L.a (offsOf P L) _ hP hW hL.ch hO hBd hTr hN heT0 heT1.le htt hgs0 hgs1
        hnode hsu f1 f2 f3 f4 ha f5 hEd x y j hj
      rw [← hR, ← hS] at h
      unfold sdG at h ⊢
      rw [eA, ep] at h
      rw [hVd]
      exact h
    · have h := kapStmt L.a _ ha f1.A
      rw [← hR] at h
      have ek : (kapsOf P L).getD i 0 = kapU (saOf L) ((sdsOf P L).getD i ⟨0, 0, 0, 0, 0, 0⟩).A := by
        unfold kapsOf
        exact getD_mapL (fun d : Sd => kapU (saOf L) d.A) _ hi' _ _
      rw [ek, ← eA]
      exact h
  have hV6 : ∀ i < L.sd.length, ∀ j < P.n, |((ct6 P.n (V i) j : ℤ) : ℝ) / (6 * S) - (g i j + shr R (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩).A)| ≤
      5 / 3 * ESide P C D1 eT gs l.tt Ws.flatten.length := fun i hi j hj => by
    rw [hgd]
    exact ct6_near hn (V i) _ (sdG_per _ _ _ hn _) (hside i hi).1 hj
  obtain ⟨i1, i2, i3, -, k1, k2, k3, A, z, hA, hz, hθ⟩ := hT
  obtain ⟨a1, a2⟩ := recOK_ex (allL_mem _ _ hrP _ (getD_mem i1 []))
  obtain ⟨b1, b2⟩ := recOK_ex (allL_mem _ _ hrM _ (getD_mem i2 []))
  obtain ⟨c1, c2⟩ := recOK_ex (allL_mem _ _ hrV _ (getD_mem i3 []))
  have r1 := rec_one hn V hg a1 a2 k1 hV6 (fun i hi => (hside i hi).2) herr j
  have r2 := rec_one hn V hg b1 b2 k2 hV6 (fun i hi => (hside i hi).2) herr j
  have r3 := rec_one hn V hg c1 c2 k3 hV6 (fun i hi => (hside i hi).2) herr ((j + d.s) % P.n)
  have hc : ∀ i : ℕ, |ctN l.tt (2 * l.H) i| ≤ (l.tt : ℤ) ∧ |snN l.tt (2 * l.H) i| ≤ (l.tt : ℤ) := fun i => trigN_le hTr heT1 i
  have q1 := VL_abs (wavesOf Ws) (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) x y (B := 3 * 2 ^ l.m1) hc
    (fun im p i => 2 ^ l.m1 * part im (z p i j) - tsV P.n (sdV P td ed L im p i) L d j) (fun p hp i hi im => hz p hp i hi j hj im)
  have q2 : (fun s j => VL (wavesOf Ws) (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) x y fun im p i => sdV P td ed L im p i s j) = V := by
    rw [hVd]
    funext s j
    exact (vint_VL _ _ _ _ _ _ _).symm
  rw [VL_sub _ _ _ _ _ (fun im p i => 2 ^ l.m1 * part im (z p i j)) (fun im p i => tsV P.n (sdV P td ed L im p i) L d j),
    VL_mul _ _ _ _ _ (2 ^ l.m1) (fun im p i => part im (z p i j)), VL_tsV, q2, ← vint_VL, card_waves hW.1] at q1
  have q3 : tsV P.n V L d j ≤ 2 ^ l.m1 * Vz l (wavesOf Ws) z x y j + 2 * (l.tt : ℤ) ^ 2 * (3 * 2 ^ l.m1) * (Ws.flatten.length : ℤ) := by
    have q4 := (abs_le.1 q1).1
    unfold Vz
    linarith
  have t1 : ((tsV P.n V L d j : ℤ) : ℝ) ≤ 2 ^ l.m1 * ((Vz l (wavesOf Ws) z x y j : ℤ) : ℝ) + 2 * (l.tt : ℝ) ^ 2 * (3 * 2 ^ l.m1) * (Ws.flatten.length : ℝ) := by
    exact_mod_cast q3
  have t2 : ((Vz l (wavesOf Ws) z x y j : ℤ) : ℝ) + (l.tt : ℝ) * (A : ℝ) ≤ 18 * (L.Dc : ℝ) * 2 ^ (P.sx - l.m1) * ((l.tt : ℝ) * (l.tt : ℝ)) := by
    have h := hθ x y j hx hy hj
    have e1 : thMax P l L.Dc = 18 * L.Dc * 2 ^ (P.sx - l.m1) * (l.tt * l.tt) := rfl
    rw [e1] at h
    exact_mod_cast h
  have t3 : 6 * (2 : ℝ) ^ (P.sx - l.m1) * (l.tt : ℝ) * (((kapR l.e1 (kapsOf P L) (L.rP.getD d.x []) : ℕ) : ℝ) + ((kapR l.e1 (kapsOf P L) (L.rM.getD d.y []) : ℕ) : ℝ) +
      ((kapR l.e1 (kapsOf P L) (L.rV.getD d.v []) : ℕ) : ℝ) + ((L.Dc : ℝ) * (L.m : ℝ) + (l.er : ℝ))) ≤ 2 ^ 60 * (A : ℝ) := by
    unfold S02.Lev.kR at hA
    exact_mod_cast hA
  have tt0 : (0 : ℝ) < l.tt := by
    have : 0 < l.tt := by omega
    exact_mod_cast this
  have t4 := fin (by positivity) (by positivity) tt0 t1 t2 t3 hL.cut
  have e1 : (2 : ℝ) ^ P.sx = 2 ^ (P.sx - l.m1) * 2 ^ l.m1 := by rw [← pow_add, Nat.sub_add_cancel hL.pack.m1_hi]
  rw [← e1, ← hS] at t4
  have e2 : ((tsV P.n V L d j : ℤ) : ℝ) / (6 * S) = ((rcV P.n V (L.rP.getD d.x []) j : ℤ) : ℝ) / (6 * S) + ((rcV P.n V (L.rM.getD d.y []) j : ℤ) : ℝ) / (6 * S) +
      ((rcV P.n V (L.rV.getD d.v []) ((j + d.s) % P.n) : ℤ) : ℝ) / (6 * S) := by
    unfold tsV
    rw [Int.cast_add, Int.cast_add]
    ring
  rw [e2] at t4
  have e3 : nodeR Ws.flatten (S04.gridN (2 * l.H) x y) R P.n L d ((j : ℤ) + k * (P.n : ℤ)) =
      recR g (L.rP.getD d.x []) (j : ℤ) + recR g (L.rM.getD d.y []) (j : ℤ) + recR g (L.rV.getD d.v []) (((j + d.s) % P.n : ℕ) : ℤ) := by
    have e4 : nodeR Ws.flatten (S04.gridN (2 * l.H) x y) R P.n L d ((j : ℤ) + k * (P.n : ℤ)) =
        recR g (L.rP.getD d.x []) ((j : ℤ) + k * (P.n : ℤ)) + recR g (L.rM.getD d.y []) ((j : ℤ) + k * (P.n : ℤ)) +
          recR g (L.rV.getD d.v []) ((j : ℤ) + k * (P.n : ℤ) + (d.s : ℤ)) := by
      rw [hgd]
      rfl
    rw [e4, per_mod (recR_per hg _), Nat.cast_add, show (j : ℤ) + k * (P.n : ℤ) + (d.s : ℤ) = (j : ℤ) + (d.s : ℤ) + k * (P.n : ℤ) by ring, per_int (recR_per hg _),
      per_int (recR_per hg _), per_int (recR_per hg _)]
  rw [← hR, e3]
  have e5 : (L.Dc : ℝ) * L.m / 2 ^ 60 * 2 ^ 60 = L.Dc * L.m := div_mul_cancel₀ _ (by positivity)
  linarith
end
end E99Hoop.Slim.S18
end

section -- E99Hoop.Slim.S08.LevPos
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03
namespace Pos
theorem andB_both {a b : Bool} (h : andB a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact absurd h Bool.false_ne_true
theorem notop {w m N x : ℕ} {f : ℕ → ℤ} (hwm : w = m + 1) (h : IsPack w N x f) (h0 : ∀ i < N, 0 ≤ f i) (h1 : ∀ i < N, f i < 2 ^ w)
    (ht : x &&& (2 ^ m * rep w N) = 0) {i : ℕ} (hi : i < N) : f i < 2 ^ m := by
  subst hwm
  have hw := Nat.succ_pos m
  have hmm : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)
  obtain ⟨e1, e2⟩ := PackW.divmod_unique (n := m + 1) (D := (m + 1) * i + m) (q := i) (j := m) (Nat.lt_succ_self m) rfl
  have e := congrArg (fun z : ℕ => z.testBit ((m + 1) * i + m)) ht
  simp only [Nat.testBit_and, Nat.zero_testBit] at e
  rw [h.testBit hw h0 h1, (const_pack hw N (2 ^ m)).testBit hw (fun i _ => Int.natCast_nonneg _) (fun i _ => by exact_mod_cast hmm), e1, e2, Int.toNat_natCast,
    Trip.bit_top hmm, Trip.bit_top (IsPack.toNat_lt (h1 i hi)), decide_eq_true hi, decide_eq_true le_rfl] at e
  have e' : ¬ 2 ^ m ≤ (f i).toNat := by simpa using e
  have h2 := Int.toNat_of_nonneg (h0 i hi)
  rw [← h2]
  exact_mod_cast Nat.lt_of_not_le e'
end Pos
open Pos
theorem posStmt (hX : XStmt) : PosStmt := by
  unfold PosStmt
  intro P groups l Z a θ z hG hg hT hθ hZ h x y j hx hy hj
  obtain ⟨m, hm⟩ : ∃ m, P.F = m + 3 := ⟨P.F - 3, by have := hT.F_lo; omega⟩
  obtain ⟨ha, hl⟩ := andB_both h
  have ha' : l.tt * a ≤ 2 ^ (P.F - 3) := by
    have h1 : a ≤ 2 ^ (P.F - 3) / l.tt := Nat.le_of_ble_eq_true ha
    exact (Nat.mul_le_mul_left _ h1).trans (Nat.mul_div_le _ _)
  have p8 : 2 ^ P.F = 8 * 2 ^ (P.F - 3) := by rw [hm, Nat.add_sub_cancel, pow_add]; ring
  have p4 : 2 ^ (P.F - 1) = 4 * 2 ^ (P.F - 3) := by rw [hm, Nat.add_sub_cancel, show m + 3 - 1 = m + 2 by omega, pow_add]; ring
  have pV : 2 ^ (P.F - 4) ≤ 2 ^ (P.F - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨hV, hlen, hp⟩ := hX P groups l Z a 0 (5 * 2 ^ (P.F - 3) - (θ + 1)) z hG hg hT (Nat.zero_le _) (by omega) (by omega) ha' hZ
  have hn := hG.n_pos
  have hF1 : P.F = P.F - 1 + 1 := by omega
  have one : ∀ X t : ℕ, X < 2 * l.H → IsPack P.F (2 * l.H * (P.n + 0)) t
      (fun D => Vz l groups z X (D / (P.n + 0)) (D % (P.n + 0) % P.n) + l.tt * a + ((5 * 2 ^ (P.F - 3) - (θ + 1) : ℕ) : ℤ) - 2 ^ (P.F - 3)) →
      Nat.beq (Nat.land t (cT P l (kwOf groups) 0).top) 0 = true → Vz l groups z X y j + l.tt * a ≤ θ := by
    intro X t hXH hq ht
    have ht : t &&& (cT P l (kwOf groups) 0).top = 0 := Nat.eq_of_beq_eq_true ht
    rw [show (cT P l (kwOf groups) 0).top = 2 ^ (P.F - 1) * rep P.F (2 * l.H * (P.n + 0)) from congrArg (fun z : ℕ => 2 ^ (P.F - 1) * z) (repS_eq P.F _)] at ht
    have q8 : (2 : ℤ) ^ P.F = 8 * 2 ^ (P.F - 3) := by exact_mod_cast p8
    have q4 : (2 : ℤ) ^ (P.F - 1) = 4 * 2 ^ (P.F - 3) := by exact_mod_cast p4
    have qV : (2 : ℤ) ^ (P.F - 4) ≤ 2 ^ (P.F - 3) := by exact_mod_cast pV
    have qa : (l.tt : ℤ) * a ≤ 2 ^ (P.F - 3) := by exact_mod_cast ha'
    have qa0 : (0 : ℤ) ≤ (l.tt : ℤ) * a := by positivity
    have qe : ((5 * 2 ^ (P.F - 3) - (θ + 1) : ℕ) : ℤ) = 5 * 2 ^ (P.F - 3) - (θ + 1) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have qθ : 4 * ((θ : ℤ) + 1) ≤ 2 ^ P.F := by exact_mod_cast hθ
    have b : ∀ D < 2 * l.H * (P.n + 0), |Vz l groups z X (D / (P.n + 0)) (D % (P.n + 0) % P.n)| ≤ 2 ^ (P.F - 4) := fun D hD =>
      hV X hXH _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hD)) _ (Nat.mod_lt _ hn)
    have hy1 : y * P.n + j < 2 * l.H * P.n := by
      calc y * P.n + j < (y + 1) * P.n := by rw [Nat.succ_mul]; omega
        _ ≤ 2 * l.H * P.n := Nat.mul_le_mul_right _ hy
    obtain ⟨e1, e2⟩ := PackW.divmod_unique (n := P.n) (D := y * P.n + j) (q := y) (j := j) hj (by ring)
    have r := notop hF1 hq (fun D hD => by
        have := abs_le.1 (b D hD)
        rw [qe]
        linarith) (fun D hD => by
        have := abs_le.1 (b D hD)
        rw [qe, q8]
        have : (0 : ℤ) ≤ θ := Int.natCast_nonneg θ
        linarith [show (0 : ℤ) < 2 ^ (P.F - 3) by positivity]) ht (i := y * P.n + j) hy1
    beta_reduce at r
    rw [Nat.add_zero, e1, e2, Nat.mod_eq_of_lt hj, qe, q4] at r
    linarith
  have two : ∀ x₀ < l.H, Vz l groups z x₀ y j + l.tt * a ≤ θ ∧ Vz l groups z (x₀ + l.H) y j + l.tt * a ≤ θ := by
    intro x₀ hx₀
    have h1 := hp x₀ hx₀
    have h2 := List.all_eq_true.1 ((allL_eq _ _).symm.trans hl) _ (List.getElem_mem (hlen.symm ▸ hx₀))
    rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hx₀)] at h1
    obtain ⟨t1, t2⟩ := andB_both h2
    exact ⟨one _ _ (by omega) h1.1 t1, one _ _ (by omega) h1.2 t2⟩
  by_cases hc : x < l.H
  · exact (two x hc).1
  · have := (two (x - l.H) (by omega)).2
    rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hc)] at this
end E99Hoop.Slim.S02.Lev
end
