import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part029
import Conjectures.Erdos.P99.Part032
import Conjectures.Erdos.P99.Part068
import Conjectures.Erdos.P99.Part078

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

section -- Erdos99Lean.LBonChain
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem isoperimetric_of_bonnesen_R (hBR : BonnesenRHull) : Isoperimetric := by
  intro S hS
  have hpre : ∀ s : Set ℂ, (Erdos99.toC.toHomeomorph : R2d → ℂ) ⁻¹' s = Erdos99.toC ⁻¹' s := fun s => rfl
  have hKc : IsCompact (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
    rw [← hpre]
    exact Erdos99.toC.toHomeomorph.isCompact_preimage.2 (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have hEq : Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ) =
      convexHull ℝ ((S.image Erdos99.toC.symm : Finset R2d) : Set R2d) := by
    have h1 := LinearMap.image_convexHull (Erdos99.toC.symm.toLinearEquiv.toLinearMap) (S : Set ℂ)
    have hf : (⇑(Erdos99.toC.symm.toLinearEquiv.toLinearMap) : ℂ → R2d) = Erdos99.toC.symm := rfl
    rw [hf] at h1
    rw [Finset.coe_image, ← h1]
    ext x
    constructor
    · intro hx
      exact ⟨Erdos99.toC x, hx, Erdos99.toC.symm_apply_apply x⟩
    · rintro ⟨z, hz, rfl⟩
      show Erdos99.toC (Erdos99.toC.symm z) ∈ convexHull ℝ (S : Set ℂ)
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hz
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := hS
    exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨z, interior_subset hz⟩)
  have hB : planeArea (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) ≤
      convexPerimeter (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) *
        encRadius (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) -
      Real.pi * encRadius (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) ^ 2 := by
    rw [hEq]
    exact hBR _ (Finset.image_nonempty.2 hSne)
  have hiso := four_pi_mul_le_sq_of_bonnesenR hB
  rw [convexPerimeter_hull_eq hS] at hiso
  have hmono : cArea (interior (convexHull ℝ (S : Set ℂ))) ≤
      planeArea (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
    unfold cArea planeArea
    exact ENNReal.toReal_mono hKc.measure_lt_top.ne
      (MeasureTheory.measure_mono (Set.preimage_mono interior_subset))
  have h4 : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  have h2 := mul_le_mul_of_nonneg_left hmono h4
  linarith
theorem IsOptimal.hull_bounds_quarter_R (hBon : BonnesenRHull) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 0 < Metric.diam (A : Set R2d)) :
    0 < Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) ∧
    (Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4)) ^ 4 = Metric.diam (A : Set R2d) ∧
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤
      10746 / 10000 * (Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4)) ^ 2 ∧
    hullRho A ≤ 10367 / 10000 * (Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4)) ^ 3 +
      5571 / 10000 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := by
  have hM := hA.s0a_hull_pos_bon_R hBon hD
  have hρ := hA.rho_hull_le_rpow_pos_R hBon l4Area hD
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set R2d) := ⟨_, rfl⟩
  rw [← hDd] at hD hM hρ ⊢
  have e1 : Real.sqrt (Real.sqrt D) = D ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD.le]
    norm_num
  have e2 : (D ^ ((1 : ℝ) / 4)) ^ 3 = D ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
    norm_num
  have hs : Real.sqrt D = (D ^ ((1 : ℝ) / 4)) ^ 2 := by
    rw [← e1, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h4 : (D ^ ((1 : ℝ) / 4)) ^ 4 = D := by
    have h0 := Real.sq_sqrt hD.le
    rw [hs] at h0
    linear_combination h0
  refine ⟨Real.rpow_pos_of_pos hD _, h4, ?_, ?_⟩
  · have e : Real.sqrt (2 * D / Real.sqrt 3) = Real.sqrt (2 / Real.sqrt 3) * Real.sqrt D := by
      rw [show 2 * D / Real.sqrt 3 = 2 / Real.sqrt 3 * D by ring, Real.sqrt_mul (by positivity)]
    rw [e, hs] at hM
    have hc := s0a_consts.1
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (D ^ ((1 : ℝ) / 4)))
    linarith
  · rw [e2]
    exact hρ
theorem IsLexMinimalOptimum.theoremK_bracket_R (hBon : BonnesenRHull) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) {ε : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set R2d) ≤ dist v w) :
    (232 / 10 ≤ ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) →
      0 < 3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
        (hullRadius A - Metric.diam (A : Set R2d) / 2) - hullRho A) ∧
    (453 / 10 ≤ ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) →
      3 * ε ^ 2 * Metric.diam (A : Set R2d) / 128 ≤
        3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) -
          (hullRadius A - Metric.diam (A : Set R2d) / 2) - hullRho A) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set R2d) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le hℓ0 hℓD
  obtain ⟨hy, hy4, hM, hρ⟩ := h.1.1.hull_bounds_quarter_R hBon hD
  obtain ⟨y, hyd⟩ : ∃ y, y = Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hyd] at hy hy4 hM hρ ⊢
  obtain ⟨M, hMd⟩ : ∃ M, M = hullRadius A - Metric.diam (A : Set R2d) / 2 := ⟨_, rfl⟩
  rw [← hMd] at hM ⊢
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set R2d) := ⟨_, rfl⟩
  rw [← hDd] at hεℓ hℓD hD hy4 ⊢
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hD]
  have hmain : 3 * ε ^ 2 * D / 64 ≤ 3 * dist v w ^ 2 / (64 * D) := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hD)]
    nlinarith [mul_le_mul hεℓ hεℓ (mul_nonneg hε.le hD.le) hℓ0.le]
  obtain ⟨hA1, hA2⟩ := kthm_arith hy hε hε1 hM hρ
  rw [hy4] at hA1 hA2
  constructor
  · intro hx
    linarith [hA1 hx]
  · intro hx
    linarith [hA2 hx]
theorem IsLexMinimalOptimum.theoremK_half_R (hBon : BonnesenRHull) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) {ε : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set R2d) ≤ dist v w)
    (hth : 453 / 10 ≤ ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4)) :
    3 / 512 * ε ^ 3 * Metric.diam (A : Set R2d) ^ 2 ≤ ((unitEdges A).card : ℝ) ∧
    3 / 1024 * ε ^ 3 * Metric.diam (A : Set R2d) ^ 2 ≤ ((core A).card : ℝ) ∧
    ε ^ 3 / 310 * n * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) ≤ ((core A).card : ℝ) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set R2d) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le hℓ0 hℓD
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hD]
  obtain ⟨hy, hy4, -, -⟩ := h.1.1.hull_bounds_quarter_R hBon hD
  have hℓ8 : 8 < dist v w := kthm_eight_lt hε hε1 hy hy4 hεℓ (by linarith)
  have hbr := (h.theoremK_bracket_R hBon hs hε hεℓ).2 hth
  have hc0 : 0 ≤ 3 * ε ^ 2 * Metric.diam (A : Set R2d) / 128 := by positivity
  obtain ⟨hU, hC⟩ := h.kthm_counts hs hℓ8 hεℓ hc0 hbr
  have hn := h.1.1.kthm_n_frac_le
  have hQ := kthm_frac_le_of_pi hn
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set R2d) := ⟨_, rfl⟩
  rw [← hDd] at hU hC hQ ⊢
  have eU : ε * D / 4 * (3 * ε ^ 2 * D / 128) = 3 / 512 * ε ^ 3 * D ^ 2 := by ring
  have eC : ε * D / 8 * (3 * ε ^ 2 * D / 128) = 3 / 1024 * ε ^ 3 * D ^ 2 := by ring
  rw [eU] at hU
  rw [eC] at hC
  refine ⟨hU, hC, ?_⟩
  have hε3 : 0 ≤ ε ^ 3 := by positivity
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = (n : ℝ) * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) := ⟨_, rfl⟩
  rw [← hQd] at hQ
  have e : ε ^ 3 / 310 * n * (1 - 4 / Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) = ε ^ 3 / 310 * Q := by
    rw [hQd]
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hQ hε3, hC, mul_nonneg hε3 (sq_nonneg D)]
theorem IsLexMinimalOptimum.theoremK_frac_R (hBon : BonnesenRHull) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) {ε τ : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set R2d) ≤ dist v w) (hτ1 : τ ≤ 1)
    (hth : 64 ≤ τ * (ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4))) :
    3 / 256 * (1 - τ) * ε ^ 3 * Metric.diam (A : Set R2d) ^ 2 ≤ ((unitEdges A).card : ℝ) ∧
    3 / 512 * (1 - τ) * ε ^ 3 * Metric.diam (A : Set R2d) ^ 2 ≤ ((core A).card : ℝ) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set R2d) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le hℓ0 hℓD
  have hε1 : ε ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    linarith [mul_lt_mul_of_pos_right hcon hD]
  obtain ⟨hy, hy4, hM, hρ⟩ := h.1.1.hull_bounds_quarter_R hBon hD
  have hx0 : 0 ≤ ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := mul_nonneg (sq_nonneg ε) hy.le
  have hx64 : 64 ≤ ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := by
    linarith [mul_nonneg (sub_nonneg.2 hτ1) hx0]
  have hℓ8 : 8 < dist v w := kthm_eight_lt hε hε1 hy hy4 hεℓ (by linarith)
  have hε21 : ε ^ 2 ≤ 1 := by
    have h5 := mul_le_mul hε1 hε1 hε.le (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hy1 : 1 ≤ Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) := by
    linarith [mul_nonneg (sub_nonneg.2 hε21) hy.le]
  have hfr := kthm_arith_frac hy1 hM hρ hth
  rw [hy4] at hfr
  have hmain : 3 * ε ^ 2 * Metric.diam (A : Set R2d) / 64 ≤
      3 * dist v w ^ 2 / (64 * Metric.diam (A : Set R2d)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 64) hD)]
    linarith [mul_le_mul hεℓ hεℓ (mul_nonneg hε.le hD.le) hℓ0.le]
  have hc0 : 0 ≤ (1 - τ) * (3 * ε ^ 2 * Metric.diam (A : Set R2d) / 64) :=
    mul_nonneg (by linarith) (by positivity)
  obtain ⟨hU, hC⟩ := h.kthm_counts hs hℓ8 hεℓ hc0 (by linarith)
  obtain ⟨D, hDd⟩ : ∃ D, D = Metric.diam (A : Set R2d) := ⟨_, rfl⟩
  rw [← hDd] at hU hC ⊢
  have eU : ε * D / 4 * ((1 - τ) * (3 * ε ^ 2 * D / 64)) = 3 / 256 * (1 - τ) * ε ^ 3 * D ^ 2 := by ring
  have eC : ε * D / 8 * ((1 - τ) * (3 * ε ^ 2 * D / 64)) = 3 / 512 * (1 - τ) * ε ^ 3 * D ^ 2 := by ring
  rw [eU] at hU
  rw [eC] at hC
  exact ⟨hU, hC⟩
theorem IsLexMinimalOptimum.theoremK_frac_of_large_R (hBon : BonnesenRHull) {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {v w : R2d} (hs : IsEdgeT A v w) {ε η : ℝ} (hε : 0 < ε)
    (hεℓ : ε * Metric.diam (A : Set R2d) ≤ dist v w) (hη : 0 < η) (hη1 : η ≤ 1)
    (hsY : (128 / (ε ^ 2 * η)) ^ 4 + 2 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi)) :
    3 / 512 * (1 - η / 2) * ε ^ 3 * Metric.diam (A : Set R2d) ^ 2 ≤ ((core A).card : ℝ) := by
  have hℓ0 : 0 < dist v w := dist_pos.2 hs.2.2.1
  have hℓD : dist v w ≤ Metric.diam (A : Set R2d) :=
    dist_le_diam A v w (diamPoints_subset A hs.1) (diamPoints_subset A hs.2.1)
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le hℓ0 hℓD
  obtain ⟨hy, hy4, -, -⟩ := h.1.1.hull_bounds_quarter_R hBon hD
  have hlow := h.1.1.sqrt_sub_two_le_diam
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = 128 / (ε ^ 2 * η) := ⟨_, rfl⟩
  rw [← hYd] at hsY
  have hne : ε ^ 2 * η ≠ 0 := by positivity
  have hYη : η * (ε ^ 2 * Y) = 128 := by
    rw [hYd, show η * (ε ^ 2 * (128 / (ε ^ 2 * η))) = 128 / (ε ^ 2 * η) * (ε ^ 2 * η) by ring,
      div_mul_cancel₀ _ hne]
  have hyY : Y ≤ Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) :=
    kthm_le_of_pow_four hy.le (by rw [hy4]; linarith)
  have hηε : 0 ≤ η * ε ^ 2 := mul_nonneg hη.le (sq_nonneg ε)
  have hth : 64 ≤ η / 2 * (ε ^ 2 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4)) := by
    linarith [mul_le_mul_of_nonneg_left hyY hηε]
  exact (h.theoremK_frac_R hBon hs hε hεℓ (by linarith) hth).2
theorem theoremK_asymptotic_R (hBon : BonnesenRHull) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, IsLexMinimalOptimum n A → ∀ v w : R2d, IsEdgeT A v w →
      ε * Metric.diam (A : Set R2d) ≤ dist v w → ε ^ 3 / 155 * n * (1 - η) ≤ ((core A).card : ℝ) := by
  rcases le_or_gt 1 η with hη1 | hη1
  · refine ⟨0, fun n _ A _ v w _ _ => ?_⟩
    have h1 : ε ^ 3 / 155 * (n : ℝ) * (1 - η) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h2 : (0 : ℝ) ≤ ((core A).card : ℝ) := Nat.cast_nonneg _
    linarith
  · obtain ⟨N, hN⟩ := kthm_exists_N hε hη
    refine ⟨N, fun n hn A h v w hs hεℓ => ?_⟩
    obtain ⟨hs8, hsY⟩ := hN n hn
    have hC := h.theoremK_frac_of_large_R hBon hs hε hεℓ hη hη1.le hsY
    have hQ := kthm_frac_le_of_pi h.1.1.kthm_n_frac_le
    exact kthm_asym_arith hε hη1 (Nat.cast_nonneg n) (kthm_frac_ge hη hs8) hQ hC
theorem xcap_of_core_lt_R (hBon : BonnesenRHull) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, IsLexMinimalOptimum n A →
      ((core A).card : ℝ) < ε ^ 3 / 310 * n → ∀ v w : R2d, IsEdgeT A v w →
        dist v w < ε * Metric.diam (A : Set R2d) := by
  obtain ⟨N, hN⟩ := theoremK_asymptotic_R hBon hε (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨N, fun n hn A h hC v w hs => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := hN n hn A h v w hs hcon
  have e : ε ^ 3 / 155 * (n : ℝ) * (1 - 1 / 2) = ε ^ 3 / 310 * n := by ring
  rw [e] at h1
  linarith
theorem k5Outer_of_b42_R (hBon : BonnesenRHull) (hC5 : C5aCaps) (hB42 : B42Pockets) : K5Outer := by
  intro δ hδ hδ1 θ hθ
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (155 * δ) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  rw [← hε]
  have h155 : 0 ≤ 155 * δ := by positivity
  have hε0 : 0 < ε := by
    rw [hε]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hε1 : ε < 1 := by
    rw [hε]
    exact Real.rpow_lt_one h155 hδ1 (by norm_num)
  have hε3 : ε ^ 3 = 155 * δ := by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul h155]
    norm_num
  obtain ⟨d, hd, hdc⟩ := Metric.continuousAt_iff.1 (continuousAt_k5Bound hε0.le hε1) (θ / 2) (by positivity)
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε + min d (1 - ε) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < min d (1 - ε) := lt_min hd (by linarith)
  have hm1 : min d (1 - ε) ≤ 1 - ε := min_le_right _ _
  have hm2 : min d (1 - ε) ≤ d := min_le_left _ _
  have hεε' : ε < ε' := by rw [hε']; linarith
  have hε'1 : ε' < 1 := by rw [hε']; linarith
  have hε'0 : 0 < ε' := by linarith
  have hk : k5Bound ε' < k5Bound ε + θ / 2 := by
    have hdist : dist ε' ε < d := by
      rw [Real.dist_eq, hε', add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    have h := hdc hdist
    rw [Real.dist_eq] at h
    linarith [le_abs_self (k5Bound ε' - k5Bound ε)]
  have hε'3 : 0 < ε' ^ 3 := by positivity
  have hlt3 : ε ^ 3 < ε' ^ 3 := pow_lt_pow_left₀ hεε' hε0.le (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 - ε ^ 3 / ε' ^ 3) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    have : ε ^ 3 / ε' ^ 3 < 1 := (div_lt_one hε'3).2 hlt3
    linarith
  obtain ⟨N1, hN1⟩ := theoremK_asymptotic_R hBon hε'0 hη0
  obtain ⟨N2, hN2⟩ := hC5 ε' hε'0 hε'1 (θ / 4) (by positivity)
  obtain ⟨N3, hN3⟩ := hB42 ε' hε'0 (θ / 4) (by positivity)
  refine ⟨max (max N1 N2) (max N3 1), fun n hn A h hC F hF hFb => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn4
  have hL : ∀ v w : R2d, IsEdgeT A v w → dist v w ≤ ε' * Metric.diam (A : Set R2d) := by
    intro v w hT
    by_contra hcon
    push Not at hcon
    have hK := hN1 n hn1 A h v w hT hcon.le
    have hdiv : ε' ^ 3 * (ε ^ 3 / ε' ^ 3) = ε ^ 3 := mul_div_cancel₀ _ hε'3.ne'
    have key : ε' ^ 3 / 155 * (n : ℝ) * (1 - η) = (ε' ^ 3 + ε ^ 3) / 2 / 155 * n := by
      rw [hη]
      have e1 : ε' ^ 3 / 155 * (n : ℝ) * (1 - (1 - ε ^ 3 / ε' ^ 3) / 2) =
          (ε' ^ 3 + ε' ^ 3 * (ε ^ 3 / ε' ^ 3)) / 2 / 155 * n := by ring
      rw [e1, hdiv]
    have hδe : δ = ε ^ 3 / 155 := by rw [hε3]; ring
    have hgap : 0 < ((ε' ^ 3 + ε ^ 3) / 2 / 155 - δ) * (n : ℝ) := by
      refine mul_pos ?_ hnpos
      rw [hδe]
      linarith
    linarith
  have hsub := h.outer_subset hF hFb hL
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤
      ((capRattlers A).card : ℝ) +
        ((((longEdgesT A).filter (fun p => dist p.1 p.2 ≤ ε' * Metric.diam (A : Set R2d))).biUnion
          (fun p => pocketRattlers A p.1 p.2)).card : ℝ) := by
    exact_mod_cast hcard
  have hc := hN2 n hn2 A h hL
  have hp := hN3 n hn3 A h
  have hkb : k5Bound ε' = 883 / 100 * ε' + ε' * Real.tan (Real.arcsin ε') := rfl
  have hfin : (k5Bound ε' + θ / 2) * (n : ℝ) ≤ (k5Bound ε + θ) * n := by
    refine mul_le_mul_of_nonneg_right ?_ hnpos.le
    linarith
  rw [hkb] at hfin
  linarith
theorem isCaseH_of_lexMin_seq_LC15_R (hR7 : RattlerFaceSeven) (hBon : BonnesenRHull) (hC5 : C5aCaps)
    (hB42 : B42Pockets) (hRF : RattlersPerFace) (hIso : Isoperimetric)
    {ν : ℕ → ℕ} {A : ℕ → Finset R2d} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC12 hR7 (k5Outer_of_b42_R hBon hC5 hB42) hRF hIso hν hA hδ
theorem caseH_of_not_G3oLex_LC15_R (hR7 : RattlerFaceSeven) (hBon : BonnesenRHull) (hC5 : C5aCaps)
    (hB42 : B42Pockets) (hRF : RattlersPerFace) (hIso : Isoperimetric) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC12 hR7 (k5Outer_of_b42_R hBon hC5 hB42) hRF hIso hG
theorem capRattlers_card_le_sq_R (hBon : BonnesenRHull) {ε θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d, IsLexMinimalOptimum n A →
      (∀ v w : R2d, IsEdgeT A v w → dist v w ≤ ε * Metric.diam (A : Set R2d)) →
      ((capRattlers A).card : ℝ) ≤ (ε ^ 2 + θ) * (n : ℝ) := by
  have hε2 : ε ^ 2 < 1 := by nlinarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (min (θ / (44 + 4 * θ)) ((1 - ε ^ 2) / 40)) (ε / 2) := ⟨_, rfl⟩
  have h44 : (0 : ℝ) < 44 + 4 * θ := by linarith
  have hκ0 : 0 < κ := by
    rw [hκdef]
    exact lt_min (lt_min (div_pos hθ h44) (div_pos (by linarith) (by norm_num))) (by linarith)
  have hκ1 : κ ≤ θ / (44 + 4 * θ) := by
    rw [hκdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ (1 - ε ^ 2) / 40 := by
    rw [hκdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ ε / 2 := by
    rw [hκdef]
    exact min_le_right _ _
  have hκθ : κ * (44 + 4 * θ) ≤ θ := by
    calc κ * (44 + 4 * θ) ≤ θ / (44 + 4 * θ) * (44 + 4 * θ) := mul_le_mul_of_nonneg_right hκ1 h44.le
      _ = θ := div_mul_cancel₀ θ h44.ne'
  have hκε : 2 * κ ≤ ε := by linarith
  have hκ40 : 40 * κ ≤ 1 - ε ^ 2 := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max 2 ((2 / κ) ^ 4) := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by
    rw [hm]
    exact le_max_left _ _
  have hm4 : (2 / κ) ^ 4 ≤ m := by
    rw [hm]
    exact le_max_right _ _
  refine ⟨Nat.ceil (9 * m ^ 2) + 2, fun n hn A h hedge => ?_⟩
  have hopt : IsOptimal n A := h.1.1
  have hsep := hopt.sep
  have hcard : A.card = n := hopt.1
  have hD1 : 1 ≤ Metric.diam (A : Set R2d) := one_le_diam A hopt.2.1
  have hA : A.Nonempty := nonempty_of_diam_pos (by linarith)
  have hn9 : (A.card : ℝ) ≤ 9 * Metric.diam (A : Set R2d) ^ 2 := card_le_nine_diam_sq A hsep hD1
  rw [hcard] at hn9
  have hceil : 9 * m ^ 2 ≤ (n : ℝ) := by
    have h1 : 9 * m ^ 2 ≤ ((Nat.ceil (9 * m ^ 2) : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (9 * m ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 ((Nat.le_add_right _ 2).trans hn)
    linarith
  have hDm : m ≤ Metric.diam (A : Set R2d) := le_of_sq_le_sq' (by linarith) (by linarith)
  have hD2 : 2 ≤ Metric.diam (A : Set R2d) := hm2.trans hDm
  have hD4 : (2 / κ) ^ 4 ≤ Metric.diam (A : Set R2d) := hm4.trans hDm
  have hM := hopt.s0a_hull_bon_R hBon hD2
  obtain ⟨hρκ, hRκ, h3κ⟩ := rho_radius_le hD1 hκ0 hD4 (hullRadius_ge hA) hM
  have hρκ' : hullRho A ≤ κ * Metric.diam (A : Set R2d) := hρκ
  have hcnt := capRattlers_card_mul_le hsep hA hε0 hε1 hκ0 hκε hκ40 hedge hρκ' hRκ h3κ
  have hDU : Metric.diam (A : Set R2d) ≤
      Real.sqrt (2 * Real.sqrt 3 * (A.card : ℝ) / Real.pi) + 2 / Real.sqrt 3 := diamUpper n A hopt
  rw [hcard] at hDU
  have hs3 : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hn' := pi_mul_sq_le_of_diamUpper (Nat.cast_nonneg n) (by linarith) hDU
  exact caps_final_arith hcnt (by linarith) hn' h3κ hκ0 hκθ hε2.le hθ
theorem c5aCaps_of_bonnesen_R (hBon : BonnesenRHull) : C5aCaps := by
  intro ε hε0 hε1 θ hθ
  obtain ⟨N, hN⟩ := capRattlers_card_le_sq_R hBon hε0 hε1 hθ
  refine ⟨N, fun n hn A h hedge => ?_⟩
  have h1 := hN n hn A h hedge
  have hx : 0 < 1 - ε ^ 2 := by nlinarith
  have hsq0 : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.2 hx
  have hsq1 : Real.sqrt (1 - ε ^ 2) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by nlinarith [sq_nonneg ε]⟩
  have htan : ε ≤ Real.tan (Real.arcsin ε) := by
    rw [Real.tan_arcsin, le_div_iff₀ hsq0]
    have h2 := mul_le_mul_of_nonneg_left hsq1 hε0.le
    linarith
  have hmul : ε ^ 2 ≤ ε * Real.tan (Real.arcsin ε) := by
    have h2 := mul_le_mul_of_nonneg_left htan hε0.le
    have e : ε * ε = ε ^ 2 := by ring
    linarith
  calc ((capRattlers A).card : ℝ) ≤ (ε ^ 2 + θ) * (n : ℝ) := h1
    _ ≤ (ε * Real.tan (Real.arcsin ε) + θ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
theorem k5Outer_of_bonnesen_b42_R (hBon : BonnesenRHull) (hB42 : B42Pockets) : K5Outer :=
  k5Outer_of_b42_R hBon (c5aCaps_of_bonnesen_R hBon) hB42
theorem isCaseH_of_lexMin_seq_LC16_R (hR7 : RattlerFaceSeven) (hBon : BonnesenRHull) (hB42 : B42Pockets)
    {ν : ℕ → ℕ} {A : ℕ → Finset R2d} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC15_R hR7 hBon (c5aCaps_of_bonnesen_R hBon) hB42 rattlersPerFace
    (isoperimetric_of_bonnesen_R hBon) hν hA hδ
theorem caseH_of_not_G3oLex_LC16_R (hR7 : RattlerFaceSeven) (hBon : BonnesenRHull) (hB42 : B42Pockets)
    (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC15_R hR7 hBon (c5aCaps_of_bonnesen_R hBon) hB42 rattlersPerFace
    (isoperimetric_of_bonnesen_R hBon) hG
theorem isCaseH_of_lexMin_seq_LBon (hBon : BonnesenRHull) (hB42 : B42Pockets)
    {ν : ℕ → ℕ} {A : ℕ → Finset R2d} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC16_R rattlerFaceSeven hBon hB42 hν hA hδ
theorem caseH_of_not_G3oLex_LBon (hBon : BonnesenRHull) (hB42 : B42Pockets) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC16_R rattlerFaceSeven hBon hB42 hG
end Erdos99Lean
end

section -- E99Hoop.SecOne.Rhombi
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum IsNormalForm core
  diamPoints IsEdgeT primeEdges primeFaces leftFace IsLeftFace edgesT mem_edgesT unitPairs mem_unitPairs unitEdges diamEdges)
namespace E99Hoop.SecOne
theorem extreme_of_min {X : Finset R2d} {a c : R2d} (ha : a ∈ X)
    (hlt : ∀ x ∈ X, x ≠ a → (inner ℝ c a : ℝ) < inner ℝ c x) :
    a ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set R2d)) := by
  have hconv : Convex ℝ {z : R2d | z = a ∨ (inner ℝ c a : ℝ) < inner ℝ c z} := by
    intro x hx y hy s t hs ht hst
    have key : (inner ℝ c (s • x + t • y) : ℝ) = s * inner ℝ c x + t * inner ℝ c y := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e : s * (inner ℝ c a : ℝ) + t * inner ℝ c a = inner ℝ c a := by rw [← add_mul, hst, one_mul]
    have hx' : (inner ℝ c a : ℝ) ≤ inner ℝ c x := by rcases hx with rfl | hx; exacts [le_refl _, le_of_lt hx]
    have hy' : (inner ℝ c a : ℝ) ≤ inner ℝ c y := by rcases hy with rfl | hy; exacts [le_refl _, le_of_lt hy]
    rcases hx with hxe | hx
    · rcases hy with hye | hy
      · left
        rw [hxe, hye, ← add_smul, hst, one_smul]
      · rcases ht.eq_or_lt with h0 | h0
        · left
          rw [← h0, zero_smul, add_zero, show s = 1 by linarith, one_smul, hxe]
        · right
          rw [key]
          nlinarith [mul_lt_mul_of_pos_left hy h0, mul_le_mul_of_nonneg_left hx' hs]
    · rcases hs.eq_or_lt with h0 | h0
      · rcases hy with hye | hy
        · left
          rw [← h0, zero_smul, zero_add, show t = 1 by linarith, one_smul, hye]
        · right
          rw [← h0, zero_smul, zero_add, show t = 1 by linarith, one_smul]
          exact hy
      · right
        rw [key]
        nlinarith [mul_lt_mul_of_pos_left hx h0, mul_le_mul_of_nonneg_left hy' ht]
  have hsub : convexHull ℝ (X : Set R2d) ⊆ {z : R2d | z = a ∨ (inner ℝ c a : ℝ) < inner ℝ c z} := by
    refine convexHull_min (fun x hx => ?_) hconv
    by_cases h : x = a
    · exact Or.inl h
    · exact Or.inr (hlt x hx h)
  refine mem_extremePoints.2 ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 ha), fun x hx y hy hxy => ?_⟩
  obtain ⟨s, t, hs, ht, hst, he⟩ := hxy
  have key : (inner ℝ c a : ℝ) = s * inner ℝ c x + t * inner ℝ c y := by
    rw [← he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e : s * (inner ℝ c a : ℝ) + t * inner ℝ c a = inner ℝ c a := by rw [← add_mul, hst, one_mul]
  rcases hsub hx with h1 | h1 <;> rcases hsub hy with h2 | h2
  · exact ⟨h1, h2⟩
  · exfalso
    rw [h1] at key
    nlinarith [mul_lt_mul_of_pos_left h2 ht]
  · exfalso
    rw [h2] at key
    nlinarith [mul_lt_mul_of_pos_left h1 hs]
  · exfalso
    nlinarith [mul_lt_mul_of_pos_left h1 hs, mul_lt_mul_of_pos_left h2 ht]
theorem extreme_rhombus {X : Finset R2d} {a u w : R2d} (hX : X = {a, a + u, a + w, a + u + w}) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |(inner ℝ u w : ℝ)| < 1 / 2) : a ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set R2d)) := by
  have hi' := abs_lt.1 hi
  have huu : (inner ℝ u u : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hww : (inner ℝ w w : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hwu : (inner ℝ w u : ℝ) = inner ℝ u w := real_inner_comm _ _
  refine extreme_of_min (c := u + w) (by rw [hX]; simp) fun x hx hne => ?_
  rw [hX] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  all_goals
    simp only [inner_add_right, inner_add_left, huu, hww, hwu]
    linarith
theorem inConvexPosition_rhombus {X : Finset R2d} {a u w : R2d} (hX : X = {a, a + u, a + w, a + u + w}) (hu : ‖u‖ = 1)
    (hw : ‖w‖ = 1) (hi : |(inner ℝ u w : ℝ)| < 1 / 2) : InConvexPosition X := by
  intro x hx
  have hx' := hx
  rw [hX] at hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl
  · exact extreme_rhombus hX hu hw hi
  · refine extreme_rhombus (u := -u) (w := w) ?_ (by rwa [norm_neg]) hw (by rwa [inner_neg_left, abs_neg])
    rw [hX]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, add_neg_cancel_right]
    tauto
  · refine extreme_rhombus (u := u) (w := -w) ?_ hu (by rwa [norm_neg]) (by rwa [inner_neg_right, abs_neg])
    have e : a + w + u = a + u + w := by abel
    have e' : a + w + u + -w = a + u := by abel
    rw [hX, e', e, add_neg_cancel_right]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · refine extreme_rhombus (u := -u) (w := -w) ?_ (by rwa [norm_neg]) (by rwa [norm_neg])
      (by rwa [inner_neg_left, inner_neg_right, neg_neg])
    have e1 : a + u + w + -u = a + w := by abel
    have e2 : a + u + w + -w = a + u := by abel
    have e3 : a + w + -w = a := by abel
    rw [hX, e1, e2, e3]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
theorem not_isSide_diag {X : Finset R2d} (hX : InConvexPosition X) {p q r s : R2d} (hr : r ∈ X) (hs : s ∈ X)
    (hrp : r ≠ p) (hrq : r ≠ q) (he : p + q = r + s) : ¬ IsSide X p q := by
  intro h
  have h1 := det2_pos_of_isSide hX h hr hrp hrq
  have h2 := h.2.2.2 s hs
  have hs' : s = p + q - r := by rw [he]; abel
  rw [hs'] at h2
  unfold Erdos99.det2 at h1 h2
  simp only [PiLp.sub_apply, PiLp.add_apply] at h1 h2
  nlinarith
theorem rhombus_side_unit {X : Finset R2d} {a u w : R2d} (hX : X = {a, a + u, a + w, a + u + w}) (hu : ‖u‖ = 1)
    (hw : ‖w‖ = 1) (hi : |(inner ℝ u w : ℝ)| < 1 / 2) (h4 : X.card = 4) {p q : R2d} (h : IsSide X p q) : dist p q = 1 := by
  have hc := inConvexPosition_rhombus hX hu hw hi
  have h4' := h4
  rw [hX] at h4'
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := Erdos99.distinct_of_card_four h4'
  have ma : a ∈ X := by rw [hX]; simp
  have mb : a + u ∈ X := by rw [hX]; simp
  have mc : a + w ∈ X := by rw [hX]; simp
  have md : a + u + w ∈ X := by rw [hX]; simp
  have hp := h.1
  have hq := h.2.1
  rw [hX] at hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  have hne := h.2.2.1
  rcases hp with hp | hp | hp | hp <;> rcases hq with hq | hq | hq | hq
  · exact absurd (hp.trans hq.symm) hne
  · rw [hp, hq, dist_eq_norm, show a - (a + u) = -u by abel, norm_neg, hu]
  · rw [hp, hq, dist_eq_norm, show a - (a + w) = -w by abel, norm_neg, hw]
  · rw [hp, hq] at h
    exact absurd h (not_isSide_diag hc mb mc (Ne.symm n1) n5 (by abel))
  · rw [hp, hq, dist_eq_norm, show a + u - a = u by abel, hu]
  · exact absurd (hp.trans hq.symm) hne
  · rw [hp, hq] at h
    exact absurd h (not_isSide_diag hc ma md n1 n2 (by abel))
  · rw [hp, hq, dist_eq_norm, show a + u - (a + u + w) = -w by abel, norm_neg, hw]
  · rw [hp, hq, dist_eq_norm, show a + w - a = w by abel, hw]
  · rw [hp, hq] at h
    exact absurd h (not_isSide_diag hc ma md n2 n1 (by abel))
  · exact absurd (hp.trans hq.symm) hne
  · rw [hp, hq, dist_eq_norm, show a + w - (a + u + w) = -u by abel, norm_neg, hu]
  · rw [hp, hq] at h
    exact absurd h (not_isSide_diag hc mb mc n5 (Ne.symm n1) (by abel))
  · rw [hp, hq, dist_eq_norm, show a + u + w - (a + u) = w by abel, hw]
  · rw [hp, hq, dist_eq_norm, show a + u + w - (a + w) = u by abel, hu]
  · exact absurd (hp.trans hq.symm) hne
section Lex
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
include h
theorem isCell_of_mem_rhombi {R : Finset R2d} (hR : R ∈ Erdos99.rhombi (core A)) : IsCell A R := by
  have hS := lex_sepCore h
  have ht := lex_triCore h
  obtain ⟨a, u, w, hRe, hu, hw, hi⟩ := Erdos99.rhombus_rep hS ht hR
  have hRc : R ⊆ core A := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hR).1).1
  refine ⟨hRc, inConvexPosition_rhombus hRe hu hw hi, ?_⟩
  have hface : Erdos99.cInterior R ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) :=
    (Erdos99.rhombus_mem_rhombusFaces hS ht hR).1.1.1
  obtain ⟨y, hy⟩ := Erdos99Lean.face_nonempty hface
  have hin : Erdos99.cInterior R ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
    rw [cInterior_eq]
    exact interior_mono (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hRc)))
  have hoff : Erdos99.cInterior R ⊆ (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A))ᶜ := by
    intro z hz hzD
    have hzG := Erdos99Lean.face_subset_compl' hface hz
    unfold EstablishedExternalResults.drawing at hzD hzG
    rcases (Set.mem_union _ _ _).1 hzD with hD | hD
    · exact hzG (Set.mem_union_left _ hD)
    · rw [Set.mem_iUnion₂] at hD
      obtain ⟨e, he, hze⟩ := hD
      rcases (Erdos99Lean.mem_primeEdges A e).1 he with ⟨p, hp, q, hq, hpq, rfl⟩ | ⟨v, w, hs, rfl⟩
      · exact hzG (Set.mem_union_right _
          (Set.mem_iUnion₂.2 ⟨_, (Erdos99Lean.mk_mem_cUnitEdges (core A) p q).2 ⟨hp, hq, hpq⟩, hze⟩))
      · have hvm : ∀ x ∈ core A, Erdos99.toC x ∈ (Erdos99.cVerts (core A) : Set ℂ) := by
          intro x hx
          rw [coe_cVerts]
          exact ⟨x, hx, rfl⟩
        rw [EstablishedExternalResults.edgeSeg_mk, ← insert_endpoints_openSegment] at hze
        rcases Set.mem_insert_iff.1 hze with h1 | h1
        · rw [h1] at hzG
          exact hzG (Set.mem_union_left _ (hvm _ (Erdos99.mem_of_mem_hullVertices hs.1)))
        · rcases Set.mem_insert_iff.1 h1 with h2 | h2
          · rw [h2] at hzG
            exact hzG (Set.mem_union_left _ (hvm _ (Erdos99.mem_of_mem_hullVertices hs.2.1)))
          · exact Erdos99Lean.not_mem_openSegment_of_interior hs (hin hz) h2
  have hpre : IsPreconnected (Erdos99.cInterior R) := by
    rw [cInterior_eq]
    exact (convex_convexHull ℝ _).interior.isPreconnected
  have h1 : Erdos99.cInterior R ⊆
      connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A))ᶜ y :=
    hpre.subset_connectedComponentIn hy hoff
  have h2 : connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A))ᶜ y ⊆
      Erdos99.cInterior R := by
    conv_rhs => rw [Erdos99Lean.face_eq_component hface hy]
    exact connectedComponentIn_mono y (Set.compl_subset_compl.2 (Erdos99Lean.drawing_unit_subset_prime A))
  exact EstablishedExternalResults.mem_faces_iff.2 ⟨y, hoff hy, Set.Subset.antisymm h1 h2⟩
theorem mem_rhombi_iff {X : Finset R2d} : X ∈ Erdos99.rhombi (core A) ↔ X ∈ cells A ∧ wt X = 0 := by
  constructor
  · intro hX
    have hc := isCell_of_mem_rhombi h hX
    have h4 : X.card = 4 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hX).1).2
    refine ⟨mem_cells.2 hc, (wt_eq_zero_iff h hc).2 ⟨h4, ?_⟩⟩
    obtain ⟨a, u, w, hRe, hu, hw, hi⟩ := Erdos99.rhombus_rep (lex_sepCore h) (lex_triCore h) hX
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hs, hd⟩ := mem_addedSides.1 hp
    exact hd (rhombus_side_unit hRe hu hw hi h4 hs)
  · rintro ⟨hX, h0⟩
    have hc := mem_cells.1 hX
    obtain ⟨h4, hadd⟩ := (wt_eq_zero_iff h hc).1 h0
    have h3 := hc.three_le
    have hunit : ∀ a b, IsSide X a b → dist a b = 1 := by
      intro a b hs
      by_contra hd
      have : (a, b) ∈ addedSides X := mem_addedSides.2 ⟨hs, hd⟩
      rw [hadd] at this
      exact Finset.notMem_empty _ this
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
    have s1 := isSide_polySucc hc.2.1 h3 ha
    have s2 := isSide_polySucc hc.2.1 h3 s1.2.1
    have s3 := isSide_polySucc hc.2.1 h3 s2.2.1
    have s4 := isSide_polySucc hc.2.1 h3 s3.2.1
    have e4 := Erdos99Lean.iterate_card hc.2.1 h3 ha
    rw [h4] at e4
    have e4' : polySucc X (polySucc X (polySucc X (polySucc X a))) = a := e4
    rw [e4'] at s4
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hc.1, h4⟩, a, _, _, _, ?_, hunit _ _ s1, hunit _ _ s2,
      hunit _ _ s3, hunit _ _ s4⟩
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := Erdos99Lean.polySucc_cycle hc.2.1 h3 ha hx
      have hmod : ∀ j, (polySucc X)^[j] a ∈
          ({a, polySucc X a, polySucc X (polySucc X a), polySucc X (polySucc X (polySucc X a))} : Finset R2d) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
          rcases ih with e | e | e | e <;> rw [e]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl e4'
      rw [← hi]
      exact hmod i
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [ha, s1.2.1, s2.2.1, s3.2.1]
omit h in
noncomputable def excCells (A : Finset R2d) : Finset (Finset R2d) := (cells A).filter (fun X => wt X ≠ 0)
theorem rhombi_eq : Erdos99.rhombi (core A) = (cells A).filter (fun X => wt X = 0) := by
  ext X
  rw [mem_rhombi_iff h, Finset.mem_filter]
theorem sum_cells_split {M : Type*} [AddCommMonoid M] (f : Finset R2d → M) :
    ∑ X ∈ cells A, f X = ∑ X ∈ Erdos99.rhombi (core A), f X + ∑ X ∈ excCells A, f X := by
  rw [rhombi_eq h]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
theorem sum_wt_exc : ∑ X ∈ excCells A, wt X = ∑ X ∈ cells A, wt X := by
  rw [sum_cells_split h, Finset.sum_eq_zero (s := Erdos99.rhombi (core A)) (fun X hX => ((mem_rhombi_iff h).1 hX).2), zero_add]
theorem one_le_wt {X : Finset R2d} (hX : X ∈ excCells A) : 1 ≤ wt X := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hX
  have h3 := wt_nonneg h (mem_cells.1 h1)
  omega
variable (hn : 3 ≤ n)
include hn
theorem card_excCells_le : (excCells A).card ≤ (edgesT A).card := by
  have h1 : ((excCells A).card : ℤ) ≤ ∑ X ∈ excCells A, wt X := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    exact Finset.sum_le_sum fun X hX => one_le_wt h hX
  have h2 := (sum_wt_le h hn).2
  rw [← sum_wt_exc h] at h2
  exact_mod_cast h1.trans h2
theorem sum_card_excCells_le : ∑ X ∈ excCells A, X.card ≤ 5 * (edgesT A).card := by
  have h1 : (∑ X ∈ excCells A, (X.card : ℤ)) ≤ ∑ X ∈ excCells A, 5 * wt X := by
    refine Finset.sum_le_sum fun X hX => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hX
    exact card_le_five_wt h (mem_cells.1 h1) h2
  have h2 := (sum_wt_le h hn).2
  rw [← sum_wt_exc h] at h2
  rw [← Finset.mul_sum] at h1
  have h3 : (∑ X ∈ excCells A, (X.card : ℤ)) ≤ 5 * (edgesT A).card := by linarith
  exact_mod_cast h3
theorem card_core_le : (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1 := by
  have h1 : ((cells A).card : ℤ) + (core A).card = (unitEdges A).card + numAdded A + 1 := by
    have := card_cells h
    rw [card_primeEdges h hn] at this
    exact_mod_cast this
  have h2 := sum_wt h hn
  have h3 := (sum_wt_le h hn).2
  have h4 : ((cells A).card : ℤ) = (Erdos99.rhombi (core A)).card + (excCells A).card := by
    have := sum_cells_split h (fun _ => (1 : ℤ))
    simpa using this
  have h5 : ((excCells A).card : ℤ) ≤ (edgesT A).card := by exact_mod_cast card_excCells_le h hn
  have h6 : (0 : ℤ) ≤ numAdded A := Int.natCast_nonneg _
  have h7 : ((core A).card : ℤ) ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1 := by linarith
  exact_mod_cast h7
end Lex
end E99Hoop.SecOne
end

section -- Erdos99Lean.LBon2Core
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def BonnesenRSolid : Prop :=
  ∀ A : Finset R2d, (interior (convexHull ℝ (A : Set R2d))).Nonempty → BonnesenRAt (convexHull ℝ (A : Set R2d))
theorem abs_sub_half_le {a b : ℝ} (h1 : |a| ≤ |b|) (h2 : |a - b| ≤ |b|) : |a - b / 2| ≤ |b| / 2 := by
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb] at h1 h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [abs_of_nonpos hb] at h1 h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem affineSpan_ne_top_of_collinear {s : Set R2d} (hc : Collinear ℝ s) : affineSpan ℝ s ≠ ⊤ := by
  intro htop
  have h1 : Module.finrank ℝ (vectorSpan ℝ s) ≤ 1 := collinear_iff_finrank_le_one.1 hc
  have h2 : vectorSpan ℝ s = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  rw [h2, finrank_top, finrank_euclideanSpace_fin] at h1
  omega
theorem planeArea_hull_eq_zero_of_collinear {A : Finset R2d} (hc : Collinear ℝ (A : Set R2d)) :
    planeArea (convexHull ℝ (A : Set R2d)) = 0 := by
  have h1 := MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume (affineSpan ℝ (A : Set R2d))
    (affineSpan_ne_top_of_collinear hc)
  have h2 := MeasureTheory.measure_mono_null (convexHull_subset_affineSpan (𝕜 := ℝ) (A : Set R2d)) h1
  unfold planeArea
  rw [h2, ENNReal.toReal_zero]
theorem collinear_of_interior_empty {A : Finset R2d} (hA : A.Nonempty)
    (h : ¬ (interior (convexHull ℝ (A : Set R2d))).Nonempty) : Collinear ℝ (A : Set R2d) := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty (k := ℝ) (V := R2d) (P := R2d)
      (Finset.coe_nonempty.2 hA)] at h
  rw [collinear_iff_finrank_le_one]
  by_contra hc
  apply h
  apply Submodule.eq_top_of_finrank_eq
  have hle := Submodule.finrank_le (vectorSpan ℝ (A : Set R2d))
  rw [finrank_euclideanSpace_fin] at hle ⊢
  omega
theorem exists_ball_of_collinear {A : Finset R2d} {t w : R2d} (ht : t ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set R2d)) (hc : Collinear ℝ (A : Set R2d)) :
    ∃ c : R2d, convexHull ℝ (A : Set R2d) ⊆ Metric.closedBall c (Metric.diam (A : Set R2d) / 2) := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.2 ht)).1 hc
  obtain ⟨b, hb⟩ := hv w (Finset.mem_coe.2 hw)
  rw [vadd_eq_add] at hb
  have hbdd : Bornology.IsBounded (A : Set R2d) := A.finite_toSet.isBounded
  have hD : Metric.diam (A : Set R2d) = |b| * ‖v‖ := by
    rw [← htw, dist_eq_norm, hb, show t - (b • v + t) = -(b • v) by abel, norm_neg, norm_smul,
      Real.norm_eq_abs]
  refine ⟨t + (b / 2) • v, convexHull_min (fun x hx => ?_) (convex_closedBall _ _)⟩
  obtain ⟨a, ha⟩ := hv x hx
  rw [vadd_eq_add] at ha
  have hxt := Metric.dist_le_diam_of_mem hbdd hx (Finset.mem_coe.2 ht)
  have hxw := Metric.dist_le_diam_of_mem hbdd hx (Finset.mem_coe.2 hw)
  rw [dist_eq_norm, ha, show a • v + t - t = a • v by abel, norm_smul, Real.norm_eq_abs, hD] at hxt
  rw [dist_eq_norm, ha, hb, show a • v + t - (b • v + t) = (a - b) • v by rw [sub_smul]; abel,
    norm_smul, Real.norm_eq_abs, hD] at hxw
  rw [Metric.mem_closedBall, dist_eq_norm, ha,
    show a • v + t - (t + (b / 2) • v) = (a - b / 2) • v by rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, hD]
  rcases (norm_nonneg v).eq_or_lt with hn | hn
  · rw [← hn]
    simp
  · have h1 := le_of_mul_le_mul_right hxt hn
    have h2 := le_of_mul_le_mul_right hxw hn
    have h3 := mul_le_mul_of_nonneg_right (abs_sub_half_le h1 h2) hn.le
    linarith
theorem two_dist_le_convexPerimeter {K : Set R2d} (hK : Bornology.IsBounded K) {t w : R2d} (ht : t ∈ K)
    (hw : w ∈ K) : 2 * dist t w ≤ convexPerimeter K := by
  have hne : K.Nonempty := ⟨t, ht⟩
  rw [convexPerimeter_eq_integral_dirWidth hne hK]
  have hfun : (fun θ : ℝ => dirWidth K (Erdos99.unitVec θ)) =
      fun θ => supportFn K (Erdos99.unitVec θ) + supportFn K (-Erdos99.unitVec θ) :=
    funext fun θ => dirWidth_eq_supportFn_add hne hK _
  have hcont : Continuous (fun θ : ℝ => dirWidth K (Erdos99.unitVec θ)) := by
    rw [hfun]
    have h := continuous_supportFn hne hK
    exact (h.comp continuous_unitVec).add (h.comp continuous_unitVec.neg)
  have hle : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      |(t - w) 0 * Real.cos θ + (t - w) 1 * Real.sin θ| ≤ dirWidth K (Erdos99.unitVec θ) := by
    intro θ _
    rw [← Erdos99.inner_unitVec, abs_le]
    refine ⟨?_, inner_le_dirWidth hK ht hw _⟩
    have h := inner_le_dirWidth hK hw ht (Erdos99.unitVec θ)
    rw [show w - t = -(t - w) by abel, inner_neg_left] at h
    linarith
  have hc : Continuous fun θ : ℝ => |(t - w) 0 * Real.cos θ + (t - w) 1 * Real.sin θ| := by fun_prop
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.pi_pos.le
    (hc.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _) hle
  rw [Erdos99.integral_abs_lin, ← Erdos99.norm_sq_coord, Real.sqrt_sq (norm_nonneg _)] at hint
  rw [dist_eq_norm]
  exact hint
theorem bonnesenRAt_hull_of_collinear {A : Finset R2d} (hA : A.Nonempty) (hc : Collinear ℝ (A : Set R2d)) :
    BonnesenRAt (convexHull ℝ (A : Set R2d)) := by
  obtain ⟨hK, -, hne, -, hsub, -⟩ := hull_facts hA
  obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hA
  obtain ⟨c, hcb⟩ := exists_ball_of_collinear ht hw htw hc
  have hR1 : encRadius (convexHull ℝ (A : Set R2d)) ≤ Metric.diam (A : Set R2d) / 2 := encRadius_le hne hcb
  have hR0 : Metric.diam (A : Set R2d) / 2 ≤ encRadius (convexHull ℝ (A : Set R2d)) := hullRadius_ge hA
  have hper := two_dist_le_convexPerimeter hK.isBounded (hsub (Finset.mem_coe.2 ht)) (hsub (Finset.mem_coe.2 hw))
  rw [htw] at hper
  have hD : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
  have hpi := Real.pi_le_four
  unfold BonnesenRAt
  rw [planeArea_hull_eq_zero_of_collinear hc, le_antisymm hR1 hR0]
  nlinarith [mul_le_mul_of_nonneg_right hper hD,
    mul_le_mul_of_nonneg_right hpi (sq_nonneg (Metric.diam (A : Set R2d)))]
theorem bonnesenRAt_hull_of_interior_empty {A : Finset R2d} (hA : A.Nonempty)
    (h : ¬ (interior (convexHull ℝ (A : Set R2d))).Nonempty) : BonnesenRAt (convexHull ℝ (A : Set R2d)) :=
  bonnesenRAt_hull_of_collinear hA (collinear_of_interior_empty hA h)
theorem bonnesenRAt_hull_pair (a b : R2d) :
    BonnesenRAt (convexHull ℝ (({a, b} : Finset R2d) : Set R2d)) := by
  apply bonnesenRAt_hull_of_collinear (Finset.insert_nonempty _ _)
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact collinear_pair (k := ℝ) a b
theorem bonnesenRHull_of_solid (h : BonnesenRSolid) : BonnesenRHull := by
  intro A hA
  by_cases hi : (interior (convexHull ℝ (A : Set R2d))).Nonempty
  · exact h A hi
  · exact bonnesenRAt_hull_of_interior_empty hA hi
theorem bonnesenRHull_iff_solid : BonnesenRHull ↔ BonnesenRSolid :=
  ⟨fun h A hi => h A (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 (hi.mono interior_subset))),
    bonnesenRHull_of_solid⟩
theorem caseH_of_not_G3oLex_LBon2 (hS : BonnesenRSolid) (hB42 : B42Pockets) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LBon (bonnesenRHull_of_solid hS) hB42 hG
theorem bonnesenRAt_pair_instance : BonnesenRAt (convexHull ℝ ((LC4Ex.pair : Finset R2d) : Set R2d)) :=
  bonnesenRAt_hull_pair (LC4Ex.pt (-1) 0) (LC4Ex.pt 1 0)
end Erdos99Lean
end

section -- E99Hoop.SecOne.Slack
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT unitPairs
  mem_unitPairs unitEdges diamEdges edgesWithin edgesLeaving edgesMeeting)
namespace E99Hoop.SecOne
noncomputable def slack₁ (A : Finset R2d) : ℤ := ((edgesT A).card : ℤ) - (diamEdges A).card
noncomputable def slack₂ (A : Finset R2d) : ℤ := ((unitEdges A).card : ℤ) + (diamEdges A).card - (2 * (core A).card - 2)
section Lex
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
include h
theorem slack₁_nonneg : 0 ≤ slack₁ A := by
  have h3 : ((diamEdges A).card : ℤ) ≤ (edgesT A).card := by exact_mod_cast h.card_diamEdges_le_card_edgesT
  unfold slack₁
  linarith
theorem slack₂_nonneg : 0 ≤ slack₂ A := by
  have h2 : 2 * ((core A).card : ℤ) ≤ (unitEdges A).card + (diamEdges A).card + 2 := by exact_mod_cast h.rowCount_all
  unfold slack₂
  linarith
variable (hn : 3 ≤ n)
include hn
theorem sum_wt_eq : ∑ X ∈ cells A, wt X = (edgesT A).card - 2 * (slack₁ A + slack₂ A) := by
  rw [sum_wt h hn]
  unfold slack₁ slack₂
  ring
theorem card_unit_sides_add_le :
    ((edgesT A).filter (fun p => dist p.1 p.2 = 1)).card + (edgesMeeting A (core A \ diamPoints A)).card ≤
      (unitEdges A).card := by
  have hinj : Set.InjOn (fun p : R2d × R2d => s(p.1, p.2)) (edgesT A : Set (R2d × R2d)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    have hp' := mem_edgesT.1 (Finset.mem_coe.1 hp)
    have hq' := mem_edgesT.1 (Finset.mem_coe.1 hq)
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      simp only at h1 h2 hp' hq'
      rw [h1, h2] at hp'
      exact edgeT_asymm h hn hq' hp'
  rw [← Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  have hdisj : Disjoint (((edgesT A).filter (fun p => dist p.1 p.2 = 1)).image (fun p : R2d × R2d => s(p.1, p.2)))
      (edgesMeeting A (core A \ diamPoints A)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
    have hp' := mem_edgesT.1 (Finset.mem_filter.1 hp).1
    rcases ((Erdos99Lean.mk_mem_edgesMeeting A _ a b).1 he').2 with h1 | h1
    · exact (Finset.mem_sdiff.1 h1).2 hp'.1
    · exact (Finset.mem_sdiff.1 h1).2 hp'.2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_le_card (Finset.union_subset ?_ (Finset.filter_subset _ _))
  intro e he
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
  have hp' := mem_edgesT.1 h1
  exact (Erdos99Lean.mk_mem_unitEdges A a b).2 ⟨Erdos99Lean.diamPoints_subset A hp'.1, Erdos99Lean.diamPoints_subset A hp'.2.1, h2⟩
theorem three_le_added_add_slack (hin : (core A \ diamPoints A).Nonempty) :
    3 ≤ (numAdded A : ℤ) + slack₁ A + slack₂ A := by
  have h1 := h.1.sub_patch_count (core A \ diamPoints A) hin Finset.sdiff_subset (fun p hp => (Finset.mem_sdiff.1 hp).2)
  rw [← Erdos99Lean.card_edgesMeeting] at h1
  have h2 := card_unit_sides_add_le h hn
  have h3 : (core A \ diamPoints A).card + (edgesT A).card = (core A).card := by
    rw [Erdos99Lean.IsLexMinimalOptimum.card_edgesT_eq_card_diamPoints h]
    exact Finset.card_sdiff_add_card_eq_card (fun x hx => lex_diam_core h hx)
  have h4 := Finset.card_filter_add_card_filter_not (s := edgesT A) (fun p => dist p.1 p.2 = 1)
  have h5 : ((edgesT A).filter (fun p => dist p.1 p.2 ≠ 1)).card = numAdded A := rfl
  unfold slack₁ slack₂
  simp only [ne_eq] at h5
  omega
end Lex
end E99Hoop.SecOne
end

section -- E99Hoop.SecOne.StripSum
open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum core
  diamPoints IsEdgeT edgesT mem_edgesT)
namespace E99Hoop.SecOne
noncomputable def rhombDarts (X : Finset R2d) : Finset (R2d × R2d) := (X ×ˢ X).filter (fun p => ∃ q, LeftStep X p q)
noncomputable def strips (A : Finset R2d) : Finset (R2d × R2d) := (core A ×ˢ core A).filter (IsStrip (core A))
theorem mem_rhombDarts {X : Finset R2d} {p : R2d × R2d} : p ∈ rhombDarts X ↔ ∃ q, LeftStep X p q := by
  unfold rhombDarts
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨leftStep_mem_product h.choose_spec, h⟩⟩
theorem mem_strips {A : Finset R2d} {p : R2d × R2d} : p ∈ strips A ↔ IsStrip (core A) p := by
  unfold strips
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.mem, h⟩⟩
theorem mem_rhombi_of_leftStep {X : Finset R2d} {p q : R2d × R2d} (h : LeftStep X p q) :
    ({p.1, p.2, q.2, q.1} : Finset R2d) ∈ Erdos99.rhombi X := h.1
theorem isSide_of_leftStep {X : Finset R2d} {p q : R2d × R2d} (h : LeftStep X p q) :
    IsSide ({p.1, p.2, q.2, q.1} : Finset R2d) p.1 p.2 := by
  obtain ⟨-, h1, -, -, -, hpar, hdet⟩ := h
  refine ⟨by simp, by simp, ?_, fun c hc => ?_⟩
  · intro he
    rw [he, dist_self] at h1
    exact zero_ne_one h1
  · have e2 : q.2 - p.1 = (q.1 - p.1) + (p.2 - p.1) := by rw [← hpar]; abel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    unfold Erdos99.det2 at hdet ⊢
    rcases hc with rfl | rfl | rfl | rfl
    · simp
    · simp only [PiLp.sub_apply]
      linarith
    · rw [e2]
      simp only [PiLp.sub_apply, PiLp.add_apply] at hdet ⊢
      linarith
    · exact hdet.le
section Lex
variable {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
include h
theorem exists_leftStep_of_side {R : Finset R2d} (hR : R ∈ Erdos99.rhombi (core A)) {a b : R2d} (hs : IsSide R a b) :
    ∃ q, LeftStep (core A) (a, b) q := by
  have hc := isCell_of_mem_rhombi h hR
  have h4 : R.card = 4 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hR).1).2
  have h3 := hc.three_le
  have h0 := ((wt_eq_zero_iff h hc).1 ((mem_rhombi_iff h).1 hR).2).2
  have hunit : ∀ a b, IsSide R a b → dist a b = 1 := by
    intro a b hs
    by_contra hd
    have : (a, b) ∈ addedSides R := mem_addedSides.2 ⟨hs, hd⟩
    rw [h0] at this
    exact Finset.notMem_empty _ this
  have s2 := isSide_polySucc hc.2.1 h3 hs.2.1
  have s3 := isSide_polySucc hc.2.1 h3 s2.2.1
  have s4 := isSide_polySucc hc.2.1 h3 s3.2.1
  have e4 := Erdos99Lean.iterate_card hc.2.1 h3 hs.2.1
  rw [h4] at e4
  have e4' : polySucc R (polySucc R (polySucc R (polySucc R b))) = b := e4
  have ha : polySucc R (polySucc R (polySucc R b)) = a := by
    have s5 := isSide_polySucc hc.2.1 h3 s4.2.1
    rw [e4'] at s5
    exact s5.pred_unique hc.2.1 hs
  rw [ha] at s4
  replace s3 := s4
  set c := polySucc R b with hcdef
  set d := polySucc R c with hddef
  have hac : a ≠ c := by
    intro he
    rw [← he] at s2
    exact Erdos99Lean.not_isSide_both hc.2.1 h3 hs s2
  have hbd : b ≠ d := by
    intro he
    rw [← he] at s3
    exact Erdos99Lean.not_isSide_both hc.2.1 h3 hs s3
  have hpar := Erdos99.rhombus_parallelogram hac hbd (hunit _ _ hs) (hunit _ _ s2) (hunit _ _ (isSide_polySucc hc.2.1 h3 s2.2.1))
    (hunit _ _ s3)
  have hRe : ({a, b, c, d} : Finset R2d) = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hs.1, hs.2.1, s2.2.1, s3.1]
    · rw [h4]
      have n1 := hs.2.2.1
      have n2 := s2.2.2.1
      have n3 : c ≠ d := (isSide_polySucc hc.2.1 h3 s2.2.1).2.2.1
      have n4 := s3.2.2.1
      rw [Finset.card_insert_of_notMem (by simp [n1, hac, Ne.symm n4]), Finset.card_insert_of_notMem (by simp [n2, hbd]),
        Finset.card_pair n3]
  refine ⟨(d, c), by simpa only [hRe] using hR, hunit _ _ hs, hunit _ _ s2,
    hunit _ _ (isSide_polySucc hc.2.1 h3 s2.2.1), hunit _ _ s3, ?_, ?_⟩
  · show c - d = b - a
    rw [sub_eq_sub_iff_add_eq_add, add_comm c a, hpar]
  · exact det2_pos_of_isSide hc.2.1 hs s3.1 s3.2.2.1 (Ne.symm hbd)
theorem sum_rhombi_sides {M : Type*} [AddCommMonoid M] (f : R2d × R2d → M) :
    ∑ R ∈ Erdos99.rhombi (core A), ∑ p ∈ ccwSides R, f p = ∑ p ∈ rhombDarts (core A), f p := by
  have hU : (Erdos99.rhombi (core A)).biUnion ccwSides = rhombDarts (core A) := by
    ext p
    rw [Finset.mem_biUnion, mem_rhombDarts]
    constructor
    · rintro ⟨R, hR, hp⟩
      exact exists_leftStep_of_side h hR (mem_ccwSides.1 hp)
    · rintro ⟨q, hq⟩
      exact ⟨_, hq.1, mem_ccwSides.2 (isSide_of_leftStep hq)⟩
  rw [← hU, Finset.sum_biUnion]
  intro X hX Y hY hXY
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp hp'
  exact hXY (IsCell.eq_of_side h (isCell_of_mem_rhombi h hX) (isCell_of_mem_rhombi h hY) (mem_ccwSides.1 hp)
    (mem_ccwSides.1 hp'))
theorem sum_rhombDarts_step {M : Type*} [AddCommMonoid M] (f : R2d × R2d → M) :
    ∑ p ∈ rhombDarts (core A), f (revDart (stepL (core A) p)) = ∑ p ∈ rhombDarts (core A), f p := by
  have hS := lex_sepCore h
  have ht := lex_triCore h
  have hrev : ∀ p ∈ rhombDarts (core A), LeftStep (core A) (revDart (stepL (core A) p)) (revDart p) :=
    fun p hp => (stepL_spec (mem_rhombDarts.1 hp)).rev
  refine Finset.sum_bij (fun p _ => revDart (stepL (core A) p)) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_rhombDarts.2 ⟨_, hrev p hp⟩
  · intro p hp q hq he
    have h1 := hrev p hp
    have h2 := hrev q hq
    have he' : revDart (stepL (core A) p) = revDart (stepL (core A) q) := he
    rw [he'] at h1
    have h3 := LeftStep.unique hS ht h1 h2
    exact Prod.ext (congrArg Prod.snd h3) (congrArg Prod.fst h3)
  · intro q hq
    have h1 := hrev q hq
    have h2 : revDart (stepL (core A) q) ∈ rhombDarts (core A) := mem_rhombDarts.2 ⟨_, h1⟩
    refine ⟨_, h2, ?_⟩
    have h3 := stepL_spec (mem_rhombDarts.1 h2)
    rw [LeftStep.unique hS ht h3 h1]
    rfl
  · intro p _
    rfl
theorem sum_sub_step {M : Type*} [AddCommGroup M] (f : R2d × R2d → M) :
    ∑ p ∈ rhombDarts (core A), (f p - f (stepL (core A) p)) =
      ∑ p ∈ strips A, (f p - f (hopEnd (core A) p)) := by
  have hS := lex_sepCore h
  have ht := lex_triCore h
  set D := rhombDarts (core A) with hD
  set D' := D.image (stepL (core A)) with hD'
  have hinj : Set.InjOn (stepL (core A)) (D : Set (R2d × R2d)) := by
    intro p hp q hq he
    have h1 := stepL_spec (mem_rhombDarts.1 (Finset.mem_coe.1 hp))
    have h2 := stepL_spec (mem_rhombDarts.1 (Finset.mem_coe.1 hq))
    rw [he] at h1
    exact LeftStep.unique_pred hS ht h1 h2
  have h1 : ∑ p ∈ D, f (stepL (core A) p) = ∑ p ∈ D', f p := (Finset.sum_image hinj).symm
  have hstart : D \ D' = strips A := by
    ext p
    rw [Finset.mem_sdiff, mem_strips, hD, mem_rhombDarts, hD', Finset.mem_image]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨?_, h2⟩
      rintro ⟨q, hq⟩
      exact h3 ⟨q, mem_rhombDarts.2 ⟨p, hq⟩, LeftStep.unique hS ht (stepL_spec ⟨p, hq⟩) hq⟩
    · rintro ⟨h2, h3⟩
      refine ⟨h3, ?_⟩
      rintro ⟨q, hq, he⟩
      exact h2 ⟨q, he ▸ stepL_spec (mem_rhombDarts.1 hq)⟩
  have hend : D' \ D = (strips A).image (hopEnd (core A)) := by
    ext p
    have hm : p ∈ D' ↔ ∃ q ∈ D, stepL (core A) q = p := Finset.mem_image
    rw [Finset.mem_sdiff, hm, hD, mem_rhombDarts, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, he⟩, h3⟩
      have hstep := stepL_spec (mem_rhombDarts.1 hq)
      rw [he] at hstep
      have hs : IsStrip (core A) (revDart p) := by
        refine ⟨?_, _, hstep.rev⟩
        rintro ⟨r, hr⟩
        exact h3 ⟨_, hr.rev⟩
      refine ⟨revDart (hopEnd (core A) (revDart p)), mem_strips.2 (hs.rev), ?_⟩
      rw [hs.hopEnd_rev hS ht, revDart_revDart]
    · rintro ⟨q, hq, rfl⟩
      have hs := mem_strips.1 hq
      have hm := hs.one_le_hopLen
      have h4 : LeftStep (core A) (dart (core A) q (hopLen (core A) q - 1)) (dart (core A) q (hopLen (core A) q - 1 + 1)) :=
        leftStep_dart (by omega)
      rw [show hopLen (core A) q - 1 + 1 = hopLen (core A) q by omega, hs.dart_hopLen] at h4
      refine ⟨⟨_, mem_rhombDarts.2 ⟨_, h4⟩, LeftStep.unique hS ht (stepL_spec ⟨_, h4⟩) h4⟩, ?_⟩
      have h5 := hs.not_leftStep_last
      rwa [hs.dart_hopLen] at h5
  have hinj' : Set.InjOn (hopEnd (core A)) (strips A : Set (R2d × R2d)) := by
    intro p hp q hq he
    have hp' := mem_strips.1 (Finset.mem_coe.1 hp)
    have hq' := mem_strips.1 (Finset.mem_coe.1 hq)
    exact hopEnd_injOn hS ht hp'.mem hq'.mem hp'.1 hq'.1 he
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, ← Finset.sum_image (f := f) hinj', ← hend, ← hstart,
    Finset.sum_sdiff_sub_sum_sdiff]
theorem two_mul_sum_rhombDarts (f : R2d × R2d → ℝ) (hf : ∀ p, f (revDart p) = -f p) :
    2 * ∑ p ∈ rhombDarts (core A), f p = ∑ p ∈ strips A, (f p - f (hopEnd (core A) p)) := by
  rw [← sum_sub_step h, Finset.sum_sub_distrib]
  have h1 := sum_rhombDarts_step h f
  rw [Finset.sum_congr rfl (fun p _ => hf (stepL (core A) p)), Finset.sum_neg_distrib] at h1
  linarith
variable (hn : 3 ≤ n)
include hn
theorem sum_edgesT_eq (f : R2d × R2d → ℝ) (hf : ∀ p, f (revDart p) = -f p) :
    ∑ p ∈ edgesT A, f p = ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, f p +
      1 / 2 * ∑ p ∈ strips A, (f p - f (hopEnd (core A) p)) := by
  rw [← sum_cells_odd h hn f hf, sum_cells_split h, sum_rhombi_sides h, ← two_mul_sum_rhombDarts h f hf]
  ring
theorem side_exc_of_not_leftStep {a b : R2d} (ha : a ∈ core A) (hb : b ∈ core A) (hd : dist a b = 1)
    (hno : ¬ ∃ q, LeftStep (core A) (a, b) q) : IsEdgeT A b a ∨ ∃ X ∈ excCells A, IsSide X a b := by
  by_cases hba : IsEdgeT A b a
  · exact Or.inl hba
  · right
    have hp : (a, b) ∈ innerDarts A := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, Or.inl hd, hba⟩
    obtain ⟨X, ⟨hX, hs⟩, -⟩ := exists_unique_cell h hn hp
    refine ⟨X, Finset.mem_filter.2 ⟨hX, fun h0 => hno ?_⟩, hs⟩
    exact exists_leftStep_of_side h ((mem_rhombi_iff h).2 ⟨hX, h0⟩) hs
theorem strip_start_cases {p : R2d × R2d} (hp : IsStrip (core A) p) :
    IsEdgeT A p.1 p.2 ∨ ∃ X ∈ excCells A, IsSide X p.2 p.1 := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp.mem
  obtain ⟨q, hq⟩ := hp.2
  refine side_exc_of_not_leftStep h hn h2 h1 (by rw [dist_comm]; exact hq.2.1) ?_
  rintro ⟨r, hr⟩
  exact hp.1 ⟨_, hr.rev⟩
theorem strip_end_cases {p : R2d × R2d} (hp : IsStrip (core A) p) :
    IsEdgeT A (hopEnd (core A) p).2 (hopEnd (core A) p).1 ∨
      ∃ X ∈ excCells A, IsSide X (hopEnd (core A) p).1 (hopEnd (core A) p).2 :=
  strip_start_cases h hn hp.rev
theorem card_strips_le : (strips A).card ≤ 6 * (edgesT A).card := by
  have hsub : (strips A).image revDart ⊆ (edgesT A).image revDart ∪ (excCells A).biUnion ccwSides := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rcases strip_start_cases h hn (mem_strips.1 hq) with h1 | ⟨X, hX, hs⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨q, mem_edgesT.2 h1, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨X, hX, mem_ccwSides.2 hs⟩)
  have hrev : Function.Injective revDart := fun p q hpq => by
    have := congrArg revDart hpq
    simpa using this
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hrev] at h1
  have h2 := Finset.card_union_le ((edgesT A).image revDart) ((excCells A).biUnion ccwSides)
  rw [Finset.card_image_of_injective _ hrev] at h2
  have h3 : ((excCells A).biUnion ccwSides).card ≤ ∑ X ∈ excCells A, X.card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun X hX => ?_)
    have hc := mem_cells.1 (Finset.mem_filter.1 hX).1
    exact (card_ccwSides hc.2.1 hc.three_le).le
  have h4 := sum_card_excCells_le h hn
  omega
end Lex
end E99Hoop.SecOne
end

section -- Erdos99Lean.LBon3Core
open scoped EuclideanGeometry
open scoped Classical
open scoped Pointwise
namespace Erdos99Lean
theorem isBounded_vadd {K : Set R2d} (hK : Bornology.IsBounded K) (d : R2d) : Bornology.IsBounded (d +ᵥ K) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : R2d)).1 hK
  refine (Metric.isBounded_closedBall (x := d) (r := r)).subset ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
  have h1 := Metric.mem_closedBall.1 (hr hx)
  rw [dist_zero_right] at h1
  rw [Metric.mem_closedBall, vadd_eq_add, dist_eq_norm, add_sub_cancel_left]
  exact h1
theorem planeArea_vadd (d : R2d) (K : Set R2d) : planeArea (d +ᵥ K) = planeArea K := by
  unfold planeArea
  rw [MeasureTheory.measure_vadd]
theorem supportFn_vadd {K : Set R2d} (hne : K.Nonempty) (hK : Bornology.IsBounded K) (d u : R2d) :
    supportFn (d +ᵥ K) u = supportFn K u + inner ℝ d u := by
  have hne' : (d +ᵥ K).Nonempty := hne.vadd_set
  have hK' : Bornology.IsBounded (d +ᵥ K) := isBounded_vadd hK d
  apply le_antisymm
  · apply supportFn_le hne'
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
    rw [vadd_eq_add, inner_add_left]
    have h1 := inner_le_supportFn hK hx u
    linarith
  · have h2 : supportFn K u ≤ supportFn (d +ᵥ K) u - inner ℝ d u := by
      apply supportFn_le hne
      intro x hx
      have h3 := inner_le_supportFn hK' (Set.vadd_mem_vadd_set (a := d) hx) u
      rw [vadd_eq_add, inner_add_left] at h3
      linarith
    linarith
theorem convexPerimeter_vadd {K : Set R2d} (hne : K.Nonempty) (hK : Bornology.IsBounded K) (d : R2d) :
    convexPerimeter (d +ᵥ K) = convexPerimeter K := by
  unfold convexPerimeter
  have e : ∀ θ : ℝ, supportFn (d +ᵥ K) (Erdos99.unitVec θ) =
      supportFn K (Erdos99.unitVec θ) + (d 0 * Real.cos θ + d 1 * Real.sin θ) := by
    intro θ
    rw [supportFn_vadd hne hK, Erdos99.inner_unitVec]
  simp only [e]
  have hi0 : IntervalIntegrable (fun θ : ℝ => supportFn K (Erdos99.unitVec θ)) MeasureTheory.volume 0
      (2 * Real.pi) :=
    ((continuous_supportFn hne hK).comp continuous_unitVec).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun θ : ℝ => d 0 * Real.cos θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => d 1 * Real.sin θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi0 (hi1.add hi2), intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos, integral_sin]
  simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_zero, Real.cos_two_pi]
  ring
theorem encRadius_vadd (K : Set R2d) (d : R2d) : encRadius (d +ᵥ K) = encRadius K := by
  unfold encRadius
  congr 1
  ext r
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨-d + c, fun x hx => ?_⟩
    have h1 := Metric.mem_closedBall.1 (hc (Set.vadd_mem_vadd_set (a := d) hx))
    rw [vadd_eq_add] at h1
    rw [Metric.mem_closedBall]
    have e : dist x (-d + c) = dist (d + x) c := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    rw [e]
    exact h1
  · rintro ⟨c, hc⟩
    refine ⟨d + c, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
    have h1 := Metric.mem_closedBall.1 (hc hx)
    rw [Metric.mem_closedBall, vadd_eq_add, dist_add_left]
    exact h1
theorem bonnesenRAt_vadd {K : Set R2d} (hne : K.Nonempty) (hK : Bornology.IsBounded K) (d : R2d) :
    BonnesenRAt (d +ᵥ K) ↔ BonnesenRAt K := by
  unfold BonnesenRAt
  rw [planeArea_vadd, convexPerimeter_vadd hne hK, encRadius_vadd]
def BonnesenRCentred : Prop :=
  ∀ A : Finset R2d, (interior (convexHull ℝ (A : Set R2d))).Nonempty →
    convexHull ℝ (A : Set R2d) ⊆ Metric.closedBall 0 (encRadius (convexHull ℝ (A : Set R2d))) →
    BonnesenRAt (convexHull ℝ (A : Set R2d))
theorem coe_image_vadd (A : Finset R2d) (d : R2d) :
    ((A.image (fun x => d +ᵥ x) : Finset R2d) : Set R2d) = d +ᵥ (A : Set R2d) := by
  rw [Finset.coe_image]
  rfl
theorem bonnesenRSolid_of_centred (h : BonnesenRCentred) : BonnesenRSolid := by
  intro A hA
  have hAne : A.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    subst h0
    simp at hA
  have hKc : IsCompact (convexHull ℝ (A : Set R2d)) :=
    A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hKne : (convexHull ℝ (A : Set R2d)).Nonempty := (Finset.coe_nonempty.2 hAne).convexHull
  set K := convexHull ℝ (A : Set R2d) with hKdef
  set d : R2d := -encCentre K with hd
  have hK' : convexHull ℝ ((A.image (fun x => d +ᵥ x) : Finset R2d) : Set R2d) = d +ᵥ K := by
    rw [coe_image_vadd, convexHull_vadd]
  have h1 := h (A.image (fun x => d +ᵥ x)) (by rw [hK', interior_vadd]; exact hA.vadd_set)
  have h2 : convexHull ℝ ((A.image (fun x => d +ᵥ x) : Finset R2d) : Set R2d) ⊆
      Metric.closedBall 0 (encRadius (convexHull ℝ ((A.image (fun x => d +ᵥ x) : Finset R2d) : Set R2d))) := by
    rw [hK', encRadius_vadd]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
    have h3 := Metric.mem_closedBall.1 (encCentre_spec hKc hKne hx)
    rw [dist_eq_norm] at h3
    rw [Metric.mem_closedBall, dist_zero_right, vadd_eq_add]
    have e : d + x = x - encCentre K := by
      rw [hd]
      abel
    rw [e]
    exact h3
  have h4 := h1 h2
  rw [hK'] at h4
  exact (bonnesenRAt_vadd hKne hKc.isBounded d).1 h4
end Erdos99Lean
end

section -- Erdos99Lean.LBon3Wirt
namespace Erdos99Lean
theorem hasDerivAt_cotScaled (μ m x : ℝ) (hx : Real.sin (μ * x - m) ≠ 0) :
    HasDerivAt (fun y => μ * (Real.cos (μ * y - m) / Real.sin (μ * y - m)))
      (-(μ ^ 2 + (μ * (Real.cos (μ * x - m) / Real.sin (μ * x - m))) ^ 2)) x := by
  have h1 : HasDerivAt (fun y => μ * y - m) (μ * 1) x := ((hasDerivAt_id x).const_mul μ).sub_const m
  have hc : HasDerivAt (fun y => Real.cos (μ * y - m)) (-Real.sin (μ * x - m) * (μ * 1)) x := h1.cos
  have hs : HasDerivAt (fun y => Real.sin (μ * y - m)) (Real.cos (μ * x - m) * (μ * 1)) x := h1.sin
  have h := (hc.div hs hx).const_mul μ
  refine h.congr_deriv ?_
  have e : Real.sin (μ * x - m) ^ 2 / Real.sin (μ * x - m) ^ 2 = 1 := div_self (pow_ne_zero 2 hx)
  linear_combination (-μ ^ 2) * e
theorem wirtinger_scaled {g g' : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hπ : μ * (b - a) < Real.pi)
    {s : Set ℝ} (hs : s.Countable) (hc : ContinuousOn g (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b \ s, HasDerivAt g (g' x) x)
    (hi1 : IntervalIntegrable g' MeasureTheory.volume a b)
    (hi2 : IntervalIntegrable (fun x => g' x ^ 2) MeasureTheory.volume a b)
    (ha : g a = 0) (hb : g b = 0) :
    μ ^ 2 * ∫ x in a..b, g x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
  set m : ℝ := μ * ((a + b) / 2) - Real.pi / 2 with hmdef
  have hsin : ∀ x ∈ Set.Icc a b, 0 < Real.sin (μ * x - m) := by
    intro x hx
    have h1 : μ * a ≤ μ * x := mul_le_mul_of_nonneg_left hx.1 hμ.le
    have h2 : μ * x ≤ μ * b := mul_le_mul_of_nonneg_left hx.2 hμ.le
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hmdef]
      nlinarith
    · rw [hmdef]
      nlinarith
  set k : ℝ → ℝ := fun y => μ * (Real.cos (μ * y - m) / Real.sin (μ * y - m)) with hkdef
  have hcont : Continuous (fun y : ℝ => μ * y - m) := (continuous_const.mul continuous_id).sub continuous_const
  have hkc : ContinuousOn k (Set.Icc a b) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div
    · exact (Real.continuous_cos.comp hcont).continuousOn
    · exact (Real.continuous_sin.comp hcont).continuousOn
    · intro x hx
      exact (hsin x hx).ne'
  set F' : ℝ → ℝ := fun x => 2 * g x * g' x * k x - g x ^ 2 * (μ ^ 2 + k x ^ 2) with hF'
  have hFd : ∀ x ∈ Set.Ioo a b \ s, HasDerivAt (fun y => g y * g y * k y) (F' x) x := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx.1
    have hg := hd x hx
    have hk : HasDerivAt k (-(μ ^ 2 + k x ^ 2)) x := hasDerivAt_cotScaled μ m x (hsin x hxI).ne'
    have h := (hg.mul hg).mul hk
    have e : (g' x * g x + g x * g' x) * k x + (g * g) x * -(μ ^ 2 + k x ^ 2) = F' x := by
      show _ = 2 * g x * g' x * k x - g x ^ 2 * (μ ^ 2 + k x ^ 2)
      rw [Pi.mul_apply]
      ring
    exact h.congr_deriv e
  have hFc : ContinuousOn (fun y => g y * g y * k y) (Set.Icc a b) := (hc.mul hc).mul hkc
  have hgk_c : ContinuousOn (fun x => 2 * g x * k x) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuousOn_const.mul hc).mul hkc
  have hF'i : IntervalIntegrable F' MeasureTheory.volume a b := by
    have h1 : IntervalIntegrable (fun x => g' x * (2 * g x * k x)) MeasureTheory.volume a b :=
      hi1.mul_continuousOn hgk_c
    have h2 : IntervalIntegrable (fun x => g x ^ 2 * (μ ^ 2 + k x ^ 2)) MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      exact (hc.pow 2).mul (continuousOn_const.add (hkc.pow 2))
    have h3 := h1.sub h2
    convert h3 using 1
    funext x
    show 2 * g x * g' x * k x - g x ^ 2 * (μ ^ 2 + k x ^ 2) = _
    ring
  have hFTC := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun y => g y * g y * k y) F' hab hs
    hFc hFd hF'i
  simp only [ha, hb, zero_mul, sub_self] at hFTC
  have hg2i : IntervalIntegrable (fun x => μ ^ 2 * g x ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul (hc.pow 2)
  have hD : IntervalIntegrable (fun x => g' x ^ 2 - μ ^ 2 * g x ^ 2) MeasureTheory.volume a b := hi2.sub hg2i
  have hsplit : ∫ x in a..b, (g' x ^ 2 - μ ^ 2 * g x ^ 2) =
      (∫ x in a..b, ((g' x ^ 2 - μ ^ 2 * g x ^ 2) - F' x)) + ∫ x in a..b, F' x := by
    rw [← intervalIntegral.integral_add (hD.sub hF'i) hF'i]
    congr 1
    funext x
    ring
  have hnn : 0 ≤ ∫ x in a..b, ((g' x ^ 2 - μ ^ 2 * g x ^ 2) - F' x) := by
    apply intervalIntegral.integral_nonneg hab
    intro x _
    have e : (g' x ^ 2 - μ ^ 2 * g x ^ 2) - F' x = (g' x - g x * k x) ^ 2 := by
      show (g' x ^ 2 - μ ^ 2 * g x ^ 2) - (2 * g x * g' x * k x - g x ^ 2 * (μ ^ 2 + k x ^ 2)) = _
      ring
    rw [e]
    exact sq_nonneg _
  rw [intervalIntegral.integral_sub hi2 hg2i, intervalIntegral.integral_const_mul] at hsplit
  linarith
theorem wirtinger_zero_ends {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hπ : b - a ≤ Real.pi)
    {s : Set ℝ} (hs : s.Countable) (hc : ContinuousOn g (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b \ s, HasDerivAt g (g' x) x)
    (hi1 : IntervalIntegrable g' MeasureTheory.volume a b)
    (hi2 : IntervalIntegrable (fun x => g' x ^ 2) MeasureTheory.volume a b)
    (ha : g a = 0) (hb : g b = 0) :
    ∫ x in a..b, g x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
  have hJ : 0 ≤ ∫ x in a..b, g' x ^ 2 := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have key : ∀ μ : ℝ, 0 < μ → μ < 1 → μ ^ 2 * ∫ x in a..b, g x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
    intro μ hμ0 hμ1
    have h1 : μ * (b - a) ≤ μ * Real.pi := mul_le_mul_of_nonneg_left hπ hμ0.le
    have h2 : μ * Real.pi < Real.pi := mul_lt_of_lt_one_left Real.pi_pos hμ1
    exact wirtinger_scaled hab hμ0 (by linarith) hs hc hd hi1 hi2 ha hb
  by_contra hlt
  push_neg at hlt
  set I := ∫ x in a..b, g x ^ 2 with hI
  set J := ∫ x in a..b, g' x ^ 2 with hJdef
  have hIpos : 0 < I := lt_of_le_of_lt hJ hlt
  set t := J / I with ht
  have htI : J = t * I := by rw [ht, div_mul_cancel₀ J hIpos.ne']
  have ht0 : 0 ≤ t := div_nonneg hJ hIpos.le
  have ht1 : t < 1 := (div_lt_one hIpos).2 hlt
  have hμ := key ((1 + t) / 2) (by linarith) (by linarith)
  have hsq : 0 < (1 - t) ^ 2 := pow_pos (by linarith) 2
  have hlt2 : t < ((1 + t) / 2) ^ 2 := by nlinarith
  have hlt3 : t * I < ((1 + t) / 2) ^ 2 * I := mul_lt_mul_of_pos_right hlt2 hIpos
  linarith
end Erdos99Lean
end

section -- Erdos99Lean.LBon3Chain
namespace Erdos99Lean
open Classical in
theorem wirtinger_chain {g g' : ℝ → ℝ} {s : Set ℝ} (hs : s.Countable) (hc : Continuous g)
    (hd : ∀ x ∉ s, HasDerivAt g (g' x) x) (Z : Finset ℝ) (hZ : ∀ z ∈ Z, g z = 0) :
    ∀ (n : ℕ) (a b : ℝ), (Z.filter (fun z => a < z ∧ z < b)).card = n → a ≤ b →
      IntervalIntegrable g' MeasureTheory.volume a b →
      IntervalIntegrable (fun x => g' x ^ 2) MeasureTheory.volume a b →
      g a = 0 → g b = 0 →
      (∀ x, a ≤ x → x + Real.pi ≤ b → ∃ z ∈ Z, x ≤ z ∧ z ≤ x + Real.pi) →
      ∫ x in a..b, g x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih a b hn hab hi1 hi2 ha hb hgap
  by_cases hπ : b - a ≤ Real.pi
  · exact wirtinger_zero_ends hab hπ hs hc.continuousOn (fun x hx => hd x hx.2) hi1 hi2 ha hb
  push_neg at hπ
  set Z' := Z.filter (fun z => a < z ∧ z < b) with hZ'
  have hne : Z'.Nonempty := by
    obtain ⟨z, hz, h1, h2⟩ := hgap (a + (b - a - Real.pi) / 2) (by linarith) (by linarith)
    exact ⟨z, Finset.mem_filter.2 ⟨hz, by linarith, by linarith⟩⟩
  set z := Z'.min' hne with hzdef
  have hzZ' : z ∈ Z' := Finset.min'_mem _ _
  obtain ⟨hzZ, hza, hzb⟩ := Finset.mem_filter.1 hzZ'
  have hzπ : z ≤ a + Real.pi := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨w, hw, h1, h2⟩ := hgap (a + (z - a - Real.pi) / 2) (by linarith) (by linarith)
    have hwZ' : w ∈ Z' := Finset.mem_filter.2 ⟨hw, by linarith, by linarith⟩
    have := Finset.min'_le Z' w hwZ'
    linarith
  have hsub1 : Set.uIcc a z ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hza.le]
    exact Set.Icc_subset_Icc le_rfl hzb.le
  have hsub2 : Set.uIcc z b ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hzb.le]
    exact Set.Icc_subset_Icc hza.le le_rfl
  have hleft := wirtinger_zero_ends hza.le (by linarith) hs hc.continuousOn (fun x hx => hd x hx.2)
    (hi1.mono_set hsub1) (hi2.mono_set hsub1) ha (hZ z hzZ)
  have hcard : (Z.filter (fun w => z < w ∧ w < b)).card < n := by
    rw [← hn]
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨hwZ, h1, h2⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨hwZ, by linarith, h2⟩
    · intro hsub
      have h := Finset.mem_filter.1 (hsub hzZ')
      exact lt_irrefl z h.2.1
  have hright := ih _ hcard z b rfl hzb.le (hi1.mono_set hsub2) (hi2.mono_set hsub2) (hZ z hzZ) hb
    (fun x hx1 hx2 => hgap x (by linarith) hx2)
  have hg2 : ∀ p q : ℝ, IntervalIntegrable (fun x => g x ^ 2) MeasureTheory.volume p q :=
    fun p q => (hc.pow 2).intervalIntegrable p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg2 a z) (hg2 z b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi2.mono_set hsub1) (hi2.mono_set hsub2)]
  linarith
end Erdos99Lean
end

section -- Erdos99Lean.LBon3Contact
open scoped EuclideanGeometry
namespace Erdos99Lean
open Filter Topology
theorem encRadius_le_of_finset {A : Finset R2d} (hA : A.Nonempty) {c : R2d} {r : ℝ}
    (h : ∀ a ∈ A, dist a c ≤ r) : encRadius (convexHull ℝ (A : Set R2d)) ≤ r := by
  refine encRadius_le ?_ ?_ (c := c)
  · obtain ⟨a, ha⟩ := hA
    exact ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 ha)⟩
  · refine convexHull_min ?_ (convex_closedBall c r)
    intro a ha
    exact Metric.mem_closedBall.2 (h a (Finset.mem_coe.1 ha))
theorem exists_contact {A : Finset R2d} (hA : A.Nonempty) {R : ℝ} (hR : ∀ a ∈ A, ‖a‖ ≤ R)
    (hmin : ∀ (c : R2d) (r : ℝ), (∀ a ∈ A, dist a c ≤ r) → R ≤ r) (u : R2d) :
    ∃ p ∈ A, ‖p‖ = R ∧ 0 ≤ inner ℝ p u := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨a0, ha0⟩ := hA
  have hR0 : 0 ≤ R := (norm_nonneg a0).trans (hR a0 ha0)
  have hev : ∀ a ∈ A, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖a + ε • u‖ < R := by
    intro a ha
    rcases (hR a ha).lt_or_eq with hlt | heq
    · have hc : Continuous fun ε : ℝ => ‖a + ε • u‖ :=
        (continuous_const.add (continuous_id.smul continuous_const)).norm
      have ht := hc.tendsto 0
      simp only [zero_smul, add_zero] at ht
      exact nhdsWithin_le_nhds (ht.eventually_lt_const hlt)
    · have hneg := hcon a ha heq
      set δ := -2 * inner ℝ a u / (‖u‖ ^ 2 + 1) with hδ
      have hδpos : 0 < δ := by
        rw [hδ]
        apply div_pos (by linarith) (by positivity)
      have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ :=
        nhdsWithin_le_nhds ((continuous_id.tendsto (0 : ℝ)).eventually_lt_const hδpos)
      filter_upwards [hlt, self_mem_nhdsWithin] with ε hεδ hε0
      have hε0' : 0 < ε := hε0
      have hsq : ‖a + ε • u‖ ^ 2 = R ^ 2 + ε * (2 * inner ℝ a u + ε * ‖u‖ ^ 2) := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε0', heq]
        ring
      have hkey : ε * ‖u‖ ^ 2 < -2 * inner ℝ a u := by
        have h1 : δ * (‖u‖ ^ 2 + 1) = -2 * inner ℝ a u := by
          rw [hδ]
          field_simp
        have h2 : ε * ‖u‖ ^ 2 ≤ δ * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hεδ.le (by positivity)
        nlinarith
      have hlt2 : ‖a + ε • u‖ ^ 2 < R ^ 2 := by
        rw [hsq]
        nlinarith
      by_contra hge
      push_neg at hge
      nlinarith [norm_nonneg (a + ε • u)]
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ‖a + ε • u‖ < R :=
    (Filter.eventually_all_finset A).2 hev
  obtain ⟨ε, hε⟩ := hall.exists
  obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup' ⟨a0, ha0⟩ (fun a => ‖a + ε • u‖)
  have hle := hmin (-(ε • u)) (‖b + ε • u‖) (by
    intro a ha
    rw [dist_eq_norm, sub_neg_eq_add, ← hbeq]
    exact Finset.le_sup' (fun a => ‖a + ε • u‖) ha)
  have := hε b hb
  linarith
end Erdos99Lean
end

section -- Erdos99Lean.LBon3Angle
open scoped EuclideanGeometry
namespace Erdos99Lean
open Real
noncomputable def angleOf (p : R2d) : ℝ := Complex.arg ⟨p 0, p 1⟩
noncomputable def contactAngles (A : Finset R2d) (R : ℝ) : Finset ℝ :=
  ((A.filter (fun p => ‖p‖ = R)) ×ˢ Finset.Icc (-3 : ℤ) 3).image
    (fun q => angleOf q.1 + 2 * π * (q.2 : ℝ))
theorem inner_angleOf {p : R2d} (hp : p ≠ 0) (θ : ℝ) :
    inner ℝ p (Erdos99.unitVec θ) = ‖p‖ * Real.cos (θ - angleOf p) := by
  set z : ℂ := ⟨p 0, p 1⟩ with hzdef
  have h1 : ‖z‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [Complex.sq_norm, hzdef, Complex.normSq_mk, Erdos99.norm_sq_coord]
    ring
  have hnorm : ‖z‖ = ‖p‖ := by
    nlinarith [norm_nonneg z, norm_nonneg p, sq_nonneg (‖z‖ - ‖p‖)]
  have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hz : z ≠ 0 := by
    intro h
    apply hpn
    rw [← hnorm, h, norm_zero]
  have hc : Real.cos (angleOf p) = p 0 / ‖p‖ := by
    rw [angleOf, ← hzdef, Complex.cos_arg hz, hnorm]
  have hs : Real.sin (angleOf p) = p 1 / ‖p‖ := by
    rw [angleOf, ← hzdef, Complex.sin_arg, hnorm]
  rw [Erdos99.inner_unitVec, Real.cos_sub, hc, hs]
  field_simp
theorem exists_shift_mem_Icc {x φ : ℝ} (hc : 0 ≤ Real.cos (x + π / 2 - φ)) (hx : |x - φ| ≤ 4 * π) :
    ∃ k : ℤ, k ∈ Finset.Icc (-3 : ℤ) 3 ∧ x ≤ φ + 2 * π * k ∧ φ + 2 * π * k ≤ x + π := by
  have hpi := Real.pi_pos
  set t := x + π / 2 - φ with ht
  set y := (t + π) / (2 * π) with hy
  set k := ⌊y⌋ with hk
  have hy2 : y * (2 * π) = t + π := div_mul_cancel₀ _ (by positivity)
  have hk1 : (k : ℝ) ≤ y := Int.floor_le y
  have hk2 : y < (k : ℝ) + 1 := Int.lt_floor_add_one y
  have hA : 2 * π * k ≤ t + π := by nlinarith
  have hB : t + π < 2 * π * k + 2 * π := by nlinarith
  set s := t - (k : ℝ) * (2 * π) with hs
  have hcs : Real.cos s = Real.cos t := Real.cos_sub_int_mul_two_pi t k
  have hs1 : -(π / 2) ≤ s := by
    by_contra hlt
    push_neg at hlt
    have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -s) (by linarith) (by linarith)
    rw [Real.cos_neg, hcs] at this
    linarith
  have hs2 : s ≤ π / 2 := by
    by_contra hlt
    push_neg at hlt
    have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := s) (by linarith) (by linarith)
    rw [hcs] at this
    linarith
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  refine ⟨k, ?_, by linarith, by linarith⟩
  have hk3 : (k : ℝ) < 3 := by nlinarith
  have hk4 : (-3 : ℝ) < k := by nlinarith
  have h3 : k < 3 := by exact_mod_cast hk3
  have h4 : -3 < k := by exact_mod_cast hk4
  exact Finset.mem_Icc.2 ⟨h4.le, h3.le⟩
theorem supportFn_contactAngle {A : Finset R2d} {R : ℝ} (hRpos : 0 < R)
    (hK : convexHull ℝ (A : Set R2d) ⊆ Metric.closedBall 0 R) {z : ℝ} (hz : z ∈ contactAngles A R) :
    supportFn (convexHull ℝ (A : Set R2d)) (Erdos99.unitVec z) = R := by
  obtain ⟨⟨p, k⟩, hq, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨hpk1, -⟩ := Finset.mem_product.1 hq
  obtain ⟨hpA, hpR⟩ := Finset.mem_filter.1 hpk1
  have hpK : p ∈ convexHull ℝ (A : Set R2d) := subset_convexHull ℝ _ (Finset.mem_coe.2 hpA)
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hpR
    linarith
  apply le_antisymm
  · apply supportFn_le ⟨p, hpK⟩
    intro w hw
    have hw' := mem_closedBall_zero_iff.1 (hK hw)
    have := real_inner_le_norm w (Erdos99.unitVec (angleOf p + 2 * π * (k : ℝ)))
    rw [Erdos99.norm_unitVec, mul_one] at this
    linarith
  · have hb : Bornology.IsBounded (convexHull ℝ (A : Set R2d)) :=
      Metric.isBounded_closedBall.subset hK
    have h1 := inner_le_supportFn hb hpK (Erdos99.unitVec (angleOf p + 2 * π * (k : ℝ)))
    rw [inner_angleOf hp0, hpR,
      show angleOf p + 2 * π * (k : ℝ) - angleOf p = (k : ℝ) * (2 * π) by ring,
      Real.cos_int_mul_two_pi, mul_one] at h1
    exact h1
theorem contactAngles_gap {A : Finset R2d} (hA : A.Nonempty) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ a ∈ A, ‖a‖ ≤ R) (hmin : ∀ (c : R2d) (r : ℝ), (∀ a ∈ A, dist a c ≤ r) → R ≤ r)
    {φ₀ : ℝ} (hφ : |φ₀| ≤ π) :
    ∀ x, φ₀ ≤ x → x + π ≤ φ₀ + 2 * π → ∃ z ∈ contactAngles A R, x ≤ z ∧ z ≤ x + π := by
  intro x hx1 hx2
  obtain ⟨p, hpA, hpR, hin⟩ := exists_contact hA hR hmin (Erdos99.unitVec (x + π / 2))
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hpR
    linarith
  rw [inner_angleOf hp0, hpR] at hin
  have hcos : 0 ≤ Real.cos (x + π / 2 - angleOf p) := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have ha1 := Complex.neg_pi_lt_arg (⟨p 0, p 1⟩ : ℂ)
  have ha2 := Complex.arg_le_pi (⟨p 0, p 1⟩ : ℂ)
  obtain ⟨hφ1, hφ2⟩ := abs_le.1 hφ
  have hxφ : |x - angleOf p| ≤ 4 * π := by
    rw [angleOf]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨k, hk, hk1, hk2⟩ := exists_shift_mem_Icc hcos hxφ
  refine ⟨angleOf p + 2 * π * k, ?_, hk1, hk2⟩
  exact Finset.mem_image.2 ⟨(p, k), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hpA, hpR⟩, hk⟩, rfl⟩
end Erdos99Lean
end

section -- Erdos99Lean.LBon3Supp
open scoped EuclideanGeometry
namespace Erdos99Lean
open Real Filter Topology MeasureTheory
noncomputable def hullSupp (A : Finset R2d) (θ : ℝ) : ℝ :=
  supportFn (convexHull ℝ (A : Set R2d)) (Erdos99.unitVec θ)
def tieSet (A : Finset R2d) : Set ℝ :=
  {θ | ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ inner ℝ (a - b) (Erdos99.unitVec θ) = 0}
theorem supportFn_hull_eq_sup' {A : Finset R2d} (hA : A.Nonempty) (u : R2d) :
    supportFn (convexHull ℝ (A : Set R2d)) u = A.sup' hA (fun a => inner ℝ a u) := by
  apply le_antisymm
  · have ⟨a, ha⟩ := hA
    apply supportFn_le ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 ha)⟩
    have hlin : IsLinearMap ℝ (fun x : R2d => inner ℝ x u) :=
      ⟨fun x y => inner_add_left x y u, fun c x => real_inner_smul_left x u c⟩
    have hsub : convexHull ℝ (A : Set R2d) ⊆ {w | inner ℝ w u ≤ A.sup' hA (fun a => inner ℝ a u)} :=
      convexHull_min (fun b hb => Finset.le_sup' (fun a => inner ℝ a u) (Finset.mem_coe.1 hb))
        (convex_halfSpace_le hlin _)
    exact fun x hx => hsub hx
  · obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup' hA (fun a => inner ℝ a u)
    rw [hbeq]
    exact inner_le_supportFn (isBounded_convexHull.2 A.finite_toSet.isBounded)
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) u
theorem tieSet_countable (A : Finset R2d) : (tieSet A).Countable := by
  have hsub : tieSet A ⊆ ⋃ d ∈ (((A ×ˢ A).image (fun p : R2d × R2d => p.1 - p.2) : Finset R2d) : Set R2d),
      Set.range (fun k : ℤ => angleOf d + (2 * (k : ℝ) + 1) * π / 2) := by
    rintro θ ⟨a, ha, b, hb, hab, h0⟩
    have hd : a - b ≠ 0 := sub_ne_zero.2 hab
    rw [inner_angleOf hd] at h0
    have hc : Real.cos (θ - angleOf (a - b)) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (norm_ne_zero_iff.2 hd)
      · exact h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
    simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨a - b, Finset.mem_coe.2 (Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩), k,
      by linarith⟩
  exact Set.Countable.mono hsub ((Finset.countable_toSet _).biUnion fun d _ => Set.countable_range _)
theorem hasDerivAt_hullSupp {A : Finset R2d} (hA : A.Nonempty) {θ : ℝ} (hθ : θ ∉ tieSet A) :
    ∃ a ∈ A, HasDerivAt (hullSupp A) (inner ℝ a (Erdos99.unitVec (θ + π / 2))) θ := by
  obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup' hA (fun b => inner ℝ b (Erdos99.unitVec θ))
  refine ⟨a, ha, ?_⟩
  have hev : ∀ b ∈ A, ∀ᶠ y in 𝓝 θ, inner ℝ b (Erdos99.unitVec y) ≤ inner ℝ a (Erdos99.unitVec y) := by
    intro b hb
    by_cases hba : b = a
    · subst hba
      exact Filter.Eventually.of_forall fun y => le_rfl
    · have hle : inner ℝ b (Erdos99.unitVec θ) ≤ inner ℝ a (Erdos99.unitVec θ) := by
        rw [← haeq]
        exact Finset.le_sup' (fun b => inner ℝ b (Erdos99.unitVec θ)) hb
      have hne : inner ℝ b (Erdos99.unitVec θ) ≠ inner ℝ a (Erdos99.unitVec θ) := by
        intro heq
        apply hθ
        refine ⟨a, ha, b, hb, Ne.symm hba, ?_⟩
        rw [inner_sub_left, heq, sub_self]
      have hpos : 0 < inner ℝ a (Erdos99.unitVec θ) - inner ℝ b (Erdos99.unitVec θ) :=
        sub_pos.2 (lt_of_le_of_ne hle hne)
      have hc : Continuous fun y => inner ℝ a (Erdos99.unitVec y) - inner ℝ b (Erdos99.unitVec y) :=
        (continuous_const.inner continuous_unitVec).sub (continuous_const.inner continuous_unitVec)
      filter_upwards [(hc.tendsto θ).eventually (lt_mem_nhds hpos)] with y hy
      linarith
  have hall := (Filter.eventually_all_finset A).2 hev
  have heq : (fun y => inner ℝ a (Erdos99.unitVec y)) =ᶠ[𝓝 θ] hullSupp A := by
    filter_upwards [hall] with y hy
    rw [hullSupp, supportFn_hull_eq_sup' hA]
    exact le_antisymm (Finset.le_sup' (fun b => inner ℝ b (Erdos99.unitVec y)) ha)
      (Finset.sup'_le hA _ hy)
  have hd : HasDerivAt (fun y => inner ℝ a (Erdos99.unitVec y))
      (a 0 * -Real.sin θ + a 1 * Real.cos θ) θ := by
    have h1 := ((Real.hasDerivAt_cos θ).const_mul (a 0)).add ((Real.hasDerivAt_sin θ).const_mul (a 1))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Erdos99.inner_unitVec, Pi.add_apply]
  have hval : a 0 * -Real.sin θ + a 1 * Real.cos θ = inner ℝ a (Erdos99.unitVec (θ + π / 2)) := by
    rw [Erdos99.inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [← hval]
  exact hd.congr_of_eventuallyEq heq.symm
theorem abs_deriv_hullSupp_le {A : Finset R2d} (hA : A.Nonempty) {θ : ℝ} (hθ : θ ∉ tieSet A) :
    |deriv (hullSupp A) θ| ≤ A.sup' hA (fun a => ‖a‖) := by
  obtain ⟨a, ha, hd⟩ := hasDerivAt_hullSupp hA hθ
  rw [hd.deriv]
  have h1 := abs_real_inner_le_norm a (Erdos99.unitVec (θ + π / 2))
  rw [Erdos99.norm_unitVec, mul_one] at h1
  exact h1.trans (Finset.le_sup' (fun a => ‖a‖) ha)
theorem intervalIntegrable_deriv_hullSupp {A : Finset R2d} (hA : A.Nonempty) (p q : ℝ) :
    IntervalIntegrable (deriv (hullSupp A)) volume p q ∧
      IntervalIntegrable (fun θ => deriv (hullSupp A) θ ^ 2) volume p q := by
  set B := A.sup' hA (fun a => ‖a‖)
  have hae : ∀ᵐ θ ∂volume, |deriv (hullSupp A) θ| ≤ B := by
    filter_upwards [(tieSet_countable A).ae_notMem volume] with θ hθ
    exact abs_deriv_hullSupp_le hA hθ
  have hm : Measurable (deriv (hullSupp A)) := measurable_deriv _
  have hae1 : ∀ᵐ θ ∂volume, ‖deriv (hullSupp A) θ‖ ≤ B := by
    filter_upwards [hae] with θ hθ
    rwa [Real.norm_eq_abs]
  have hae2 : ∀ᵐ θ ∂volume, ‖deriv (hullSupp A) θ ^ 2‖ ≤ B ^ 2 := by
    filter_upwards [hae] with θ hθ
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (ae_restrict_of_ae hae1)
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (ae_restrict_of_ae hae1)
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne (hm.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_ae hae2)
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne (hm.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_ae hae2)
end Erdos99Lean
end

section -- Erdos99Lean.LBon3Main
open scoped EuclideanGeometry
namespace Erdos99Lean
open Real Filter Topology MeasureTheory
def SupportAreaBound : Prop :=
  ∀ A : Finset R2d, (interior (convexHull ℝ (A : Set R2d))).Nonempty →
    planeArea (convexHull ℝ (A : Set R2d)) ≤
      (1 / 2) * ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2)
theorem hullSupp_periodic (A : Finset R2d) : Function.Periodic (hullSupp A) (2 * π) := by
  intro θ
  simp only [hullSupp, Erdos99.unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
theorem deriv_hullSupp_periodic (A : Finset R2d) : Function.Periodic (deriv (hullSupp A)) (2 * π) := by
  intro θ
  rw [← deriv_comp_add_const]
  exact congrFun (congrArg deriv (funext (hullSupp_periodic A))) θ
theorem bonnesenRCentred_of_supportArea (hS : SupportAreaBound) : BonnesenRCentred := by
  intro A hint hball
  set K := convexHull ℝ (A : Set R2d) with hK
  set R := encRadius K with hRdef
  have hpi := Real.pi_pos
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    obtain ⟨x, hx⟩ := hint
    simp [hK] at hx
  have hR : ∀ a ∈ A, ‖a‖ ≤ R := fun a ha =>
    mem_closedBall_zero_iff.1 (hball (subset_convexHull ℝ _ (Finset.mem_coe.2 ha)))
  have hmin : ∀ (c : R2d) (r : ℝ), (∀ a ∈ A, dist a c ≤ r) → R ≤ r :=
    fun c r h => encRadius_le_of_finset hAne h
  have hRpos : 0 < R := by
    by_contra hle
    push_neg at hle
    have hsub : K ⊆ {(0 : R2d)} := by
      intro x hx
      have := Metric.closedBall_subset_closedBall hle (hball hx)
      rwa [Metric.closedBall_zero] at this
    obtain ⟨x, hx⟩ := hint
    have := interior_mono hsub hx
    rw [interior_singleton] at this
    exact this
  obtain ⟨p0, hp0A, hp0R, -⟩ := exists_contact hAne hR hmin 0
  set φ0 := angleOf p0 with hφ0
  have hφ : |φ0| ≤ π := by
    have h1 := Complex.neg_pi_lt_arg (⟨p0 0, p0 1⟩ : ℂ)
    have h2 := Complex.arg_le_pi (⟨p0 0, p0 1⟩ : ℂ)
    rw [hφ0, angleOf]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmem0 : φ0 ∈ contactAngles A R :=
    Finset.mem_image.2 ⟨(p0, 0), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hp0A, hp0R⟩,
      Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩, by simp [hφ0]⟩
  have hmem1 : φ0 + 2 * π ∈ contactAngles A R :=
    Finset.mem_image.2 ⟨(p0, 1), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hp0A, hp0R⟩,
      Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩, by simp [hφ0]⟩
  have hbdd : Bornology.IsBounded K := Metric.isBounded_closedBall.subset hball
  have hKne : K.Nonempty := ⟨p0, subset_convexHull ℝ _ (Finset.mem_coe.2 hp0A)⟩
  have hcont : Continuous (hullSupp A) :=
    (continuous_supportFn hKne hbdd).comp continuous_unitVec
  have hZ : ∀ z ∈ contactAngles A R, R - hullSupp A z = 0 := by
    intro z hz
    rw [hullSupp, supportFn_contactAngle hRpos hball hz, sub_self]
  have hd : ∀ x ∉ tieSet A, HasDerivAt (fun θ => R - hullSupp A θ) (-deriv (hullSupp A) x) x := by
    intro x hx
    obtain ⟨a, -, h⟩ := hasDerivAt_hullSupp hAne hx
    exact h.differentiableAt.hasDerivAt.const_sub R
  obtain ⟨hi1, hi2⟩ := intervalIntegrable_deriv_hullSupp hAne φ0 (φ0 + 2 * π)
  have hsq : (fun x => (-deriv (hullSupp A) x) ^ 2) = fun x => deriv (hullSupp A) x ^ 2 :=
    funext fun x => neg_sq _
  have hgc : Continuous fun θ => R - hullSupp A θ := continuous_const.sub hcont
  have hchain := wirtinger_chain (g := fun θ => R - hullSupp A θ) (tieSet_countable A) hgc hd
    (contactAngles A R) hZ _ φ0 (φ0 + 2 * π) rfl (by linarith) hi1.neg (by rw [hsq]; exact hi2)
    (hZ φ0 hmem0) (hZ _ hmem1) (contactAngles_gap hAne hRpos hR hmin hφ)
  have hper1 : Function.Periodic (fun θ => (R - hullSupp A θ) ^ 2) (2 * π) := by
    intro θ
    simp only [hullSupp_periodic A θ]
  have hper2 : Function.Periodic (fun θ => (-deriv (hullSupp A) θ) ^ 2) (2 * π) := by
    intro θ
    simp only [deriv_hullSupp_periodic A θ]
  rw [hper1.intervalIntegral_add_eq φ0 0, hper2.intervalIntegral_add_eq φ0 0, zero_add, hsq] at hchain
  have hh1 : IntervalIntegrable (hullSupp A) volume 0 (2 * π) := hcont.intervalIntegrable _ _
  have hh2 : IntervalIntegrable (fun θ => hullSupp A θ ^ 2) volume 0 (2 * π) :=
    (hcont.pow 2).intervalIntegrable _ _
  have hd2 := (intervalIntegrable_deriv_hullSupp hAne 0 (2 * π)).2
  have hexp : ∫ θ in (0 : ℝ)..(2 * π), (R - hullSupp A θ) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * π), hullSupp A θ ^ 2) - 2 * R * (∫ θ in (0 : ℝ)..(2 * π), hullSupp A θ) +
        2 * π * R ^ 2 := by
    have hfun : (fun θ => (R - hullSupp A θ) ^ 2) =
        fun θ => (hullSupp A θ ^ 2 - (2 * R) * hullSupp A θ) + R ^ 2 := by
      funext θ
      ring
    rw [hfun, intervalIntegral.integral_add (hh2.sub (hh1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hh2 (hh1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have harea := hS A hint
  rw [intervalIntegral.integral_sub hh2 hd2] at harea
  have hL : convexPerimeter K = ∫ θ in (0 : ℝ)..(2 * π), hullSupp A θ := rfl
  show planeArea K ≤ convexPerimeter K * R - π * R ^ 2
  rw [hL]
  rw [hexp] at hchain
  nlinarith
theorem bonnesenRSolid_of_supportArea (hS : SupportAreaBound) : BonnesenRSolid :=
  bonnesenRSolid_of_centred (bonnesenRCentred_of_supportArea hS)
theorem caseH_of_not_G3oLex_LBon3 (hS : SupportAreaBound) (hB42 : B42Pockets) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LBon2 (bonnesenRSolid_of_supportArea hS) hB42 hG
end Erdos99Lean
end

section -- Erdos99Lean.LBon3Shift
open scoped EuclideanGeometry
namespace Erdos99Lean
open Real Filter Topology MeasureTheory
open scoped Pointwise
def SupportAreaInterior : Prop :=
  ∀ A : Finset R2d, (0 : R2d) ∈ interior (convexHull ℝ (A : Set R2d)) →
    planeArea (convexHull ℝ (A : Set R2d)) ≤
      (1 / 2) * ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2)
theorem hasDerivAt_innerUnit (d : R2d) (θ : ℝ) :
    HasDerivAt (fun y => inner ℝ d (Erdos99.unitVec y)) (inner ℝ d (Erdos99.unitVec (θ + π / 2))) θ := by
  have h1 := ((Real.hasDerivAt_cos θ).const_mul (d 0)).add ((Real.hasDerivAt_sin θ).const_mul (d 1))
  have hval : d 0 * -Real.sin θ + d 1 * Real.cos θ = inner ℝ d (Erdos99.unitVec (θ + π / 2)) := by
    rw [Erdos99.inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [← hval]
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp only [Erdos99.inner_unitVec, Pi.add_apply]
theorem hasDerivAt_innerUnit_perp (d : R2d) (θ : ℝ) :
    HasDerivAt (fun y => inner ℝ d (Erdos99.unitVec (y + π / 2))) (-inner ℝ d (Erdos99.unitVec θ)) θ := by
  have h := (hasDerivAt_innerUnit d (θ + π / 2)).comp_add_const θ (π / 2)
  have hval : inner ℝ d (Erdos99.unitVec (θ + π / 2 + π / 2)) = -inner ℝ d (Erdos99.unitVec θ) := by
    rw [add_assoc, add_halves, Erdos99.inner_unitVec, Erdos99.inner_unitVec, Real.cos_add_pi, Real.sin_add_pi]
    ring
  rw [hval] at h
  exact h
theorem hullSupp_image_vadd {A : Finset R2d} (hA : A.Nonempty) (d : R2d) (θ : ℝ) :
    hullSupp (A.image (fun x => d +ᵥ x)) θ = hullSupp A θ + inner ℝ d (Erdos99.unitVec θ) := by
  obtain ⟨a, ha⟩ := hA
  have hne : (convexHull ℝ (A : Set R2d)).Nonempty := ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 ha)⟩
  have hb : Bornology.IsBounded (convexHull ℝ (A : Set R2d)) :=
    isBounded_convexHull.2 A.finite_toSet.isBounded
  rw [hullSupp, hullSupp, coe_image_vadd, convexHull_vadd, supportFn_vadd hne hb]
theorem deriv_hullSupp_image_vadd {A : Finset R2d} (hA : A.Nonempty) (d : R2d) {θ : ℝ} (hθ : θ ∉ tieSet A) :
    deriv (hullSupp (A.image (fun x => d +ᵥ x))) θ =
      deriv (hullSupp A) θ + inner ℝ d (Erdos99.unitVec (θ + π / 2)) := by
  obtain ⟨a, -, h⟩ := hasDerivAt_hullSupp hA hθ
  have hfun : hullSupp (A.image (fun x => d +ᵥ x)) =
      fun y => hullSupp A y + inner ℝ d (Erdos99.unitVec y) :=
    funext (hullSupp_image_vadd hA d)
  have h2 : HasDerivAt (fun y => hullSupp A y + inner ℝ d (Erdos99.unitVec y))
      (inner ℝ a (Erdos99.unitVec (θ + π / 2)) + inner ℝ d (Erdos99.unitVec (θ + π / 2))) θ :=
    h.add (hasDerivAt_innerUnit d θ)
  rw [hfun, h2.deriv, h.deriv]
theorem continuous_hullSupp {A : Finset R2d} (hA : A.Nonempty) : Continuous (hullSupp A) := by
  obtain ⟨a, ha⟩ := hA
  have hne : (convexHull ℝ (A : Set R2d)).Nonempty := ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 ha)⟩
  have hb : Bornology.IsBounded (convexHull ℝ (A : Set R2d)) :=
    isBounded_convexHull.2 A.finite_toSet.isBounded
  exact (continuous_supportFn hne hb).comp continuous_unitVec
theorem integral_cross_eq_zero {A : Finset R2d} (hA : A.Nonempty) (d : R2d) :
    ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ * inner ℝ d (Erdos99.unitVec θ) -
      deriv (hullSupp A) θ * inner ℝ d (Erdos99.unitVec (θ + π / 2))) = 0 := by
  have hpi := Real.pi_pos
  have hcont := continuous_hullSupp hA
  have hc : Continuous fun y => inner ℝ d (Erdos99.unitVec y) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit d y).continuousAt
  have hc' : Continuous fun y => inner ℝ d (Erdos99.unitVec (y + π / 2)) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit_perp d y).continuousAt
  have hd1 := (intervalIntegrable_deriv_hullSupp hA 0 (2 * π)).1
  have hI : IntervalIntegrable (fun y => deriv (hullSupp A) y * inner ℝ d (Erdos99.unitVec (y + π / 2)) +
      hullSupp A y * -inner ℝ d (Erdos99.unitVec y)) volume 0 (2 * π) :=
    (hd1.mul_continuousOn hc'.continuousOn).add ((hcont.mul hc.neg).intervalIntegrable _ _)
  have hF := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (fun y => hullSupp A y * inner ℝ d (Erdos99.unitVec (y + π / 2)))
    (fun y => deriv (hullSupp A) y * inner ℝ d (Erdos99.unitVec (y + π / 2)) +
      hullSupp A y * -inner ℝ d (Erdos99.unitVec y))
    (by linarith) (tieSet_countable A) (hcont.mul hc').continuousOn
    (fun y hy => by
      obtain ⟨a, -, h⟩ := hasDerivAt_hullSupp hA hy.2
      rw [h.deriv]
      exact h.mul (hasDerivAt_innerUnit_perp d y)) hI
  have hper : hullSupp A (2 * π) = hullSupp A 0 := by
    have := hullSupp_periodic A 0
    rwa [zero_add] at this
  have hper2 : inner ℝ d (Erdos99.unitVec (2 * π + π / 2)) = inner ℝ d (Erdos99.unitVec (0 + π / 2)) := by
    rw [zero_add, add_comm, Erdos99.inner_unitVec, Erdos99.inner_unitVec, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  rw [hper, hper2, sub_self] at hF
  have hfun : (fun θ => hullSupp A θ * inner ℝ d (Erdos99.unitVec θ) -
      deriv (hullSupp A) θ * inner ℝ d (Erdos99.unitVec (θ + π / 2))) =
      fun θ => -(deriv (hullSupp A) θ * inner ℝ d (Erdos99.unitVec (θ + π / 2)) +
        hullSupp A θ * -inner ℝ d (Erdos99.unitVec θ)) := by
    funext θ
    ring
  rw [hfun, intervalIntegral.integral_neg, hF, neg_zero]
theorem integral_innerUnit_sq_sub (d : R2d) :
    ∫ θ in (0 : ℝ)..(2 * π), (inner ℝ d (Erdos99.unitVec θ) ^ 2 -
      inner ℝ d (Erdos99.unitVec (θ + π / 2)) ^ 2) = 0 := by
  have hc : Continuous fun y => inner ℝ d (Erdos99.unitVec y) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit d y).continuousAt
  have hc' : Continuous fun y => inner ℝ d (Erdos99.unitVec (y + π / 2)) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit_perp d y).continuousAt
  have hG := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => inner ℝ d (Erdos99.unitVec y) * inner ℝ d (Erdos99.unitVec (y + π / 2)))
    (f' := fun y => inner ℝ d (Erdos99.unitVec (y + π / 2)) * inner ℝ d (Erdos99.unitVec (y + π / 2)) +
      inner ℝ d (Erdos99.unitVec y) * -inner ℝ d (Erdos99.unitVec y))
    (a := 0) (b := 2 * π)
    (fun y _ => (hasDerivAt_innerUnit d y).mul (hasDerivAt_innerUnit_perp d y))
    (((hc'.mul hc').add (hc.mul hc.neg)).intervalIntegrable _ _)
  have hp1 : inner ℝ d (Erdos99.unitVec (2 * π)) = inner ℝ d (Erdos99.unitVec 0) := by
    rw [Erdos99.inner_unitVec, Erdos99.inner_unitVec, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero,
      Real.sin_zero]
  have hp2 : inner ℝ d (Erdos99.unitVec (2 * π + π / 2)) = inner ℝ d (Erdos99.unitVec (0 + π / 2)) := by
    rw [zero_add, add_comm, Erdos99.inner_unitVec, Erdos99.inner_unitVec, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  rw [hp1, hp2, sub_self] at hG
  have hfun : (fun θ => inner ℝ d (Erdos99.unitVec θ) ^ 2 - inner ℝ d (Erdos99.unitVec (θ + π / 2)) ^ 2) =
      fun θ => -(inner ℝ d (Erdos99.unitVec (θ + π / 2)) * inner ℝ d (Erdos99.unitVec (θ + π / 2)) +
        inner ℝ d (Erdos99.unitVec θ) * -inner ℝ d (Erdos99.unitVec θ)) := by
    funext θ
    ring
  rw [hfun, intervalIntegral.integral_neg, hG, neg_zero]
theorem supportAreaRhs_image_vadd {A : Finset R2d} (hA : A.Nonempty) (d : R2d) :
    ∫ θ in (0 : ℝ)..(2 * π), (hullSupp (A.image (fun x => d +ᵥ x)) θ ^ 2 -
        deriv (hullSupp (A.image (fun x => d +ᵥ x))) θ ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) := by
  have hcont := continuous_hullSupp hA
  have hc : Continuous fun y => inner ℝ d (Erdos99.unitVec y) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit d y).continuousAt
  have hc' : Continuous fun y => inner ℝ d (Erdos99.unitVec (y + π / 2)) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_innerUnit_perp d y).continuousAt
  obtain ⟨hd1, hd2⟩ := intervalIntegrable_deriv_hullSupp hA 0 (2 * π)
  have I1 : IntervalIntegrable (fun y => hullSupp A y ^ 2 - deriv (hullSupp A) y ^ 2) volume 0 (2 * π) :=
    ((hcont.pow 2).intervalIntegrable _ _).sub hd2
  have I2 : IntervalIntegrable (fun y => 2 * (hullSupp A y * inner ℝ d (Erdos99.unitVec y) -
      deriv (hullSupp A) y * inner ℝ d (Erdos99.unitVec (y + π / 2)))) volume 0 (2 * π) :=
    (((hcont.mul hc).intervalIntegrable _ _).sub (hd1.mul_continuousOn hc'.continuousOn)).const_mul 2
  have I3 : IntervalIntegrable (fun y => inner ℝ d (Erdos99.unitVec y) ^ 2 -
      inner ℝ d (Erdos99.unitVec (y + π / 2)) ^ 2) volume 0 (2 * π) :=
    ((hc.pow 2).sub (hc'.pow 2)).intervalIntegrable _ _
  have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc (0 : ℝ) (2 * π) →
      hullSupp (A.image (fun x => d +ᵥ x)) y ^ 2 - deriv (hullSupp (A.image (fun x => d +ᵥ x))) y ^ 2 =
        ((hullSupp A y ^ 2 - deriv (hullSupp A) y ^ 2) +
          2 * (hullSupp A y * inner ℝ d (Erdos99.unitVec y) -
            deriv (hullSupp A) y * inner ℝ d (Erdos99.unitVec (y + π / 2)))) +
          (inner ℝ d (Erdos99.unitVec y) ^ 2 - inner ℝ d (Erdos99.unitVec (y + π / 2)) ^ 2) := by
    filter_upwards [(tieSet_countable A).ae_notMem volume] with y hy _
    rw [hullSupp_image_vadd hA d y, deriv_hullSupp_image_vadd hA d hy]
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add (I1.add I2) I3,
    intervalIntegral.integral_add I1 I2, intervalIntegral.integral_const_mul, integral_cross_eq_zero hA d,
    integral_innerUnit_sq_sub d]
  ring
theorem supportAreaBound_of_interior (h : SupportAreaInterior) : SupportAreaBound := by
  intro A hint
  obtain ⟨x, hx⟩ := hint
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hx
  have hK' : convexHull ℝ ((A.image (fun y => (-x) +ᵥ y) : Finset R2d) : Set R2d) =
      (-x) +ᵥ convexHull ℝ (A : Set R2d) := by
    rw [coe_image_vadd, convexHull_vadd]
  have h0 : (0 : R2d) ∈ interior (convexHull ℝ ((A.image (fun y => (-x) +ᵥ y) : Finset R2d) : Set R2d)) := by
    rw [hK', interior_vadd]
    have e : (0 : R2d) = (-x) +ᵥ x := by
      rw [vadd_eq_add, neg_add_cancel]
    rw [e]
    exact Set.vadd_mem_vadd_set hx
  have hmain := h _ h0
  rw [hK', planeArea_vadd, supportAreaRhs_image_vadd hA] at hmain
  exact hmain
theorem bonnesenRSolid_of_supportAreaInterior (h : SupportAreaInterior) : BonnesenRSolid :=
  bonnesenRSolid_of_supportArea (supportAreaBound_of_interior h)
end Erdos99Lean
end

section -- Erdos99Lean.LBon3Arc
open scoped EuclideanGeometry
namespace Erdos99Lean
open Real Filter Topology MeasureTheory
theorem integral_arc (v : R2d) (a b : ℝ) :
    ∫ θ in a..b, (inner ℝ v (Erdos99.unitVec θ) ^ 2 - inner ℝ v (Erdos99.unitVec (θ + π / 2)) ^ 2) =
      inner ℝ v (Erdos99.unitVec a) * inner ℝ v (Erdos99.unitVec (a + π / 2)) -
        inner ℝ v (Erdos99.unitVec b) * inner ℝ v (Erdos99.unitVec (b + π / 2)) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => -(inner ℝ v (Erdos99.unitVec y) * inner ℝ v (Erdos99.unitVec (y + π / 2))))
        (inner ℝ v (Erdos99.unitVec x) ^ 2 - inner ℝ v (Erdos99.unitVec (x + π / 2)) ^ 2) x := by
    intro x _
    have h := ((hasDerivAt_innerUnit v x).mul (hasDerivAt_innerUnit_perp v x)).neg
    refine h.congr_deriv ?_
    ring
  have c1 : Continuous fun θ : ℝ => inner ℝ v (Erdos99.unitVec θ) :=
    continuous_const.inner continuous_unitVec
  have c2 : Continuous fun θ : ℝ => inner ℝ v (Erdos99.unitVec (θ + π / 2)) :=
    continuous_const.inner (continuous_unitVec.comp (continuous_add_const (π / 2)))
  have hint := ((c1.pow 2).sub (c2.pow 2)).intervalIntegrable (μ := volume) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring
theorem det_eq_of_inner_eq (p q : R2d) (θ : ℝ)
    (hpq : inner ℝ p (Erdos99.unitVec θ) = inner ℝ q (Erdos99.unitVec θ)) :
    p 0 * q 1 - p 1 * q 0 =
      inner ℝ p (Erdos99.unitVec θ) *
        (inner ℝ q (Erdos99.unitVec (θ + π / 2)) - inner ℝ p (Erdos99.unitVec (θ + π / 2))) := by
  simp only [Erdos99.inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hpq ⊢
  linear_combination (-(p 0 * q 1 - p 1 * q 0)) * Real.cos_sq_add_sin_sq θ +
    (p 0 * -Real.sin θ + p 1 * Real.cos θ) * hpq
end Erdos99Lean
end

section -- Erdos99Lean.LBon4Tri
open scoped EuclideanGeometry
namespace Erdos99Lean
open Real Filter Topology MeasureTheory
def stdTri : Set R2d := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 1}
theorem measurePreserving_coord :
    MeasurePreserving (fun p : R2d => (p 0, p 1)) volume volume := by
  have h := (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hfun : (fun p : R2d => (p 0, p 1)) =
      (fun p : R2d => MeasurableEquiv.finTwoArrow (WithLp.ofLp p)) := by
    funext p
    simp only [MeasurableEquiv.finTwoArrow_apply]
  rw [hfun]
  exact h
theorem volume_stdTri_le : volume stdTri ≤ ENNReal.ofReal (1 / 2) := by
  have hbound : ∀ δ : ℝ, 0 < δ → volume stdTri ≤ ENNReal.ofReal (1 / 2 + 2 * δ) := by
    intro δ hδ
    set f : ℝ → ℝ := fun _ => -δ with hf
    set g : ℝ → ℝ := fun x => 1 - x + δ with hg
    have hfc : Continuous f := continuous_const
    have hgc : Continuous g := (continuous_const.sub continuous_id).add continuous_const
    have hsub : stdTri ⊆ (fun p : R2d => (p 0, p 1)) ⁻¹' regionBetween f g (Set.Icc 0 1) := by
      rintro v ⟨h0, h1, h2⟩
      refine ⟨⟨h0, by linarith⟩, ?_, ?_⟩
      · show -δ < v 1
        linarith
      · show v 1 < 1 - v 0 + δ
        linarith
    have hreg : MeasurableSet (regionBetween f g (Set.Icc (0 : ℝ) 1)) :=
      measurableSet_regionBetween hfc.measurable hgc.measurable measurableSet_Icc
    calc volume stdTri ≤ volume ((fun p : R2d => (p 0, p 1)) ⁻¹' regionBetween f g (Set.Icc 0 1)) :=
          measure_mono hsub
      _ = volume (regionBetween f g (Set.Icc (0 : ℝ) 1)) :=
          measurePreserving_coord.measure_preimage hreg.nullMeasurableSet
      _ = ENNReal.ofReal (∫ y in Set.Icc (0 : ℝ) 1, (g - f) y) := by
          rw [Measure.volume_eq_prod]
          exact volume_regionBetween_eq_integral hfc.integrableOn_Icc hgc.integrableOn_Icc
            measurableSet_Icc (fun y hy => by simp only [hf, hg]; linarith [hy.2])
      _ = ENNReal.ofReal (1 / 2 + 2 * δ) := by
          congr 1
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
          have hfg : ∀ y, (g - f) y = (1 + 2 * δ) - y := by
            intro y
            simp only [Pi.sub_apply, hf, hg]
            ring
          simp_rw [hfg]
          rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
            intervalIntegral.integral_const, integral_id]
          simp only [smul_eq_mul]
          ring
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hδ : (0 : ℝ) < (ε : ℝ) / 4 := by positivity
  refine (hbound _ hδ).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by norm_num) (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  linarith
noncomputable def fanLin (p q : R2d) : R2d →ₗ[ℝ] R2d where
  toFun v := v 0 • p + v 1 • q
  map_add' v w := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r v := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]
theorem fanLin_apply (p q v : R2d) : fanLin p q v = v 0 • p + v 1 • q := rfl
theorem det_fanLin (p q : R2d) : LinearMap.det (fanLin p q) = p 0 * q 1 - p 1 * q 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, fanLin_apply]
  ring
noncomputable def fanTri (p q : R2d) : Set R2d := fanLin p q '' stdTri
theorem volume_fanTri_le (p q : R2d) :
    volume (fanTri p q) ≤ ENNReal.ofReal (|p 0 * q 1 - p 1 * q 0| / 2) := by
  rw [fanTri, MeasureTheory.Measure.addHaar_image_linearMap, det_fanLin]
  calc ENNReal.ofReal |p 0 * q 1 - p 1 * q 0| * volume stdTri
        ≤ ENNReal.ofReal |p 0 * q 1 - p 1 * q 0| * ENNReal.ofReal (1 / 2) :=
          by gcongr; exact volume_stdTri_le
    _ = ENNReal.ofReal (|p 0 * q 1 - p 1 * q 0| / 2) := by
          rw [← ENNReal.ofReal_mul (abs_nonneg _)]
          congr 1
          ring
theorem mem_fanTri {p q x : R2d} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hx : x = a • p + b • q) : x ∈ fanTri p q := by
  refine ⟨!₂[a, b], ?_, ?_⟩
  · show 0 ≤ (!₂[a, b] : R2d) 0 ∧ 0 ≤ (!₂[a, b] : R2d) 1 ∧ (!₂[a, b] : R2d) 0 + (!₂[a, b] : R2d) 1 ≤ 1
    simp [ha, hb, hab]
  · rw [fanLin_apply, hx]
    simp
end Erdos99Lean
end
