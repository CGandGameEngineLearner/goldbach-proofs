import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part012
import Conjectures.Erdos.P99.Part024
import Conjectures.Erdos.P99.Part031
import Conjectures.Erdos.P99.Part049
import Conjectures.Erdos.P99.Part061
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part074
import Conjectures.Erdos.P99.Part079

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

section -- Erdos99Lean.LBon4Fan
open scoped EuclideanGeometry
namespace Erdos99Lean
open Real Filter Topology MeasureTheory
structure IsFanPartition (A : Finset R2d) (m : ℕ) (s : ℕ → ℝ) (c : ℕ → R2d) : Prop where
  one_le : 1 ≤ m
  s_zero : s 0 = 0
  s_last : s m = 2 * π
  s_lt : ∀ j < m, s j < s (j + 1)
  mem : ∀ j ≤ m, c j ∈ A
  c_last : c m = c 0
  supp : ∀ j < m, ∀ θ ∈ Set.Icc (s j) (s (j + 1)),
    inner ℝ (c j) (Erdos99.unitVec θ) = hullSupp A θ
theorem unitVec_add_two_pi (θ : ℝ) : Erdos99.unitVec (θ + 2 * π) = Erdos99.unitVec θ := by
  simp only [Erdos99.unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
theorem unitVec_toIcoMod (θ : ℝ) :
    Erdos99.unitVec (toIcoMod Real.two_pi_pos 0 θ) = Erdos99.unitVec θ := by
  have hper : Function.Periodic Erdos99.unitVec (2 * π) := unitVec_add_two_pi
  conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ]
  exact (hper.zsmul _ _).symm
theorem inner_unitVec_add (d : R2d) (s t : ℝ) :
    inner ℝ d (Erdos99.unitVec (s + t)) =
      Real.cos t * inner ℝ d (Erdos99.unitVec s) +
        Real.sin t * inner ℝ d (Erdos99.unitVec (s + π / 2)) := by
  simp only [Erdos99.inner_unitVec, Real.cos_add, Real.sin_add, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  ring
theorem eq_of_inner_eq_two {p q : R2d} {s : ℝ}
    (h1 : inner ℝ p (Erdos99.unitVec s) = inner ℝ q (Erdos99.unitVec s))
    (h2 : inner ℝ p (Erdos99.unitVec (s + π / 2)) = inner ℝ q (Erdos99.unitVec (s + π / 2))) :
    p = q := by
  simp only [Erdos99.inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h1 h2
  have hcs := Real.cos_sq_add_sin_sq s
  have e0 : p 0 = q 0 := by
    linear_combination Real.cos s * h1 - Real.sin s * h2 - (p 0 - q 0) * hcs
  have e1 : p 1 = q 1 := by
    linear_combination Real.sin s * h1 + Real.cos s * h2 - (p 1 - q 1) * hcs
  refine PiLp.ext (fun i => ?_)
  fin_cases i
  · exact e0
  · exact e1
theorem isBounded_hull (A : Finset R2d) : Bornology.IsBounded (convexHull ℝ (A : Set R2d)) :=
  isBounded_convexHull.2 A.finite_toSet.isBounded
theorem inner_le_hullSupp {A : Finset R2d} {x : R2d} (hx : x ∈ convexHull ℝ (A : Set R2d)) (θ : ℝ) :
    inner ℝ x (Erdos99.unitVec θ) ≤ hullSupp A θ :=
  inner_le_supportFn (isBounded_hull A) hx _
theorem hullSupp_pos {A : Finset R2d} (h0 : (0 : R2d) ∈ interior (convexHull ℝ (A : Set R2d)))
    (θ : ℝ) : 0 < hullSupp A θ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  have hx : (ε / 2) • Erdos99.unitVec θ ∈ convexHull ℝ (A : Set R2d) := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Erdos99.norm_unitVec, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  have h := inner_le_hullSupp hx θ
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, Erdos99.norm_unitVec, one_pow,
    mul_one] at h
  linarith
noncomputable def arcT (c : ℕ → R2d) (s : ℕ → ℝ) (j : ℕ) : ℝ :=
  inner ℝ (c j) (Erdos99.unitVec (s j)) * inner ℝ (c j) (Erdos99.unitVec (s j + π / 2))
namespace IsFanPartition
variable {A : Finset R2d} {m : ℕ} {s : ℕ → ℝ} {c : ℕ → R2d}
theorem s_mono (P : IsFanPartition A m s c) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ m) : s j ≤ s k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (ih (by omega)).trans (P.s_lt k (by omega)).le
theorem exists_piece (P : IsFanPartition A m s c) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * π)) :
    ∃ j < m, θ ∈ Set.Icc (s j) (s (j + 1)) := by
  classical
  have hm : θ ≤ s m := by rw [P.s_last]; exact hθ.2
  have hex : ∃ k, θ ≤ s k := ⟨m, hm⟩
  have hk_le : Nat.find hex ≤ m := Nat.find_min' hex hm
  have hk := Nat.find_spec hex
  rcases hcase : Nat.find hex with _ | j
  · refine ⟨0, P.one_le, ?_, ?_⟩
    · rw [P.s_zero]; exact hθ.1
    · rw [hcase, P.s_zero] at hk
      have := P.s_lt 0 P.one_le
      rw [P.s_zero] at this
      linarith
  · rw [hcase] at hk hk_le
    have hmin : ¬ θ ≤ s j := Nat.find_min hex (by rw [hcase]; omega)
    exact ⟨j, by omega, le_of_lt (not_le.1 hmin), hk⟩
theorem exists_support (P : IsFanPartition A m s c) (θ : ℝ) :
    ∃ j < m, inner ℝ (c j) (Erdos99.unitVec θ) = hullSupp A θ := by
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
  rw [zero_add] at hmem
  obtain ⟨j, hj, hθj⟩ := P.exists_piece ⟨hmem.1, hmem.2.le⟩
  refine ⟨j, hj, ?_⟩
  have h := P.supp j hj _ hθj
  have hu := unitVec_toIcoMod θ
  simp only [hullSupp] at h ⊢
  rw [← hu]
  exact h
theorem supp_left (P : IsFanPartition A m s c) {j : ℕ} (hj : j ≤ m) :
    inner ℝ (c j) (Erdos99.unitVec (s j)) = hullSupp A (s j) := by
  rcases Nat.lt_or_ge j m with hlt | hge
  · exact P.supp j hlt (s j) ⟨le_rfl, (P.s_lt j hlt).le⟩
  · rw [le_antisymm hj hge]
    have h0 := P.supp 0 P.one_le (s 0) ⟨le_rfl, (P.s_lt 0 P.one_le).le⟩
    rw [P.c_last, P.s_last]
    rw [P.s_zero] at h0
    have hu : Erdos99.unitVec (2 * π) = Erdos99.unitVec 0 := by
      simpa using unitVec_add_two_pi 0
    simp only [hullSupp] at h0 ⊢
    rw [hu]
    exact h0
theorem inner_eq_next (P : IsFanPartition A m s c) {j : ℕ} (hj : j < m) :
    inner ℝ (c j) (Erdos99.unitVec (s (j + 1))) =
      inner ℝ (c (j + 1)) (Erdos99.unitVec (s (j + 1))) := by
  rw [P.supp j hj (s (j + 1)) ⟨(P.s_lt j hj).le, le_rfl⟩, P.supp_left (by omega)]
theorem det_eq (P : IsFanPartition A m s c) {j : ℕ} (hj : j < m) :
    c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0 =
      hullSupp A (s (j + 1)) *
        (inner ℝ (c (j + 1)) (Erdos99.unitVec (s (j + 1) + π / 2)) -
          inner ℝ (c j) (Erdos99.unitVec (s (j + 1) + π / 2))) := by
  rw [det_eq_of_inner_eq _ _ _ (P.inner_eq_next hj),
    P.supp j hj (s (j + 1)) ⟨(P.s_lt j hj).le, le_rfl⟩]
theorem det_nonneg (P : IsFanPartition A m s c)
    (h0 : (0 : R2d) ∈ interior (convexHull ℝ (A : Set R2d))) {j : ℕ} (hj : j < m) :
    0 ≤ c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0 := by
  rw [P.det_eq hj]
  refine mul_nonneg (hullSupp_pos h0 _).le ?_
  have hlt : s j < s (j + 1) := P.s_lt j hj
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (s j - s (j + 1)) / 4 := ⟨_, rfl⟩
  have ht0 : t < 0 := by rw [ht]; linarith
  have htpi : -π < t := by
    have h1 : 0 ≤ s j := by
      have := P.s_mono (Nat.zero_le j) hj.le
      rw [P.s_zero] at this
      exact this
    have h2 : s (j + 1) ≤ 2 * π := by
      have := P.s_mono (j := j + 1) (k := m) (by omega) le_rfl
      rw [P.s_last] at this
      exact this
    rw [ht]; linarith [Real.pi_pos]
  have hsin : Real.sin t < 0 := Real.sin_neg_of_neg_of_neg_pi_lt ht0 htpi
  have hmem : s (j + 1) + t ∈ Set.Icc (s j) (s (j + 1)) := by
    constructor
    · rw [ht]; linarith
    · linarith
  have hp := P.supp j hj (s (j + 1) + t) hmem
  have hq : inner ℝ (c (j + 1)) (Erdos99.unitVec (s (j + 1) + t)) ≤ hullSupp A (s (j + 1) + t) :=
    inner_le_hullSupp (subset_convexHull ℝ _ (Finset.mem_coe.2 (P.mem (j + 1) (by omega)))) _
  rw [← hp, inner_unitVec_add (c (j + 1)) (s (j + 1)) t, inner_unitVec_add (c j) (s (j + 1)) t,
    ← P.inner_eq_next hj] at hq
  by_contra hneg
  push_neg at hneg
  have := mul_pos_of_neg_of_neg hsin hneg
  nlinarith
theorem integral_piece (P : IsFanPartition A m s c) {j : ℕ} (hj : j < m) :
    ∫ θ in (s j)..(s (j + 1)), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) =
      inner ℝ (c j) (Erdos99.unitVec (s j)) * inner ℝ (c j) (Erdos99.unitVec (s j + π / 2)) -
        inner ℝ (c j) (Erdos99.unitVec (s (j + 1))) *
          inner ℝ (c j) (Erdos99.unitVec (s (j + 1) + π / 2)) := by
  rw [← integral_arc (c j) (s j) (s (j + 1))]
  refine intervalIntegral.integral_congr_Ioo_of_le (P.s_lt j hj).le (fun θ hθ => ?_)
  show hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2 =
    inner ℝ (c j) (Erdos99.unitVec θ) ^ 2 - inner ℝ (c j) (Erdos99.unitVec (θ + π / 2)) ^ 2
  have hg : hullSupp A =ᶠ[𝓝 θ] fun y => inner ℝ (c j) (Erdos99.unitVec y) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hθ.1 hθ.2)
      (fun y hy => (P.supp j hj y (Set.Ioo_subset_Icc_self hy)).symm)
  have hd : deriv (hullSupp A) θ = inner ℝ (c j) (Erdos99.unitVec (θ + π / 2)) := by
    rw [hg.deriv_eq]
    exact (hasDerivAt_innerUnit (c j) θ).deriv
  rw [hd, ← P.supp j hj θ (Set.Ioo_subset_Icc_self hθ)]
theorem integral_eq_sum_det (P : IsFanPartition A m s c) :
    ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) =
      ∑ j ∈ Finset.range m, (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0) := by
  have hA : A.Nonempty := ⟨c 0, P.mem 0 (Nat.zero_le m)⟩
  have hint : ∀ k < m, IntervalIntegrable
      (fun θ => hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) volume (s k) (s (k + 1)) := by
    intro k _
    exact (((continuous_hullSupp hA).pow 2).intervalIntegrable _ _).sub
      (intervalIntegrable_deriv_hullSupp hA _ _).2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [P.s_zero, P.s_last] at hsum
  rw [← hsum]
  have hterm : ∀ j ∈ Finset.range m,
      ∫ θ in (s j)..(s (j + 1)), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) =
        (arcT c s j - arcT c s (j + 1)) + (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0) := by
    intro j hjr
    have hj := Finset.mem_range.1 hjr
    rw [P.integral_piece hj, det_eq_of_inner_eq _ _ _ (P.inner_eq_next hj)]
    simp only [arcT]
    rw [P.inner_eq_next hj]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_sub']
  have hfm : arcT c s m = arcT c s 0 := by
    simp only [arcT]
    rw [P.c_last, P.s_last, P.s_zero]
    have hu : Erdos99.unitVec (2 * π) = Erdos99.unitVec 0 := by
      simpa using unitVec_add_two_pi 0
    have hu2 : Erdos99.unitVec (2 * π + π / 2) = Erdos99.unitVec (0 + π / 2) := by
      rw [zero_add, add_comm]
      exact unitVec_add_two_pi _
    rw [hu, hu2]
  rw [hfm, sub_self, zero_add]
end IsFanPartition
end Erdos99Lean
end

section -- E99Hoop.Delaunay.Area
open scoped EuclideanGeometry
open Real Set MeasureTheory
namespace E99Hoop
noncomputable section
theorem volume_stdTri : volume Erdos99Lean.stdTri = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm Erdos99Lean.volume_stdTri_le ?_
  set f : ℝ → ℝ := fun _ => 0 with hf
  set g : ℝ → ℝ := fun x => 1 - x with hg
  have hfc : Continuous f := continuous_const
  have hgc : Continuous g := continuous_const.sub continuous_id
  have hsub : (fun p : R2d => (p 0, p 1)) ⁻¹' regionBetween f g (Icc 0 1) ⊆ Erdos99Lean.stdTri := by
    rintro v ⟨⟨h0, -⟩, h2, h3⟩
    refine ⟨h0, le_of_lt h2, ?_⟩
    have : v 1 < 1 - v 0 := h3
    linarith
  have hreg : MeasurableSet (regionBetween f g (Icc (0 : ℝ) 1)) :=
    measurableSet_regionBetween hfc.measurable hgc.measurable measurableSet_Icc
  have hvol : volume (regionBetween f g (Icc (0 : ℝ) 1)) = ENNReal.ofReal (1 / 2) := by
    rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral hfc.integrableOn_Icc hgc.integrableOn_Icc measurableSet_Icc
      (fun y hy => by simp only [hf, hg]; linarith [hy.2])]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hfg : ∀ y, (g - f) y = 1 - y := by
      intro y
      simp only [Pi.sub_apply, hf, hg, sub_zero]
    simp_rw [hfg]
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [← hvol, ← Erdos99Lean.measurePreserving_coord.measure_preimage hreg.nullMeasurableSet]
  exact measure_mono hsub
theorem convexHull_tri_eq (a b c : R2d) :
    convexHull ℝ ({a, b, c} : Set R2d) = (fun z => -a + z) ⁻¹' (Erdos99Lean.fanLin (b - a) (c - a) '' Erdos99Lean.stdTri) := by
  apply subset_antisymm
  · refine convexHull_min ?_ ?_
    · rintro x (rfl | rfl | rfl)
      · refine ⟨0, ⟨by simp, by simp, by simp⟩, ?_⟩
        rw [Erdos99Lean.fanLin_apply]
        simp
      · refine ⟨!₂[1, 0], ⟨by simp, by simp, by simp⟩, ?_⟩
        rw [Erdos99Lean.fanLin_apply]
        simp
        abel
      · refine ⟨!₂[0, 1], ⟨by simp, by simp, by simp⟩, ?_⟩
        rw [Erdos99Lean.fanLin_apply]
        simp
        abel
    · rintro x ⟨v, ⟨v0, v1, v2⟩, hv⟩ y ⟨w, ⟨w0, w1, w2⟩, hw⟩ s t hs ht hst
      refine ⟨s • v + t • w, ⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        positivity
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        positivity
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [mul_nonneg hs (sub_nonneg.2 v2), mul_nonneg ht (sub_nonneg.2 w2)]
      · rw [map_add, map_smul, map_smul, hv, hw]
        obtain rfl : s = 1 - t := by linarith
        simp only
        module
  · rintro x ⟨v, ⟨v0, v1, v2⟩, hv⟩
    have hsub := subset_convexHull ℝ ({a, b, c} : Set R2d)
    have hx : x = (1 - v 0 - v 1) • a + v 0 • b + v 1 • c := by
      rw [Erdos99Lean.fanLin_apply] at hv
      have : x = a + (v 0 • (b - a) + v 1 • (c - a)) := by
        rw [hv]
        simp
      rw [this]
      module
    rw [hx]
    exact comb3_mem (convex_convexHull ℝ _) (hsub (by simp)) (hsub (by simp)) (hsub (by simp)) (by linarith) v0 v1 (by ring)
theorem volume_convexHull_tri (a b c : R2d) : volume (convexHull ℝ ({a, b, c} : Set R2d)) = ENNReal.ofReal (triArea a b c) := by
  rw [convexHull_tri_eq, measure_preimage_add, Measure.addHaar_image_linearMap, volume_stdTri, Erdos99Lean.det_fanLin,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [triArea, cross]
  ring
theorem triVol_eq {T : Finset R2d} {a b c : R2d} (h : (T : Set R2d) = {a, b, c}) : triVol T = triArea a b c := by
  rw [triVol, h, volume_convexHull_tri, ENNReal.toReal_ofReal (triArea_nonneg _ _ _)]
theorem exF_eq {T : Finset R2d} {a b c : R2d} (h : (T : Set R2d) = {a, b, c}) : exF T = ex a b c := by
  rw [exF, triVol_eq h, ex]
theorem TriOf.triVol_eq_ori {T : Finset R2d} {a b c : R2d} (h : TriOf T a b c) : triVol T = ori a b c / 2 := by
  rw [triVol_eq h.1, triArea_eq_ori, abs_of_pos h.2]
theorem triVol_nonneg (T : Finset R2d) : 0 ≤ triVol T := ENNReal.toReal_nonneg
theorem volume_hull_ne_top (T : Finset R2d) : volume (convexHull ℝ (T : Set R2d)) ≠ ⊤ :=
  (T.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
namespace IsDelaunay
variable {Y : Finset R2d} {𝒯 𝒮 : Finset (Finset R2d)}
theorem sum_triVol_sub (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) :
    ∑ T ∈ 𝒮, triVol T = (volume (⋃ T ∈ 𝒮, convexHull ℝ (T : Set R2d))).toReal := by
  have hd : Set.Pairwise (𝒮 : Set (Finset R2d)) (Function.onFun (AEDisjoint volume) fun T => convexHull ℝ (T : Set R2d)) := by
    intro S hS T hT hne
    have h1 := h.disj S (h𝒮 hS) T (h𝒮 hT) hne
    have hsub : convexHull ℝ (S : Set R2d) ∩ convexHull ℝ (T : Set R2d) ⊆
        frontier (convexHull ℝ (S : Set R2d)) ∪ frontier (convexHull ℝ (T : Set R2d)) := by
      rintro x ⟨hx1, hx2⟩
      by_cases h2 : x ∈ interior (convexHull ℝ (S : Set R2d))
      · right
        exact ⟨subset_closure hx2, fun h3 => Set.disjoint_left.1 h1 h2 h3⟩
      · exact Or.inl ⟨subset_closure hx1, h2⟩
    exact measure_mono_null hsub (measure_union_null ((convex_convexHull ℝ _).addHaar_frontier volume)
      ((convex_convexHull ℝ _).addHaar_frontier volume))
  rw [measure_biUnion_finset₀ hd (fun T _ => (T.finite_toSet.isClosed_convexHull ℝ).measurableSet.nullMeasurableSet),
    ENNReal.toReal_sum (fun T _ => volume_hull_ne_top T)]
  rfl
theorem sum_triVol (h : IsDelaunay Y 𝒯) : ∑ T ∈ 𝒯, triVol T = (volume (convexHull ℝ (Y : Set R2d))).toReal := by
  rw [h.sum_triVol_sub subset_rfl, h.cover]
theorem Ex_eq (h : IsDelaunay Y 𝒯) (hY : Y.Nonempty) :
    Ex 𝒯 = (volume (convexHull ℝ (Y : Set R2d))).toReal - √3 / 4 * (2 * (Y.card : ℝ) - (rim Y).card - 2) := by
  have h1 : (𝒯.card : ℝ) + (rim Y).card + 2 = 2 * Y.card := by exact_mod_cast h.card_eq hY
  have h2 : (2 * (Y.card : ℝ) - (rim Y).card - 2) = 𝒯.card := by linarith
  rw [h2, Ex, ← h.sum_triVol]
  simp only [exF]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
theorem card_mul_le (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {z : R2d} {R : ℝ} (hR : 0 ≤ R) (h1 : ∀ T ∈ 𝒮, √3 / 4 ≤ triVol T)
    (h2 : ∀ T ∈ 𝒮, ∀ t ∈ T, dist t z ≤ R) : (𝒮.card : ℝ) * (√3 / 4) ≤ π * R ^ 2 := by
  have h3 : (𝒮.card : ℝ) * (√3 / 4) ≤ ∑ T ∈ 𝒮, triVol T := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ h1
  refine h3.trans ?_
  rw [h.sum_triVol_sub h𝒮]
  have hsub : (⋃ T ∈ 𝒮, convexHull ℝ (T : Set R2d)) ⊆ Metric.closedBall z R :=
    iUnion₂_subset fun T hT => convexHull_min (fun t ht => h2 T hT t ht) (convex_closedBall z R)
  have h4 : volume (Metric.closedBall z R) = ENNReal.ofReal (π * R ^ 2) := by
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  calc (volume (⋃ T ∈ 𝒮, convexHull ℝ (T : Set R2d))).toReal ≤ (volume (Metric.closedBall z R)).toReal :=
        ENNReal.toReal_mono (by rw [h4]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
    _ = π * R ^ 2 := by rw [h4, ENNReal.toReal_ofReal (by positivity)]
end IsDelaunay
end
end E99Hoop
end

section -- Erdos99Lean.LBon4Cover
open scoped EuclideanGeometry
namespace Erdos99Lean
open Real Filter Topology MeasureTheory
theorem chain_pos {g : ℕ → ℝ} {m : ℕ} (hstep : ∀ j < m, 0 < g j → 0 < g (j + 1)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ m) (ha : 0 < g a) : 0 < g b := by
  induction b, hab using Nat.le_induction with
  | base => exact ha
  | succ b hab ih => exact hstep b (by omega) (ih (by omega))
theorem exists_turn {g : ℕ → ℝ} {m : ℕ} (hgm : g m = g 0) {j₁ j₂ : ℕ} (h1 : j₁ < m) (h2 : j₂ < m)
    (hpos : 0 < g j₁) (hneg : g j₂ < 0) : ∃ j < m, 0 < g j ∧ g (j + 1) ≤ 0 := by
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  have hm : 0 < g m := chain_pos hno h1.le le_rfl hpos
  rw [hgm] at hm
  have := chain_pos hno (Nat.zero_le j₂) h2.le hm
  linarith
theorem coord_angleOf {x : R2d} (hx : x ≠ 0) :
    x 0 = ‖x‖ * Real.cos (angleOf x) ∧ x 1 = ‖x‖ * Real.sin (angleOf x) := by
  constructor
  · have h := inner_angleOf hx 0
    simp only [Erdos99.inner_unitVec, Real.cos_zero, Real.sin_zero, zero_sub, Real.cos_neg,
      mul_one, mul_zero, add_zero] at h
    exact h
  · have h := inner_angleOf hx (π / 2)
    simp only [Erdos99.inner_unitVec, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_pi_div_two_sub, mul_one, mul_zero, zero_add] at h
    exact h
namespace IsFanPartition
variable {A : Finset R2d} {m : ℕ} {s : ℕ → ℝ} {c : ℕ → R2d}
theorem cover (P : IsFanPartition A m s c)
    (h0 : (0 : R2d) ∈ interior (convexHull ℝ (A : Set R2d))) {x : R2d}
    (hx : x ∈ convexHull ℝ (A : Set R2d)) : ∃ j < m, x ∈ fanTri (c j) (c (j + 1)) := by
  by_cases hxz : x = 0
  · refine ⟨0, P.one_le, mem_fanTri le_rfl le_rfl (by norm_num) ?_⟩
    rw [hxz, zero_smul, zero_smul, add_zero]
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hxz
  obtain ⟨hx0, hx1⟩ := coord_angleOf hxz
  have hD1 : ∀ p : R2d, p 0 * x 1 - p 1 * x 0 =
      ‖x‖ * inner ℝ p (Erdos99.unitVec (angleOf x - π / 2)) := by
    intro p
    rw [Erdos99.inner_unitVec, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hx0, hx1]
    ring
  have hD2 : ∀ p : R2d, p 0 * x 1 - p 1 * x 0 =
      -‖x‖ * inner ℝ p (Erdos99.unitVec (angleOf x + π / 2)) := by
    intro p
    rw [Erdos99.inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hx0, hx1]
    ring
  obtain ⟨j₁, hj₁, hs₁⟩ := P.exists_support (angleOf x - π / 2)
  obtain ⟨j₂, hj₂, hs₂⟩ := P.exists_support (angleOf x + π / 2)
  have hg1 : 0 < c j₁ 0 * x 1 - c j₁ 1 * x 0 := by
    rw [hD1, hs₁]
    exact mul_pos hr (hullSupp_pos h0 _)
  have hg2 : c j₂ 0 * x 1 - c j₂ 1 * x 0 < 0 := by
    rw [hD2, hs₂, neg_mul]
    have := mul_pos hr (hullSupp_pos h0 (angleOf x + π / 2))
    linarith
  have hgm : (fun k => c k 0 * x 1 - c k 1 * x 0) m = (fun k => c k 0 * x 1 - c k 1 * x 0) 0 := by
    show c m 0 * x 1 - c m 1 * x 0 = c 0 0 * x 1 - c 0 1 * x 0
    rw [P.c_last]
  obtain ⟨j, hj, hpj, hqj⟩ :=
    exists_turn (g := fun k => c k 0 * x 1 - c k 1 * x 0) hgm hj₁ hj₂ hg1 hg2
  have hp : 0 < c j 0 * x 1 - c j 1 * x 0 := hpj
  have hq : c (j + 1) 0 * x 1 - c (j + 1) 1 * x 0 ≤ 0 := hqj
  have hσ := hullSupp_pos h0 (s (j + 1))
  have hΔ : 0 < c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0 := by
    rcases (P.det_nonneg h0 hj).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [P.det_eq hj] at heq
      have hdiff : inner ℝ (c (j + 1)) (Erdos99.unitVec (s (j + 1) + π / 2)) -
          inner ℝ (c j) (Erdos99.unitVec (s (j + 1) + π / 2)) = 0 := by
        rcases mul_eq_zero.1 heq.symm with h | h
        · linarith
        · exact h
      have hpq : c j = c (j + 1) := eq_of_inner_eq_two (P.inner_eq_next hj) (by linarith)
      rw [hpq] at hp
      linarith
  have hΔne := hΔ.ne'
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (x 0 * c (j + 1) 1 - x 1 * c (j + 1) 0) /
      (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (c j 0 * x 1 - c j 1 * x 0) /
      (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by
    rw [hα]
    apply div_nonneg _ hΔ.le
    linarith
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact (div_pos hp hΔ).le
  have e0 : x 0 = (α • c j + β • c (j + 1)) 0 := by
    rw [hα, hβ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔne]
    ring
  have e1 : x 1 = (α • c j + β • c (j + 1)) 1 := by
    rw [hα, hβ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔne]
    ring
  have hxeq : x = α • c j + β • c (j + 1) := by
    refine PiLp.ext (fun i => ?_)
    fin_cases i
    · exact e0
    · exact e1
  have hin := inner_le_hullSupp hx (s (j + 1))
  rw [hxeq, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← P.inner_eq_next hj,
    P.supp j hj (s (j + 1)) ⟨(P.s_lt j hj).le, le_rfl⟩] at hin
  have hαβ : α + β ≤ 1 := by nlinarith
  exact ⟨j, hj, mem_fanTri hα0 hβ0 hαβ hxeq⟩
theorem planeArea_le (P : IsFanPartition A m s c)
    (h0 : (0 : R2d) ∈ interior (convexHull ℝ (A : Set R2d))) :
    planeArea (convexHull ℝ (A : Set R2d)) ≤
      (1 / 2) * ∫ θ in (0 : ℝ)..(2 * π), (hullSupp A θ ^ 2 - deriv (hullSupp A) θ ^ 2) := by
  rw [P.integral_eq_sum_det]
  have hsub : convexHull ℝ (A : Set R2d) ⊆ ⋃ j ∈ Finset.range m, fanTri (c j) (c (j + 1)) := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := P.cover h0 hx
    exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hxj⟩
  have hnn : ∀ j ∈ Finset.range m, 0 ≤ c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0 :=
    fun j hj => P.det_nonneg h0 (Finset.mem_range.1 hj)
  have hvol : volume (convexHull ℝ (A : Set R2d)) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range m, (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0)) / 2) := by
    calc volume (convexHull ℝ (A : Set R2d))
        ≤ volume (⋃ j ∈ Finset.range m, fanTri (c j) (c (j + 1))) := measure_mono hsub
      _ ≤ ∑ j ∈ Finset.range m, volume (fanTri (c j) (c (j + 1))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ Finset.range m,
            ENNReal.ofReal (|c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0| / 2) :=
          Finset.sum_le_sum (fun j _ => volume_fanTri_le _ _)
      _ = ∑ j ∈ Finset.range m,
            ENNReal.ofReal ((c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0) / 2) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [abs_of_nonneg (hnn j hj)]
      _ = ENNReal.ofReal
            ((∑ j ∈ Finset.range m, (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0)) / 2) := by
          rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg
            (fun j hj => div_nonneg (hnn j hj) zero_le_two)]
  have hb : 0 ≤ (∑ j ∈ Finset.range m, (c j 0 * c (j + 1) 1 - c j 1 * c (j + 1) 0)) / 2 :=
    div_nonneg (Finset.sum_nonneg hnn) zero_le_two
  have h := ENNReal.toReal_le_of_le_ofReal hb hvol
  unfold planeArea
  linarith
end IsFanPartition
end Erdos99Lean
end

section -- E99Hoop.Delaunay.Adm
open scoped EuclideanGeometry
open Real Set MeasureTheory
namespace E99Hoop
noncomputable section
theorem sides_mul_eq {a b c O : R2d} {r : ℝ} (ha : dist a O = r) (hb : dist b O = r) (hc : dist c O = r) :
    dist a b ^ 2 * dist b c ^ 2 * dist c a ^ 2 = 4 * ori a b c ^ 2 * r ^ 2 := by
  have h1 : dist b O ^ 2 = dist a O ^ 2 := by rw [ha, hb]
  have h2 : dist c O ^ 2 = dist a O ^ 2 := by rw [ha, hc]
  rw [← ha]
  simp only [dist_sq_eq, ori_eq] at *
  set p := b 0 - a 0 with hp
  set q := b 1 - a 1 with hq
  set s := c 0 - a 0 with hs
  set t := c 1 - a 1 with ht
  set u := O 0 - a 0 with hu
  set v := O 1 - a 1 with hv
  have e1 : 2 * (u * p + v * q) = p ^ 2 + q ^ 2 := by
    rw [hp, hq, hu, hv]
    linear_combination -h1
  have e2 : 2 * (u * s + v * t) = s ^ 2 + t ^ 2 := by
    rw [hs, ht, hu, hv]
    linear_combination -h2
  have g1 : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = p ^ 2 + q ^ 2 := by rw [hp, hq]; ring
  have g2 : (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 = (p - s) ^ 2 + (q - t) ^ 2 := by rw [hp, hq, hs, ht]; ring
  have g3 : (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 = s ^ 2 + t ^ 2 := by rw [hs, ht]
  have g4 : (a 0 - O 0) ^ 2 + (a 1 - O 1) ^ 2 = u ^ 2 + v ^ 2 := by rw [hu, hv]; ring
  rw [g1, g2, g3, g4]
  have k1 : 2 * (p * t - q * s) * u = t * (p ^ 2 + q ^ 2) - q * (s ^ 2 + t ^ 2) := by
    linear_combination t * e1 - q * e2
  have k2 : 2 * (p * t - q * s) * v = p * (s ^ 2 + t ^ 2) - s * (p ^ 2 + q ^ 2) := by
    linear_combination p * e2 - s * e1
  have k3 : 4 * (p * t - q * s) ^ 2 * (u ^ 2 + v ^ 2) =
      (2 * (p * t - q * s) * u) ^ 2 + (2 * (p * t - q * s) * v) ^ 2 := by ring
  rw [k3, k1, k2]
  ring
theorem four_ori_sq (a b c : R2d) :
    4 * ori a b c ^ 2 = 4 * dist a b ^ 2 * dist c a ^ 2 - (dist a b ^ 2 + dist c a ^ 2 - dist b c ^ 2) ^ 2 := by
  simp only [dist_sq_eq, ori_eq]
  ring
theorem Admissible.three_le {p q r : R2d} (h : Admissible p q r) : 3 ≤ 4 * ori p q r ^ 2 := by
  obtain ⟨h1, h2, h3, O, ρ, hρ, hp, hq, hr⟩ := h
  have hρ0 : 0 ≤ ρ := by rw [← hp]; exact dist_nonneg
  have e1 := sides_mul_eq hp hq hr
  have e2 := four_ori_sq p q r
  have x1 : 1 ≤ dist p q ^ 2 := one_le_pow₀ h1
  have y1 : 1 ≤ dist q r ^ 2 := one_le_pow₀ h2
  have z1 : 1 ≤ dist r p ^ 2 := one_le_pow₀ h3
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ
  generalize dist p q ^ 2 = x at *
  generalize dist q r ^ 2 = y at *
  generalize dist r p ^ 2 = z at *
  have hD : x * y * z ≤ 4 * ori p q r ^ 2 := by
    rw [e1]
    have := mul_le_mul_of_nonneg_left hρ2 (by positivity : 0 ≤ 4 * ori p q r ^ 2)
    linarith
  have key : ∀ x y z D : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ z → x ≤ z → y ≤ z → x * y * z ≤ D → D = 4 * x * y - (x + y - z) ^ 2 → 3 ≤ D := by
    intro x y z D hx hy hz hxz hyz h1 h2
    have hxy : 1 ≤ x * y := by nlinarith
    rcases le_or_gt 3 z with h3 | h3
    · nlinarith
    · have m1 : 4 * 1 * y - (1 + y - z) ^ 2 ≤ 4 * x * y - (x + y - z) ^ 2 := by nlinarith
      have m2 : 4 * 1 * 1 - (1 + 1 - z) ^ 2 ≤ 4 * 1 * y - (1 + y - z) ^ 2 := by nlinarith
      nlinarith
  rcases le_total x y with a1 | a1 <;> rcases le_total y z with a2 | a2 <;> rcases le_total x z with a3 | a3
  · exact key x y z _ x1 y1 z1 a3 a2 hD (by rw [e2]; ring)
  · exact key x y z _ x1 y1 z1 (a1.trans a2) a2 hD (by rw [e2]; ring)
  · exact key x z y _ x1 z1 y1 a1 a2 (by linarith) (by rw [e2])
  · exact key x z y _ x1 z1 y1 a1 a2 (by linarith) (by rw [e2])
  · exact key x y z _ x1 y1 z1 a3 a2 hD (by rw [e2]; ring)
  · exact key y z x _ y1 z1 x1 a1 a3 (by linarith) (by rw [e2]; ring)
  · exact key x y z _ x1 y1 z1 a3 (a1.trans a3) hD (by rw [e2]; ring)
  · exact key y z x _ y1 z1 x1 a1 a3 (by linarith) (by rw [e2]; ring)
theorem Admissible.le_triArea {p q r : R2d} (h : Admissible p q r) : √3 / 4 ≤ triArea p q r := by
  have h1 := h.three_le
  rw [triArea_eq_ori]
  have h2 : √3 ≤ 2 * |ori p q r| := by
    apply Real.sqrt_le_iff.2
    constructor
    · positivity
    · rw [mul_pow, sq_abs]
      linarith
  linarith
theorem AdmissibleF.le_triVol {T : Finset R2d} (h : AdmissibleF T) : √3 / 4 ≤ triVol T := by
  obtain ⟨p, q, r, hT, hA⟩ := h
  rw [triVol_eq hT]
  exact hA.le_triArea
theorem AdmissibleF.exF_nonneg {T : Finset R2d} (h : AdmissibleF T) : 0 ≤ exF T := sub_nonneg.2 h.le_triVol
theorem AdmissibleF.dist_le_two {T : Finset R2d} (h : AdmissibleF T) {s t : R2d} (hs : s ∈ T) (ht : t ∈ T) : dist s t ≤ 2 := by
  obtain ⟨p, q, r, hT, -, -, -, O, ρ, hρ, hp, hq, hr⟩ := h
  have key : ∀ x ∈ T, dist x O ≤ 1 := by
    intro x hx
    rw [← Finset.mem_coe, hT] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  have := dist_triangle_right s t O
  linarith [key s hs, key t ht]
theorem AdmissibleF.dist_le_two_of_mem {T : Finset R2d} (h : AdmissibleF T) {x y : R2d} (hx : x ∈ convexHull ℝ (T : Set R2d))
    (hy : y ∈ convexHull ℝ (T : Set R2d)) : dist x y ≤ 2 := by
  obtain ⟨p, q, r, hT, -, -, -, O, ρ, hρ, hp, hq, hr⟩ := h
  have key : convexHull ℝ (T : Set R2d) ⊆ Metric.closedBall O 1 := by
    refine convexHull_min (fun x hx => ?_) (convex_closedBall O 1)
    rw [Metric.mem_closedBall]
    rw [hT] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  have := dist_triangle_right x y O
  have h1 := Metric.mem_closedBall.1 (key hx)
  have h2 := Metric.mem_closedBall.1 (key hy)
  linarith
theorem DTri.admissible {Y T : Finset R2d} (hT : DTri Y T) (hs : Sep (Y : Set R2d)) {O : R2d} {r : ℝ} (hO : ∀ t ∈ T, dist t O = r)
    (hr : r ≤ 1) : AdmissibleF T := by
  obtain ⟨a, b, c, h⟩ := hT.exists_triOf
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have m : ∀ t ∈ T, t ∈ (Y : Set R2d) := fun t ht => Finset.mem_coe.2 (hT.sub ht)
  exact ⟨a, b, c, h.1, hs a (m _ h.ha) b (m _ h.hb) hab, hs b (m _ h.hb) c (m _ h.hc) hbc, hs c (m _ h.hc) a (m _ h.ha) hca, O, r, hr,
    hO a h.ha, hO b h.hb, hO c h.hc⟩
theorem DTri.radius_le_one_of_cover {Y T : Finset R2d} (hT : DTri Y T) {O z : R2d} {r : ℝ} (hO : ∀ t ∈ T, dist t O = r)
    (hz : z ∈ convexHull ℝ (T : Set R2d)) (hcov : ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ Y, dist x y ≤ 1) : r ≤ 1 := by
  by_contra hr
  rw [not_le] at hr
  have hzO : dist z O ≤ r := by
    have : convexHull ℝ (T : Set R2d) ⊆ Metric.closedBall O r :=
      convexHull_min (fun q hq => by rw [Metric.mem_closedBall]; exact (hO q hq).le) (convex_closedBall O r)
    exact this hz
  rcases le_or_gt (dist z O) (11 / 10) with h1 | h1
  · obtain ⟨y, hy, hd⟩ := hcov O (by rw [dist_comm]; exact h1)
    have := hT.2 O r hO y hy
    rw [dist_comm] at this
    linarith
  · have hpos : 0 < dist z O := by linarith
    set l := 11 / 10 / dist z O with hl
    have hl0 : 0 < l := by positivity
    have hl1 : l < 1 := (div_lt_one hpos).2 h1
    set x := z + l • (O - z) with hx
    have e1 : dist x z = 11 / 10 := by
      rw [hx, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl0.le, ← dist_eq_norm, dist_comm, hl,
        div_mul_cancel₀ _ hpos.ne']
    have e2 : dist x O = dist z O - 11 / 10 := by
      have : x - O = (1 - l) • (z - O) := by rw [hx]; module
      rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, sub_mul, one_mul, hl,
        div_mul_cancel₀ _ hpos.ne']
    obtain ⟨y, hy, hd⟩ := hcov x e1.le
    have h2 := hT.2 O r hO y hy
    have h3 := dist_triangle_left y O x
    linarith
theorem exists_frontier {K : Set R2d} {x o : R2d} (hx : x ∈ interior K) (ho : o ∉ closure K) : ∃ y ∈ segment ℝ x o, y ∈ frontier K := by
  by_contra hcon
  push Not at hcon
  have hp : IsPreconnected (segment ℝ x o) := (convex_segment x o).isPreconnected
  obtain ⟨w, -, hw1, hw2⟩ := hp (interior K) (closure K)ᶜ isOpen_interior isClosed_closure.isOpen_compl
    (fun y hy => by
      by_cases h1 : y ∈ interior K
      · exact Or.inl h1
      · exact Or.inr fun h2 => hcon y hy ⟨h2, h1⟩)
    ⟨x, left_mem_segment ℝ x o, hx⟩ ⟨o, right_mem_segment ℝ x o, ho⟩
  exact hw2 (subset_closure (interior_subset hw1))
theorem exists_inner_eq (f : R2d →L[ℝ] ℝ) : ∃ n : R2d, ∀ v, f v = inner ℝ n v :=
  ⟨(InnerProductSpace.toDual ℝ R2d).symm f, fun v => by rw [InnerProductSpace.toDual_symm_apply]⟩
theorem chord_width {α β k N w : ℝ} (hN : 0 < N) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (ha : w ≤ α ^ 2 * N) (hb : w ≤ β ^ 2 * N)
    (hy : ((1 - k) * α + k * β) ^ 2 * N < w) : 4 * w ≤ (α - β) ^ 2 * N := by
  have hw : 0 < w := lt_of_le_of_lt (by positivity) hy
  have hsq : w ^ 2 ≤ (α * β * N) ^ 2 := by
    have := mul_le_mul ha hb hw.le (by positivity)
    calc w ^ 2 = w * w := by ring
      _ ≤ α ^ 2 * N * (β ^ 2 * N) := this
      _ = (α * β * N) ^ 2 := by ring
  rcases le_or_gt 0 (α * β * N) with h | h
  · exfalso
    have h1 : w ≤ α * β * N := (sq_le_sq₀ hw.le h).1 hsq
    have h2 : w ≤ ((1 - k) * α + k * β) ^ 2 * N := by
      have e : ((1 - k) * α + k * β) ^ 2 * N =
          (1 - k) ^ 2 * (α ^ 2 * N) + k ^ 2 * (β ^ 2 * N) + 2 * ((1 - k) * k) * (α * β * N) := by ring
      have p1 := mul_le_mul_of_nonneg_left ha (sq_nonneg (1 - k))
      have p2 := mul_le_mul_of_nonneg_left hb (sq_nonneg k)
      have p3 := mul_le_mul_of_nonneg_left h1 (by have := mul_nonneg (sub_nonneg.2 hk1) hk0; positivity : 0 ≤ 2 * ((1 - k) * k))
      rw [e]
      linarith
    linarith
  · have h1 : w ≤ -(α * β * N) := by
      rw [← neg_sq (α * β * N)] at hsq
      exact (sq_le_sq₀ hw.le (by linarith)).1 hsq
    have e : (α - β) ^ 2 * N = α ^ 2 * N + β ^ 2 * N - 2 * (α * β * N) := by ring
    rw [e]
    linarith
theorem not_three_in_half {m a b c : R2d} {w : ℝ} (hw : 4 * w ≤ 1) (ha : dist a m ^ 2 ≤ w) (hb : dist b m ^ 2 ≤ w)
    (hc : dist c m ^ 2 ≤ w) (hab : 1 ≤ dist a b) (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a) : False := by
  have key : ∀ p q : R2d, dist p m ^ 2 ≤ w → dist q m ^ 2 ≤ w → 1 ≤ dist p q → p 0 + q 0 = 2 * m 0 ∧ p 1 + q 1 = 2 * m 1 := by
    intro p q hp hq hpq
    have h1 : 1 ≤ dist p q ^ 2 := one_le_pow₀ hpq
    rw [dist_sq_eq] at hp hq h1
    have h2 : (p 0 + q 0 - 2 * m 0) ^ 2 + (p 1 + q 1 - 2 * m 1) ^ 2 ≤ 0 := by linarith
    have h3 : (p 0 + q 0 - 2 * m 0) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (p 1 + q 1 - 2 * m 1)]) (sq_nonneg _)
    have h4 : (p 1 + q 1 - 2 * m 1) ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (p 0 + q 0 - 2 * m 0)]) (sq_nonneg _)
    exact ⟨by linarith [pow_eq_zero_iff two_ne_zero |>.1 h3], by linarith [pow_eq_zero_iff two_ne_zero |>.1 h4]⟩
  obtain ⟨p1, p2⟩ := key a b ha hb hab
  obtain ⟨q1, q2⟩ := key c a hc ha hca
  have : b = c := ext2 (by linarith) (by linarith)
  rw [this, dist_self] at hbc
  linarith
theorem DTri.center_mem_of_short_sides {Y T : Finset R2d} (hT : DTri Y T) (hs : Sep (Y : Set R2d))
    (hside : ∀ x ∈ frontier (convexHull ℝ (Y : Set R2d)), ∃ a ∈ Y, ∃ b ∈ Y, x ∈ segment ℝ a b ∧ dist a b ≤ 1) {O : R2d} {r : ℝ}
    (hO : ∀ t ∈ T, dist t O = r) : O ∈ convexHull ℝ (Y : Set R2d) := by
  by_contra hOK
  obtain ⟨a, b, c, hT0⟩ := hT.exists_triOf
  set K := convexHull ℝ (Y : Set R2d) with hKdef
  have hK : Convex ℝ K := convex_convexHull ℝ _
  have hKcl : IsClosed K := Y.finite_toSet.isClosed_convexHull ℝ
  have hTK : convexHull ℝ (T : Set R2d) ⊆ K := convexHull_mono (by exact_mod_cast hT.sub)
  have hr : 0 ≤ r := by rw [← hO a hT0.ha]; exact dist_nonneg
  obtain ⟨x, hx⟩ := hT0.int_nonempty
  have hxO : dist x O < r := by
    by_contra hge
    have h1 := hT0.eq_corner hO hr (interior_subset hx) (not_lt.1 hge)
    obtain ⟨p, q, h2⟩ := exists_triOf_first hT0 h1
    have h3 := (h2.mem_int.1 hx).1
    simp at h3
  have hxK : x ∈ interior K := interior_mono hTK hx
  obtain ⟨y, hyseg, hyF⟩ := exists_frontier hxK (o := O) (by rwa [hKcl.closure_eq])
  obtain ⟨f, hf1, hf2⟩ := exists_support hK ⟨x, hxK⟩ (v := y) hyF.2
  obtain ⟨n, hn⟩ := exists_inner_eq f
  obtain ⟨s, l, hs0, hl0, hsl, hy⟩ := hyseg
  have hfx := hf2 x hxK
  have hfy : f y = s * f x + l * f O := by rw [← hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hlpos : 0 < l := by
    rcases hl0.eq_or_lt with h | h
    · exfalso
      rw [← h, zero_mul, add_zero] at hfy
      have : s = 1 := by linarith
      rw [this, one_mul] at hfy
      linarith
    · exact h
  have hfO : f O < f y := by
    by_contra hge
    rw [not_lt] at hge
    have e1 := mul_le_mul_of_nonneg_left hge hl0
    have e2 : s * f y ≤ s * f x := mul_le_mul_of_nonneg_left hfx.le hs0
    have e3 : s * f y + l * f y = f y := by rw [← add_mul, hsl, one_mul]
    have e4 : s * f x = s * f y := by linarith
    rcases hs0.eq_or_lt with h | h
    ·
      have hl1 : l = 1 := by linarith
      rw [← h, hl1, zero_smul, one_smul, zero_add] at hy
      exact hOK (by rw [hy]; exact hKcl.frontier_subset hyF)
    · have := mul_lt_mul_of_pos_left hfx h
      linarith
  have hyO : dist y O < r := by
    have : dist y O = s * dist x O := by
      have e : y - O = s • (x - O) := by
        rw [← hy]
        obtain rfl : l = 1 - s := by linarith
        module
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hs0, ← dist_eq_norm]
    rw [this]
    have h1 : s * dist x O ≤ 1 * dist x O := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    linarith
  obtain ⟨u, hu, v, hv, ⟨s', k, hs', hk, hsk, hyuv⟩, huv⟩ := hside y hyF
  have hsub : ∀ p ∈ Y, p ∈ K := fun p hp => subset_convexHull ℝ _ (Finset.mem_coe.2 hp)
  have hfu := hf1 u (hsub u hu)
  have hfv := hf1 v (hsub v hv)
  have hOu := hT.2 O r hO u hu
  have hOv := hT.2 O r hO v hv
  have hfy' : f y = s' * f u + k * f v := by rw [← hyuv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hsum : s' * (f u - f y) + k * (f v - f y) = 0 := by
    have : s' * f y + k * f y = f y := by rw [← add_mul, hsk, one_mul]
    linarith
  have z1 : s' * (f u - f y) = 0 := le_antisymm (by linarith [mul_nonneg hk (sub_nonneg.2 hfv)]) (mul_nonneg hs' (sub_nonneg.2 hfu))
  have z2 : k * (f v - f y) = 0 := by linarith
  have hs1 : s' ≠ 0 := by
    rintro rfl
    have hk1 : k = 1 := by linarith
    rw [hk1, zero_smul, one_smul, zero_add] at hyuv
    rw [← hyuv] at hyO
    linarith
  have hk1 : k ≠ 0 := by
    rintro rfl
    have hs1 : s' = 1 := by linarith
    rw [hs1, zero_smul, one_smul, add_zero] at hyuv
    rw [← hyuv] at hyO
    linarith
  have fu : f u = f y := by linarith [(mul_eq_zero.1 z1).resolve_left hs1]
  have fv : f v = f y := by linarith [(mul_eq_zero.1 z2).resolve_left hk1]
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [hn, hn, inner_zero_left, inner_zero_left] at hfO
    exact lt_irrefl _ hfO
  set N := ‖n‖ ^ 2 with hN
  have hNpos : 0 < N := by
    have := norm_pos_iff.2 hn0
    positivity
  set g := f y - f O with hg
  have hgpos : 0 < g := by linarith
  set m := O + (g / N) • n with hm
  have hNe : N = n 0 ^ 2 + n 1 ^ 2 := norm_sq_eq n
  have hfe : ∀ p, f p = n 0 * p 0 + n 1 * p 1 := fun p => by rw [hn, inner_eq]
  have dm : ∀ p, dist p m ^ 2 = dist p O ^ 2 - 2 * (g / N) * (f p - f O) + g ^ 2 / N := by
    intro p
    have h1 : (g / N) ^ 2 * N = g ^ 2 / N := by field_simp
    rw [← h1, dist_sq_eq, dist_sq_eq, hm, hfe, hfe]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hNe]
    ring
  have hfm : f m = f y := by
    rw [hm, map_add, map_smul, smul_eq_mul, hn n, real_inner_self_eq_norm_sq, ← hN, div_mul_cancel₀ _ hNpos.ne', hg]
    ring
  have hgg : 2 * (g / N) * g = 2 * (g ^ 2 / N) := by ring
  have online : ∀ p, f p = f y → dist p m ^ 2 = dist p O ^ 2 - g ^ 2 / N := by
    intro p hp
    rw [dm, hp, ← hg, hgg]
    ring
  set w := r ^ 2 - g ^ 2 / N with hw
  have corner : ∀ t ∈ T, dist t m ^ 2 ≤ w := by
    intro t ht
    have h1 := hf1 t (hsub t (hT.sub ht))
    have h2 : 2 * (g / N) * g ≤ 2 * (g / N) * (f t - f O) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [dm, hO t ht]
    linarith
  have hpar : ∀ p, f p = f y → ∃ α : ℝ, p = m + α • J n := by
    intro p hp
    have h1 : cross (J n) (p - m) = 0 := by
      have h2 : f (p - m) = 0 := by rw [map_sub, hp, hfm, sub_self]
      rw [hfe] at h2
      simp only [cross, J_zero_coord, J_one_coord]
      linarith
    have hJ : J n ≠ 0 := by
      intro h0
      apply hn0
      rw [← norm_eq_zero, ← norm_J, h0, norm_zero]
    obtain ⟨α, hα⟩ := exists_smul_of_cross hJ h1
    exact ⟨α, by rw [← hα]; abel⟩
  obtain ⟨α, hα⟩ := hpar u fu
  obtain ⟨β, hβ⟩ := hpar v fv
  have dJ : ∀ γ δ : ℝ, dist (m + γ • J n) (m + δ • J n) ^ 2 = (γ - δ) ^ 2 * N := by
    intro γ δ
    have e : m + γ • J n - (m + δ • J n) = (γ - δ) • J n := by module
    rw [dist_eq_norm, e, norm_smul, mul_pow, norm_J, Real.norm_eq_abs, sq_abs]
  have dJ0 : ∀ γ : ℝ, dist (m + γ • J n) m ^ 2 = γ ^ 2 * N := by
    intro γ
    have := dJ γ 0
    rwa [zero_smul, add_zero, sub_zero] at this
  have hyαβ : y = m + ((1 - k) * α + k * β) • J n := by
    rw [← hyuv, hα, hβ]
    obtain rfl : s' = 1 - k := by linarith
    module
  have w1 : w ≤ α ^ 2 * N := by
    rw [← dJ0, ← hα, online u fu, hw]
    gcongr
  have w2 : w ≤ β ^ 2 * N := by
    rw [← dJ0, ← hβ, online v fv, hw]
    gcongr
  have w3 : ((1 - k) * α + k * β) ^ 2 * N < w := by
    rw [← dJ0, ← hyαβ, online y rfl, hw]
    have := dist_nonneg (x := y) (y := O)
    gcongr
  have w4 := chord_width hNpos hk (by linarith) w1 w2 w3
  rw [← dJ, ← hα, ← hβ] at w4
  have w5 : dist u v ^ 2 ≤ 1 := pow_le_one₀ dist_nonneg huv
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos hT0.2
  have mem : ∀ t ∈ T, t ∈ (Y : Set R2d) := fun t ht => Finset.mem_coe.2 (hT.sub ht)
  exact not_three_in_half (by linarith) (corner a hT0.ha) (corner b hT0.hb) (corner c hT0.hc)
    (hs a (mem _ hT0.ha) b (mem _ hT0.hb) hab) (hs b (mem _ hT0.hb) c (mem _ hT0.hc) hbc) (hs c (mem _ hT0.hc) a (mem _ hT0.ha) hca)
theorem DTri.admissible_of_short_sides {Y T : Finset R2d} (hT : DTri Y T) (hs : Sep (Y : Set R2d))
    (hside : ∀ x ∈ frontier (convexHull ℝ (Y : Set R2d)), ∃ a ∈ Y, ∃ b ∈ Y, x ∈ segment ℝ a b ∧ dist a b ≤ 1)
    (hcov : ∀ x ∈ convexHull ℝ (Y : Set R2d), ∃ y ∈ Y, dist x y ≤ 1) :
    AdmissibleF T ∧ ∃ (O : R2d) (r : ℝ), O ∈ convexHull ℝ (Y : Set R2d) ∧ r ≤ 1 ∧ ∀ t ∈ T, dist t O = r := by
  obtain ⟨a, b, c, hT0⟩ := hT.exists_triOf
  obtain ⟨O, r, -, hO⟩ := hT0.circum
  have h1 := hT.center_mem_of_short_sides hs hside hO
  obtain ⟨y, hy, hd⟩ := hcov O h1
  have h2 := hT.2 O r hO y hy
  rw [dist_comm] at h2
  exact ⟨hT.admissible hs hO (h2.trans hd), O, r, h1, h2.trans hd, hO⟩
theorem IsDelaunay.admissible_of_short_sides {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) (hs : Sep (Y : Set R2d))
    (hside : ∀ x ∈ frontier (convexHull ℝ (Y : Set R2d)), ∃ a ∈ Y, ∃ b ∈ Y, x ∈ segment ℝ a b ∧ dist a b ≤ 1)
    (hcov : ∀ x ∈ convexHull ℝ (Y : Set R2d), ∃ y ∈ Y, dist x y ≤ 1) : (∀ T ∈ 𝒯, AdmissibleF T) ∧ 0 ≤ Ex 𝒯 := by
  have h1 : ∀ T ∈ 𝒯, AdmissibleF T := fun T hT => ((h.dtri hT).admissible_of_short_sides hs hside hcov).1
  exact ⟨h1, Finset.sum_nonneg fun T hT => (h1 T hT).exF_nonneg⟩
end
end E99Hoop
end

section -- E99Hoop.Interfaces.WallCosts
open scoped EuclideanGeometry ENNReal
open Real MeasureTheory
namespace E99Hoop
noncomputable section
def cell (τ : ℝ) (p : R2d) : Set R2d :=
  convexHull ℝ {p, p + e τ, p + (e τ + e (τ + π / 3))} ∪ convexHull ℝ {p, p + e (τ + π / 3), p + (e τ + e (τ + π / 3))}
theorem cross_basis (τ : ℝ) : cross (e τ) (e (τ + π / 3)) = √3 / 2 := by
  rw [cross_e_e, add_sub_cancel_left, Real.sin_pi_div_three]
theorem volume_cell (τ : ℝ) (p : R2d) : volume (cell τ p) ≤ ENNReal.ofReal (√3 / 2) := by
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h1 : triArea p (p + e τ) (p + (e τ + e (τ + π / 3))) = √3 / 4 := by
    rw [triArea, add_sub_cancel_left, add_sub_cancel_left, cross_add_right, cross_self, zero_add, cross_basis, abs_of_nonneg (by positivity)]
    ring
  have h2 : triArea p (p + e (τ + π / 3)) (p + (e τ + e (τ + π / 3))) = √3 / 4 := by
    rw [triArea, add_sub_cancel_left, add_sub_cancel_left, cross_add_right, cross_self, add_zero, cross_swap, cross_basis, abs_neg,
      abs_of_nonneg (by positivity)]
    ring
  refine (measure_union_le _ _).trans ?_
  rw [volume_convexHull_tri, volume_convexHull_tri, h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem measurableSet_cell (τ : ℝ) (p : R2d) : MeasurableSet (cell τ p) := by
  refine MeasurableSet.union ?_ ?_ <;> exact (Set.Finite.isCompact_convexHull ℝ (Set.toFinite _)).isClosed.measurableSet
theorem dist_of_mem_cell {τ : ℝ} {p z : R2d} (hz : z ∈ cell τ p) : dist z p ≤ 2 := by
  have h2 : ‖e τ + e (τ + π / 3)‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_e, norm_e]; norm_num)
  have key : ∀ α : ℝ, convexHull ℝ {p, p + e α, p + (e τ + e (τ + π / 3))} ⊆ Metric.closedBall p 2 := by
    intro α
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro q (rfl | rfl | rfl)
    · simp
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_e]
      norm_num
    · rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  rcases hz with hz | hz
  · exact key _ hz
  · exact key _ hz
theorem exists_cell (τ : ℝ) (o z : R2d) : ∃ p ∈ unitLattice τ o, z ∈ cell τ p := by
  set u := e τ with hu
  set v := e (τ + π / 3) with hv
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hD : cross u v = √3 / 2 := cross_basis τ
  set s := cross (z - o) v / (√3 / 2) with hs
  set t := cross u (z - o) / (√3 / 2) with ht
  have hz : z = o + (s • u + t • v) := by
    have h1 : cross u v • (z - o) = cross (z - o) v • u + cross u (z - o) • v := by
      apply ext2 <;> simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring
    rw [hD] at h1
    have h2 : z - o = s • u + t • v := by
      have h4 : z - o = (√3 / 2)⁻¹ • ((√3 / 2) • (z - o)) := (inv_smul_smul₀ (by positivity) _).symm
      rw [h1, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div] at h4
      exact h4
    rw [← h2]
    abel
  set α := Int.fract s with hα
  set β := Int.fract t with hβ
  have hα0 := Int.fract_nonneg s
  have hα1 := (Int.fract_lt_one s).le
  have hβ0 := Int.fract_nonneg t
  have hβ1 := (Int.fract_lt_one t).le
  refine ⟨o + ((⌊s⌋ : ℝ) • u + (⌊t⌋ : ℝ) • v), ⟨⌊s⌋, ⌊t⌋, rfl⟩, ?_⟩
  set p := o + ((⌊s⌋ : ℝ) • u + (⌊t⌋ : ℝ) • v) with hp
  have hzp : z = p + (α • u + β • v) := by
    have h1 : s = ⌊s⌋ + α := (Int.floor_add_fract s).symm
    have h2 : t = ⌊t⌋ + β := (Int.floor_add_fract t).symm
    rw [hz, hp]
    nth_rewrite 1 [h1]
    nth_rewrite 1 [h2]
    module
  have comb : ∀ (q : R2d) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b ≤ 1 → z = p + (a • q + b • (u + v)) → z ∈ convexHull ℝ {p, p + q, p + (u + v)} := by
    intro q a b ha hb hab h
    have hc : Convex ℝ (convexHull ℝ ({p, p + q, p + (u + v)} : Set R2d)) := convex_convexHull ℝ _
    have m1 : p ∈ convexHull ℝ ({p, p + q, p + (u + v)} : Set R2d) := subset_convexHull ℝ _ (by simp)
    have m2 : p + q ∈ convexHull ℝ ({p, p + q, p + (u + v)} : Set R2d) := subset_convexHull ℝ _ (by simp)
    have m3 : p + (u + v) ∈ convexHull ℝ ({p, p + q, p + (u + v)} : Set R2d) := subset_convexHull ℝ _ (by simp)
    have h4 := hc.sum_mem (t := Finset.univ) (w := ![1 - a - b, a, b]) (z := ![p, p + q, p + (u + v)])
      (by intro i _; fin_cases i <;> simp <;> linarith) (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) (by intro i _; fin_cases i <;> simpa)
    convert h4 using 1
    rw [h, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  rcases le_total β α with h | h
  · exact Or.inl (comb u (α - β) β (by linarith) hβ0 (by linarith) (by rw [hzp]; module))
  · exact Or.inr (comb v (β - α) α (by linarith) hα0 (by linarith) (by rw [hzp]; module))
theorem mp_coords : MeasurePreserving (fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2d)) volume volume := by
  have h := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have h2 : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2d)) = (WithLp.toLp 2) ∘ ⇑(MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
    funext p
    apply ext2 <;> rfl
  rw [h2]
  exact h
theorem strip_finite {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (s N D : ℝ) : (strip X s N D).Finite := by
  have hb : Bornology.IsBounded {p : R2d | s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1 ∧ p 1 ≤ 0} := by
    refine (Metric.isBounded_closedBall (x := (0 : R2d)) (r := |s| + |N| + |D|)).subset ?_
    rintro p ⟨h1, h2, h3, h4⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h5 : |p 0| ≤ |s| + |N| := abs_le.2 ⟨by linarith [neg_abs_le s, abs_nonneg N], by linarith [le_abs_self s, le_abs_self N]⟩
    have h6 : |p 1| ≤ |D| := abs_le.2 ⟨by linarith [le_abs_self D], by linarith [abs_nonneg D]⟩
    have h7 : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
      rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
    have h8 := abs_le_of_sq_le_sq' h7 (by positivity)
    linarith [h8.2]
  refine (hs.finite_inter hb).subset ?_
  rintro p ⟨hp, h1, h2, h3⟩
  exact ⟨hp, h1, h2, h3, hy p hp⟩
theorem ramp_sum_ge {τ : ℝ} {o : R2d} {X : Set R2d} {T K N : ℝ} (h : IsWallBelow (unitLattice τ o) X T) (hK : 5 ≤ K) :
    (N - 5) * ((K - 5) ^ 2 / (2 * K)) ≤ √3 / 2 * ∑ᶠ p ∈ strip X 0 N (T + K), ramp T K (-p 1) := by
  have hK0 : 0 < K := by linarith
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hfin := strip_finite h.1 h.2.1 0 N (T + K)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  set S := hfin.toFinset with hS
  set A : Set R2d := {z | 2 ≤ z 0 ∧ z 0 ≤ N - 3 ∧ -(T + K - 2) ≤ z 1 ∧ z 1 ≤ -(T + 3)} with hA
  set G : ℝ → ℝ := fun y => (K - 2 + y + T) / K with hG
  have hGm : Measurable G := by fun_prop
  have c0 : Continuous fun z : R2d => z 0 := by fun_prop
  have c1 : Continuous fun z : R2d => z 1 := by fun_prop
  have hAm : MeasurableSet A := by
    refine (measurableSet_le measurable_const c0.measurable).inter ((measurableSet_le c0.measurable measurable_const).inter
      ((measurableSet_le measurable_const c1.measurable).inter (measurableSet_le c1.measurable measurable_const)))
  have up : ∫⁻ z in A, ENNReal.ofReal (G (z 1)) ≤ ENNReal.ofReal (√3 / 2 * ∑ p ∈ S, ramp T K (-p 1)) := by
    calc ∫⁻ z in A, ENNReal.ofReal (G (z 1))
        ≤ ∫⁻ z in A, ∑ p ∈ S, (cell τ p).indicator (fun _ => ENNReal.ofReal (ramp T K (-p 1))) z := by
          refine setLIntegral_mono' hAm fun z hz => ?_
          obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
          obtain ⟨p, hp, hzp⟩ := exists_cell τ o z
          have hd := dist_of_mem_cell hzp
          have hd2 : (z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2 ≤ 2 ^ 2 := by
            rw [← dist_sq_eq]
            exact pow_le_pow_left₀ dist_nonneg hd 2
          have d0 := abs_le.1 (abs_le_of_sq_le_sq (a := z 0 - p 0) (b := 2) (by nlinarith [sq_nonneg (z 1 - p 1)]) (by norm_num))
          have d1 := abs_le.1 (abs_le_of_sq_le_sq (a := z 1 - p 1) (b := 2) (by nlinarith [sq_nonneg (z 0 - p 0)]) (by norm_num))
          have hpX : p ∈ X := (h.2.2 p (by linarith [d1.1])).2 hp
          have hpS : p ∈ S := by
            rw [hS, Set.Finite.mem_toFinset]
            exact ⟨hpX, by linarith [d0.2], by linarith [d0.1], by linarith [d1.2]⟩
          refine le_trans ?_ (Finset.single_le_sum (f := fun p => (cell τ p).indicator (fun _ => ENNReal.ofReal (ramp T K (-p 1))) z)
            (fun _ _ => zero_le) hpS)
          rw [Set.indicator_of_mem hzp]
          refine ENNReal.ofReal_le_ofReal ((le_min ?_ ?_).trans (le_max_right _ _))
          · rw [hG, div_le_one hK0]
            linarith
          · exact div_le_div_of_nonneg_right (by linarith [d1.1]) hK0.le
      _ ≤ ∫⁻ z, ∑ p ∈ S, (cell τ p).indicator (fun _ => ENNReal.ofReal (ramp T K (-p 1))) z := setLIntegral_le_lintegral _ _
      _ = ∑ p ∈ S, ENNReal.ofReal (ramp T K (-p 1)) * volume (cell τ p) := by
          rw [lintegral_finsetSum _ fun p _ => measurable_const.indicator (measurableSet_cell τ p)]
          exact Finset.sum_congr rfl fun p _ => lintegral_indicator_const (measurableSet_cell τ p) _
      _ ≤ ∑ p ∈ S, ENNReal.ofReal (√3 / 2 * ramp T K (-p 1)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [mul_comm (√3 / 2), ENNReal.ofReal_mul (ramp_nonneg _ _ _)]
          exact mul_le_mul_right (volume_cell τ p) _
      _ = ENNReal.ofReal (√3 / 2 * ∑ p ∈ S, ramp T K (-p 1)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (by positivity) (ramp_nonneg _ _ _), Finset.mul_sum]
  have low : ∫⁻ z in A, ENNReal.ofReal (G (z 1)) = ENNReal.ofReal ((N - 5) * ((K - 5) ^ 2 / (2 * K))) := by
    have hpre : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2d)) ⁻¹' A = Set.Icc 2 (N - 3) ×ˢ Set.Icc (-(T + K - 2)) (-(T + 3)) := by
      ext p
      change (2 ≤ p.1 ∧ p.1 ≤ N - 3 ∧ -(T + K - 2) ≤ p.2 ∧ p.2 ≤ -(T + 3)) ↔ _
      rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
      tauto
    have e1 := mp_coords.setLIntegral_comp_preimage hAm (f := fun z : R2d => ENNReal.ofReal (G (z 1))) (hGm.comp c1.measurable).ennreal_ofReal
    rw [← e1, hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
    have e2 : ∫⁻ y in Set.Icc (-(T + K - 2)) (-(T + 3)), ENNReal.ofReal (G y) = ENNReal.ofReal ((K - 5) ^ 2 / (2 * K)) := by
      have hle : -(T + K - 2) ≤ -(T + 3) := by linarith
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (K - 2 + y + T) ^ 2 / (2 * K))]
        · field_simp
          ring
        · intro y _
          have h5 : HasDerivAt (fun y : ℝ => K - 2 + y + T) 1 y := ((hasDerivAt_id y).const_add (K - 2)).add_const T
          refine ((h5.pow 2).div_const (2 * K)).congr_deriv ?_
          rw [hG]
          field_simp
          norm_num
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        exact div_nonneg (by linarith [hy.1]) hK0.le
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [lintegral_const, e2, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [low] at up
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _))).1 up
theorem costLE_of_wall {τ : ℝ} {o : R2d} {X : Set R2d} {T : ℝ} (h : IsWallBelow (unitLattice τ o) X T) (hT : 0 ≤ T) :
    CostLE (unitLattice τ o) X (T + 9) := by
  intro δ hδ M
  set K := max M 5 with hK
  have hK5 : 5 ≤ K := le_max_right _ _
  have hP : 0 < T + K + 1 := by linarith
  set N := max M 5 * (T + K + 1) with hNdef
  have hN1 : 5 * (T + K + 1) ≤ N := mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le
  have hN5 : 5 ≤ N := by linarith
  refine ⟨T, K, 0, N, hT, by linarith, by linarith, le_max_left _ _, mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le, h, ?_⟩
  have h1 := ramp_sum_ge (N := N) h hK5
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h4 : K / 2 - 5 ≤ (K - 5) ^ 2 / (2 * K) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ N - 5 by linarith)
  unfold stretchCost
  nlinarith [mul_nonneg hδ.le (show 0 ≤ N by linarith), mul_le_mul_of_nonneg_left h3 (show 0 ≤ N by linarith)]
theorem wallCosts_nonempty (τ : ℝ) : (wallCosts τ).Nonempty := by
  have h : IsWallBelow (unitLattice τ 0) {p | p ∈ unitLattice τ 0 ∧ p 1 ≤ 0} 0 :=
    ⟨(sep_unitLattice τ 0).mono fun p hp => hp.1, fun p hp => hp.2, fun p hp => ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩⟩
  exact ⟨_, 0, _, costLE_of_wall h le_rfl⟩
theorem rimCosts_nonempty (τ : ℝ) : (rimCosts τ).Nonempty := by
  set X : Set R2d := {p | (∃ m : ℤ, p = !₂[(m : ℝ), 0]) ∨ (p ∈ unitLattice τ 0 ∧ p 1 ≤ -1)} with hX
  have far : ∀ p q : R2d, p 1 = 0 → q 1 ≤ -1 → 1 ≤ dist p q := by
    intro p q hp hq
    have h1 := dist_sq_eq p q
    have h2 : (1 : ℝ) ≤ dist p q ^ 2 := by
      rw [h1, hp]
      nlinarith [sq_nonneg (p 0 - q 0)]
    exact (one_le_sq_iff₀ dist_nonneg).1 h2
  have hs : Sep X := by
    rintro p (⟨m, rfl⟩ | ⟨hp, hp1⟩) q (⟨k, rfl⟩ | ⟨hq, hq1⟩) hne
    · have hmk : m ≠ k := fun h => hne (by rw [h])
      have h1 : (1 : ℝ) ≤ dist (!₂[(m : ℝ), 0] : R2d) !₂[(k : ℝ), 0] ^ 2 := by
        rw [dist_sq_eq]
        have h2 : (1 : ℤ) ≤ (m - k) ^ 2 := by
          have h4 : m - k ≠ 0 := sub_ne_zero.2 hmk
          have h5 : 0 < (m - k) ^ 2 := by positivity
          linarith [Int.add_one_le_of_lt h5]
        have h3 : (1 : ℝ) ≤ ((m : ℝ) - k) ^ 2 := by exact_mod_cast h2
        simpa using h3
      exact (one_le_sq_iff₀ dist_nonneg).1 h1
    · exact far _ _ (by simp) hq1
    · rw [dist_comm]
      exact far _ _ (by simp) hp1
    · exact sep_unitLattice τ 0 p hp q hq hne
  have h : IsWallBelow (unitLattice τ 0) X 1 := by
    refine ⟨hs, ?_, fun p hp => ⟨?_, fun h => Or.inr ⟨h, hp.le⟩⟩⟩
    · rintro p (⟨m, rfl⟩ | ⟨-, hp⟩)
      · simp
      · linarith
    · rintro (⟨m, rfl⟩ | ⟨h, -⟩)
      · simp at hp
        linarith
      · exact h
  exact ⟨_, 0, X, fun m => Or.inl ⟨m, rfl⟩, costLE_of_wall h zero_le_one⟩
theorem stretchCost_shift (X : Set R2d) (T K s N : ℝ) : stretchCost {p | p + s • e 0 ∈ X} T K 0 N = stretchCost X T K s N := by
  unfold stretchCost
  congr 2
  have c0 : ∀ p : R2d, (p + s • e 0) 0 = p 0 + s := fun p => by simp
  have c1 : ∀ p : R2d, (p + s • e 0) 1 = p 1 := fun p => by simp
  refine finsum_mem_eq_of_bijOn (fun p => p + s • e 0) ⟨?_, ?_, ?_⟩ fun p _ => by rw [c1]
  · rintro p ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by rw [c0]; linarith, by rw [c0]; linarith, by rw [c1]; exact h4⟩
  · intro p _ q _ h
    exact add_right_cancel h
  · rintro q ⟨h1, h2, h3, h4⟩
    have hq : q - s • e 0 + s • e 0 = q := sub_add_cancel _ _
    have d0 := c0 (q - s • e 0)
    have d1 := c1 (q - s • e 0)
    rw [hq] at d0 d1
    refine ⟨q - s • e 0, ⟨?_, by linarith, by linarith, by linarith⟩, hq⟩
    change q - s • e 0 + s • e 0 ∈ X
    rwa [hq]
theorem WallBound.le_cost {τ c c' : ℝ} (h : WallBound τ c) (hc : c' ∈ wallCosts τ) : c ≤ c' := by
  obtain ⟨o, X, hX⟩ := hc
  by_contra hlt
  rw [not_le] at hlt
  set δ := (c - c') / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨K₀, C, hKC⟩ := h δ hδ0
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hw, hcost⟩ := hX δ hδ0 (max K₀ (|C| / δ + 1))
  have hP : 0 < T + K + 1 := by linarith
  have c0 : ∀ p : R2d, (p + s • e 0) 0 = p 0 + s := fun p => by simp
  have c1 : ∀ p : R2d, (p + s • e 0) 1 = p 1 := fun p => by simp
  have h1 := hKC N K T (o - s • e 0) {p | p + s • e 0 ∈ X} hN hK ((le_max_left _ _).trans hMK) hT
    (fun p hp q hq hne => by
      have := hw.1 _ hp _ hq fun h => hne (add_right_cancel h)
      rwa [dist_add_right] at this)
    (fun p hp => by rw [← c1]; exact hw.2.1 _ hp)
    (fun p _ _ _ hp => by
      rw [Set.mem_ofPred_eq, hw.2.2 _ (by rw [c1]; exact hp), mem_unitLattice, mem_unitLattice]
      refine exists_congr fun a => exists_congr fun b => ?_
      rw [sub_add_eq_add_sub, eq_sub_iff_add_eq])
  rw [stretchCost_shift] at h1
  have h2 : (|C| / δ + 1) * (T + K + 1) ≤ N := (mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le).trans hMN
  have h3 : |C| * (T + K + 1) + δ * (T + K + 1) ≤ δ * N := by
    have := mul_le_mul_of_nonneg_left h2 hδ0.le
    rwa [show δ * ((|C| / δ + 1) * (T + K + 1)) = |C| * (T + K + 1) + δ * (T + K + 1) by field_simp] at this
  have h4 : C * (T + K + 1) ≤ |C| * (T + K + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) hP.le
  have h5 : c = c' + 4 * δ := by rw [hδ]; ring
  have h6 : 0 < δ * (T + K + 1) := mul_pos hδ0 hP
  have h7 : (c - δ) * N - C * (T + K + 1) ≤ (c' + δ) * N := h1.trans hcost
  rw [h5] at h7
  nlinarith
theorem WallBound.le_w {τ c : ℝ} (h : WallBound τ c) : c ≤ w τ := le_csInf (wallCosts_nonempty τ) fun _ hc => h.le_cost hc
theorem WallBound.le_eRim {τ c : ℝ} (h : WallBound τ c) : c ≤ eRim τ := le_csInf (rimCosts_nonempty τ) fun _ hc => h.le_cost (rimCosts_subset τ hc)
def WallPacking : Prop := ∀ τ, WallBound τ 0
theorem WallPacking.w_nonneg (h : WallPacking) (τ : ℝ) : 0 ≤ w τ := (h τ).le_w
theorem WallPacking.bddBelow (h : WallPacking) (τ : ℝ) : BddBelow (wallCosts τ) := ⟨0, fun _ hc => (h τ).le_cost hc⟩
theorem WallPacking.w_le_eRim (h : WallPacking) (τ : ℝ) : w τ ≤ eRim τ :=
  csInf_le_csInf (h.bddBelow τ) (rimCosts_nonempty τ) (rimCosts_subset τ)
end
end E99Hoop
end

section -- E99Hoop.Wave.Boundary
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
theorem AdmissibleF.of_triOf {T : Finset R2d} (h : AdmissibleF T) {a b c : R2d} (hT : TriOf T a b c) : Admissible a b c := by
  obtain ⟨p, q, r, hs, ha⟩ := h
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos hT.2
  have hm : ∀ x : R2d, x ∈ T → x = p ∨ x = q ∨ x = r := by
    intro x hx
    have : x ∈ (T : Set R2d) := hx
    rw [hs] at this
    simpa using this
  rcases hm a hT.ha with rfl | rfl | rfl <;> rcases hm b hT.hb with rfl | rfl | rfl <;> rcases hm c hT.hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hca
    | exact ha
    | exact ha.rotate
    | exact ha.rotate.rotate
    | exact ha.flip
    | exact ha.flip.rotate
    | exact ha.flip.rotate.rotate
theorem sum_boundary_le_of_pairing {ι : Type*} (s : Finset ι) (a b c : ι → R2d) (B : Finset (R2d × R2d)) {Φ : R2d → R2d → ℝ}
    (hadm : ∀ i ∈ s, Admissible (a i) (b i) (c i)) (hccw : ∀ i ∈ s, Ccw (a i) (b i) (c i)) (hC : CondC Φ)
    (hB : ∑ i ∈ s, (Φ (a i) (b i) + Φ (b i) (c i) + Φ (c i) (a i)) = ∑ e ∈ B, Φ e.1 e.2) :
    ∑ e ∈ B, Φ e.1 e.2 ≤ ∑ i ∈ s, ex (a i) (b i) (c i) := by
  rw [← hB]
  exact Finset.sum_le_sum fun i hi => hC _ _ _ (hadm i hi) (hccw i hi)
theorem IsDelaunay.sum_bdry_le {Y : Finset R2d} {𝒯 𝒮 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯)
    (hadm : ∀ T ∈ 𝒮, AdmissibleF T) {Φ : R2d → R2d → ℝ} (hodd : ∀ p q, Φ q p = -Φ p q) (hC : CondC Φ) :
    ∑ e ∈ bdry 𝒮, Φ e.1 e.2 ≤ Ex 𝒮 := by
  rw [← h.sum_dE_eq_sum_bdry h𝒮 Φ hodd, Ex]
  refine Finset.sum_le_sum fun T hT => ?_
  obtain ⟨a, b, c, habc⟩ := h.exists_triOf (h𝒮 hT)
  rw [habc.sum_dE, exF_eq habc.1]
  exact hC a b c ((hadm T hT).of_triOf habc) habc.2
theorem Wave.sum_bdry_le {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ} (hw : Wave θ o Φ P C) {Y : Finset R2d}
    {𝒯 𝒮 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hadm : ∀ T ∈ 𝒮, AdmissibleF T) :
    ∑ e ∈ bdry 𝒮, Φ e.1 e.2 ≤ Ex 𝒮 := h.sum_bdry_le h𝒮 hadm hw.odd hw.cond
theorem sum_steps_odd {Φ : R2d → R2d → ℝ} (hodd : ∀ p q, Φ q p = -Φ p q) (z : ℕ → R2d) (ψ : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, ψ j * Φ (z j) (z (j + 1)) =
      -∑ j ∈ Finset.range m, ψ (m - 1 - j) * Φ (z (m - j)) (z (m - (j + 1))) := by
  rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [show m - (j + 1) = m - 1 - j by omega, show m - j = m - 1 - j + 1 by omega, hodd (z (m - 1 - j)) (z (m - 1 - j + 1))]
  ring
theorem Wave.chain_down {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ} (hw : Wave θ o Φ P C) (z : ℕ → R2d) (t : ℕ → ℝ) (m : ℕ)
    (ζ : ℝ) (hζ : 0 < ζ) (hz : ∀ j < m, z (j + 1) = z j + e (t j)) (hmono : ∀ i j, i ≤ j → j < m → t j ≤ t i)
    (hturn : ∀ j < m, t 0 ≤ t j + 2 * π) (hd : ∀ j < m, ζ ≤ tiltDist (t j) θ) :
    |∑ j ∈ Finset.range m, Φ (z j) (z (j + 1))| ≤ C / ζ := by
  have h1 := sum_steps_odd hw.odd z (fun _ => 1) m
  simp only [one_mul] at h1
  have h2 := hw.chain (fun j => z (m - j)) (fun j => t (m - 1 - j) + π) m ζ hζ (fun j hj => ?_) (fun i j hij hj => ?_) (fun j hj => ?_)
    (fun j hj => ?_) (fun _ => 1)
  · simp only [one_mul, sub_self, abs_zero, Finset.sum_const_zero, add_zero, abs_one, mul_one] at h2
    rw [h1, abs_neg]
    exact h2
  · have h3 := hz (m - 1 - j) (by omega)
    rw [show m - 1 - j + 1 = m - j by omega] at h3
    rw [show m - (j + 1) = m - 1 - j by omega, h3, e_add_pi]
    abel
  · have := hmono (m - 1 - j) (m - 1 - i) (by omega) (by omega)
    linarith
  · have h4 := hturn (m - 1) (by omega)
    have h5 := hmono 0 (m - 1 - j) (Nat.zero_le _) (by omega)
    rw [Nat.sub_zero]
    linarith
  · have h6 := hd (m - 1 - j) (by omega)
    have h7 : t (m - 1 - j) + π = t (m - 1 - j) + 3 * (π / 3) := by ring
    rw [h7]
    have h8 : tiltDist (t (m - 1 - j) + 3 * (π / 3)) θ = tiltDist (t (m - 1 - j)) θ := by
      rw [tiltDist, tiltDist, show t (m - 1 - j) + 3 * (π / 3) - θ = (t (m - 1 - j) - θ) + (3 : ℤ) • (π / 3) by
        rw [zsmul_eq_mul]; push_cast; ring, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    rwa [h8]
end
end E99Hoop
end

section -- Erdos99Lean.LBon4Main
open scoped EuclideanGeometry
namespace Erdos99Lean
open Real Filter Topology MeasureTheory
theorem exists_sorted (T : Finset ℝ) : ∃ s : ℕ → ℝ, (∀ i j, i < j → j < T.card → s i < s j) ∧
    (∀ i < T.card, s i ∈ T) ∧ (∀ t ∈ T, ∃ i < T.card, s i = t) := by
  refine ⟨fun i => if h : i < T.card then T.orderEmbOfFin rfl ⟨i, h⟩ else 0, ?_, ?_, ?_⟩
  · intro i j hij hj
    have hi : i < T.card := lt_trans hij hj
    simp only [dif_pos hi, dif_pos hj]
    exact (T.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hij)
  · intro i hi
    simp only [dif_pos hi]
    exact T.orderEmbOfFin_mem rfl _
  · intro t ht
    have h : t ∈ Set.range (T.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact ht
    obtain ⟨⟨i, hi⟩, hit⟩ := h
    refine ⟨i, hi, ?_⟩
    simp only [dif_pos hi]
    exact hit
theorem sorted_no_gap {T : Finset ℝ} {s : ℕ → ℝ} (hmono : ∀ i j, i < j → j < T.card → s i < s j)
    (hsurj : ∀ t ∈ T, ∃ i < T.card, s i = t) {j : ℕ} (hj : j + 1 < T.card) {t : ℝ} (ht : t ∈ T)
    (h1 : s j < t) (h2 : t < s (j + 1)) : False := by
  obtain ⟨i, hi, rfl⟩ := hsurj t ht
  rcases lt_or_ge i (j + 1) with hij | hij
  · rcases (Nat.lt_succ_iff.1 hij).lt_or_eq with hlt | heq
    · have := hmono i j hlt (by omega)
      linarith
    · rw [heq] at h1
      exact lt_irrefl _ h1
  · rcases hij.lt_or_eq with hlt | heq
    · have := hmono (j + 1) i hlt hi
      linarith
    · rw [← heq] at h2
      exact lt_irrefl _ h2
noncomputable def tieFin (A : Finset R2d) : Finset ℝ :=
  ((A ×ˢ A) ×ˢ Finset.Icc (-3 : ℤ) 3).image
    (fun p => angleOf (p.1.1 - p.1.2) + (2 * (p.2 : ℝ) + 1) * π / 2)
theorem mem_tieFin {A : Finset R2d} {t : ℝ} (ht : t ∈ tieSet A) (h0 : 0 < t) (h2 : t < 2 * π) :
    t ∈ tieFin A := by
  obtain ⟨a, ha, b, hb, hab, hz⟩ := ht
  have hd : a - b ≠ 0 := sub_ne_zero.2 hab
  rw [inner_angleOf hd] at hz
  have hc : Real.cos (t - angleOf (a - b)) = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h (norm_ne_zero_iff.2 hd)
    · exact h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
  have hlo : -π < angleOf (a - b) := Complex.neg_pi_lt_arg _
  have hhi : angleOf (a - b) ≤ π := Complex.arg_le_pi _
  have hk1 : (-2 : ℝ) < k := by nlinarith [Real.pi_pos]
  have hk2 : (k : ℝ) < 3 := by nlinarith [Real.pi_pos]
  have hk1' : (-2 : ℤ) < k := by exact_mod_cast hk1
  have hk2' : k < (3 : ℤ) := by exact_mod_cast hk2
  refine Finset.mem_image.2 ⟨((a, b), k), Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩,
    Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, ?_⟩
  show angleOf (a - b) + (2 * (k : ℝ) + 1) * π / 2 = t
  linarith
noncomputable def breakSet (A : Finset R2d) : Finset ℝ :=
  insert 0 (insert (2 * π) ((tieFin A).filter (fun t => 0 < t ∧ t < 2 * π)))
theorem breakSet_sub {A : Finset R2d} {t : ℝ} (ht : t ∈ breakSet A) : 0 ≤ t ∧ t ≤ 2 * π := by
  rcases Finset.mem_insert.1 ht with h | h
  · rw [h]
    exact ⟨le_rfl, Real.two_pi_pos.le⟩
  rcases Finset.mem_insert.1 h with h | h
  · rw [h]
    exact ⟨Real.two_pi_pos.le, le_rfl⟩
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 h
  exact ⟨h1.le, h2.le⟩
theorem two_le_card_breakSet (A : Finset R2d) : 2 ≤ (breakSet A).card := by
  have h : ({0, 2 * π} : Finset ℝ) ⊆ breakSet A := by
    intro t ht
    rcases Finset.mem_insert.1 ht with h | h
    · rw [h]
      exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.1 h]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have := Finset.card_le_card h
  rw [Finset.card_pair Real.two_pi_pos.ne] at this
  exact this
theorem supp_of_no_tie {A : Finset R2d} {a : R2d} (ha : a ∈ A) {p q : ℝ} (hpq : p < q)
    (hmax : ∀ b ∈ A, inner ℝ b (Erdos99.unitVec ((p + q) / 2)) ≤
      inner ℝ a (Erdos99.unitVec ((p + q) / 2)))
    (hno : ∀ t ∈ Set.Ioo p q, t ∉ tieSet A) {θ : ℝ} (hθ : θ ∈ Set.Icc p q) :
    inner ℝ a (Erdos99.unitVec θ) = hullSupp A θ := by
  have hA : A.Nonempty := ⟨a, ha⟩
  have hle : ∀ b ∈ A, inner ℝ b (Erdos99.unitVec θ) ≤ inner ℝ a (Erdos99.unitVec θ) := by
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    have hcont : Continuous (fun t => inner ℝ (b - a) (Erdos99.unitVec t)) :=
      continuous_const.inner continuous_unitVec
    have hf1 : inner ℝ (b - a) (Erdos99.unitVec ((p + q) / 2)) ≤ 0 := by
      rw [inner_sub_left]
      linarith [hmax b hb]
    have hf2 : 0 < inner ℝ (b - a) (Erdos99.unitVec θ) := by
      rw [inner_sub_left]
      linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc (a := (p + q) / 2) (b := θ) hcont.continuousOn
      (Set.mem_uIcc.2 (Or.inl ⟨hf1, hf2.le⟩))
    have hft' : inner ℝ (b - a) (Erdos99.unitVec t) = 0 := hft
    have htθ : t ≠ θ := by
      intro h
      rw [h] at hft'
      linarith
    have hba : b ≠ a := by
      intro h
      rw [h] at hlt
      exact lt_irrefl _ hlt
    apply hno t _ ⟨b, hb, a, ha, hba, hft'⟩
    rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, lt_of_lt_of_le (lt_of_le_of_ne h2 htθ) hθ.2⟩
    · exact ⟨lt_of_le_of_lt hθ.1 (lt_of_le_of_ne h1 (Ne.symm htθ)), by linarith⟩
  unfold hullSupp
  rw [supportFn_hull_eq_sup' hA]
  apply le_antisymm
  · exact Finset.le_sup' (fun b => inner ℝ b (Erdos99.unitVec θ)) ha
  · exact Finset.sup'_le hA _ hle
theorem exists_fanPartition {A : Finset R2d}
    (h0 : (0 : R2d) ∈ interior (convexHull ℝ (A : Set R2d))) :
    ∃ m s c, IsFanPartition A m s c := by
  have hA : A.Nonempty := by
    have : (convexHull ℝ (A : Set R2d)).Nonempty := ⟨0, interior_subset h0⟩
    exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 this)
  obtain ⟨s, hmono, hmem, hsurj⟩ := exists_sorted (breakSet A)
  have hcard := two_le_card_breakSet A
  have hle : ∀ i j, i ≤ j → j < (breakSet A).card → s i ≤ s j := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | h
    · exact (hmono i j h hj).le
    · rw [h]
  have hs0 : s 0 = 0 := by
    obtain ⟨i, hi, hsi⟩ := hsurj 0 (Finset.mem_insert_self _ _)
    have h1 := hle 0 i (Nat.zero_le _) hi
    have h2 := (breakSet_sub (hmem 0 (by omega))).1
    linarith
  have hsm : s ((breakSet A).card - 1) = 2 * π := by
    obtain ⟨i, hi, hsi⟩ :=
      hsurj (2 * π) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have h1 := hle i ((breakSet A).card - 1) (by omega) (by omega)
    have h2 := (breakSet_sub (hmem ((breakSet A).card - 1) (by omega))).2
    linarith
  choose g hgA hgmax using
    fun t : ℝ => Finset.exists_max_image A (fun a => inner ℝ a (Erdos99.unitVec t)) hA
  refine ⟨(breakSet A).card - 1, s, fun j => if j < (breakSet A).card - 1 then
    g ((s j + s (j + 1)) / 2) else g ((s 0 + s (0 + 1)) / 2), ?_⟩
  refine ⟨by omega, hs0, hsm, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hmono j (j + 1) (Nat.lt_succ_self j) (by omega)
  · intro j _
    split_ifs
    · exact hgA _
    · exact hgA _
  · have h1 : 0 < (breakSet A).card - 1 := by omega
    rw [if_neg (lt_irrefl _), if_pos h1]
  · intro j hj θ hθ
    rw [if_pos hj]
    refine supp_of_no_tie (hgA _) (hmono j (j + 1) (Nat.lt_succ_self j) (by omega)) (hgmax _) ?_ hθ
    intro t ht htie
    have ht0 : 0 < t := lt_of_le_of_lt (breakSet_sub (hmem j (by omega))).1 ht.1
    have ht2 : t < 2 * π := lt_of_lt_of_le ht.2 (breakSet_sub (hmem (j + 1) (by omega))).2
    have htB : t ∈ breakSet A := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨mem_tieFin htie ht0 ht2, ht0, ht2⟩))
    exact sorted_no_gap hmono hsurj (by omega) htB ht.1 ht.2
theorem supportAreaInterior_holds : SupportAreaInterior := by
  intro A h0
  obtain ⟨m, s, c, P⟩ := exists_fanPartition h0
  exact P.planeArea_le h0
theorem caseH_of_not_G3oLex_LBon4 (hB42 : B42Pockets) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LBon3 (supportAreaBound_of_interior supportAreaInterior_holds) hB42 hG
end Erdos99Lean
end

section -- E99Hoop.Delaunay.Region
open scoped EuclideanGeometry
open Real Set MeasureTheory
namespace E99Hoop
noncomputable section
theorem closedBall_subset_hull_of_cover {A : Finset R2d} {z : R2d} (hcov : ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ A, dist x y ≤ 1) :
    Metric.closedBall z (1 / 20) ⊆ convexHull ℝ (A : Set R2d) := by
  intro p hp
  rw [Metric.mem_closedBall] at hp
  by_contra hpK
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (A.finite_toSet.isClosed_convexHull ℝ) hpK
  obtain ⟨n, hn⟩ := exists_inner_eq f
  have hsub : ∀ a ∈ A, f a < f p := fun a ha => (hf a (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))).trans hu
  have hn0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy, -⟩ := hcov z (by rw [dist_self]; norm_num)
    have := hsub y hy
    rw [hn, hn, inner_zero_left, inner_zero_left] at this
    exact lt_irrefl _ this
  have hN : 0 < ‖n‖ := norm_pos_iff.2 hn0
  set x := p + (21 / 20 / ‖n‖) • n with hx
  have h1 : dist x p = 21 / 20 := by
    rw [hx, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hN.ne']
  obtain ⟨y, hy, hd⟩ := hcov x (by linarith [dist_triangle x p z])
  have h2 : f x = f p + 21 / 20 * ‖n‖ := by
    rw [hx, map_add, map_smul, hn n, real_inner_self_eq_norm_sq, smul_eq_mul]
    field_simp
  have h3 : f x - f y ≤ ‖n‖ * 1 := by
    rw [← map_sub, hn]
    refine (real_inner_le_norm _ _).trans ?_
    rw [← dist_eq_norm]
    gcongr
  linarith [hsub y hy]
theorem IsDelaunay.exists_mem {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) {z : R2d}
    (hz : z ∈ convexHull ℝ (Y : Set R2d)) : ∃ T ∈ 𝒯, z ∈ convexHull ℝ (T : Set R2d) := by
  rw [← h.cover] at hz
  obtain ⟨T, hT, hzT⟩ := mem_iUnion₂.1 hz
  exact ⟨T, hT, hzT⟩
theorem IsDelaunay.region {Y : Set R2d} (hs : Sep Y) {U : Set R2d} {p : R2d} {ρ R : ℝ} (hU : U ⊆ Metric.closedBall p ρ) (hR : ρ + 3 ≤ R)
    (hcov : ∀ z ∈ U, ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ Y, dist x y ≤ 1) {A : Finset R2d} {𝒯 : Finset (Finset R2d)}
    (hA : ∀ y, y ∈ A ↔ y ∈ Y ∧ dist y p ≤ R) (h : IsDelaunay A 𝒯) :
    (∀ z ∈ U, ∃ T ∈ 𝒯, z ∈ convexHull ℝ (T : Set R2d)) ∧
      ∀ T ∈ 𝒯, (convexHull ℝ (T : Set R2d) ∩ U).Nonempty →
        AdmissibleF T ∧ ∀ (c : R2d) (r : ℝ), (∀ t ∈ T, dist t c = r) → r ≤ 1 ∧ ∀ y ∈ Y, r ≤ dist y c := by
  have hcovA : ∀ z ∈ U, ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ A, dist x y ≤ 1 := by
    intro z hz x hx
    obtain ⟨y, hy, hd⟩ := hcov z hz x hx
    refine ⟨y, (hA y).2 ⟨hy, ?_⟩, hd⟩
    have h1 := Metric.mem_closedBall.1 (hU hz)
    have h2 := dist_triangle y x p
    have h3 := dist_triangle x z p
    rw [dist_comm] at hd
    linarith
  have hsA : Sep (A : Set R2d) := hs.mono fun y hy => ((hA y).1 (Finset.mem_coe.1 hy)).1
  refine ⟨fun z hz => h.exists_mem (closedBall_subset_hull_of_cover (hcovA z hz) (Metric.mem_closedBall_self (by norm_num))), ?_⟩
  rintro T hT ⟨z, hzT, hzU⟩
  obtain ⟨a, b, c, hT0⟩ := h.exists_triOf hT
  obtain ⟨O, r, hr, hO⟩ := hT0.circum
  have hr1 := (h.dtri hT).radius_le_one_of_cover hO hzT (hcovA z hzU)
  refine ⟨(h.dtri hT).admissible hsA hO hr1, fun c' r' h' => ?_⟩
  obtain ⟨rfl, rfl⟩ := hT0.circum_unique hO h'
  refine ⟨hr1, fun y hy => ?_⟩
  by_cases hyA : dist y p ≤ R
  · exact h.empty T hT O r hO y ((hA y).2 ⟨hy, hyA⟩)
  · have h1 := Metric.mem_closedBall.1 (hU hzU)
    have h2 : dist z O ≤ r := by
      have : convexHull ℝ (T : Set R2d) ⊆ Metric.closedBall O r :=
        convexHull_min (fun q hq => by rw [Metric.mem_closedBall]; exact (hO q hq).le) (convex_closedBall O r)
      exact this hzT
    have h3 := dist_triangle y O p
    have h4 := dist_triangle O z p
    rw [dist_comm O z] at h4
    linarith [not_le.1 hyA]
theorem exists_region {Y : Set R2d} (hs : Sep Y) {U : Set R2d} (hne : U.Nonempty) {p : R2d} {ρ R : ℝ} (hU : U ⊆ Metric.closedBall p ρ)
    (hR : ρ + 3 ≤ R) (hcov : ∀ z ∈ U, ∀ x : R2d, dist x z ≤ 11 / 10 → ∃ y ∈ Y, dist x y ≤ 1) :
    ∃ (A : Finset R2d) (𝒯 : Finset (Finset R2d)), (∀ y, y ∈ A ↔ y ∈ Y ∧ dist y p ≤ R) ∧ IsDelaunay A 𝒯 := by
  have hfin := hs.finite_inter (U := Metric.closedBall p R) Metric.isBounded_closedBall
  have hA : ∀ y, y ∈ hfin.toFinset ↔ y ∈ Y ∧ dist y p ≤ R := by
    intro y
    rw [Set.Finite.mem_toFinset, mem_inter_iff, Metric.mem_closedBall]
  obtain ⟨z, hz⟩ := hne
  have hsub : Metric.closedBall z (1 / 20) ⊆ convexHull ℝ (hfin.toFinset : Set R2d) := by
    refine closedBall_subset_hull_of_cover fun x hx => ?_
    obtain ⟨y, hy, hd⟩ := hcov z hz x hx
    refine ⟨y, (hA y).2 ⟨hy, ?_⟩, hd⟩
    have h1 := Metric.mem_closedBall.1 (hU hz)
    have h2 := dist_triangle y x p
    have h3 := dist_triangle x z p
    rw [dist_comm] at hd
    linarith
  have hi : (interior (convexHull ℝ (hfin.toFinset : Set R2d))).Nonempty :=
    ⟨z, interior_mono hsub (interior_mono Metric.ball_subset_closedBall
      (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (by norm_num)))⟩
  obtain ⟨𝒯, h⟩ := exists_isDelaunay hi
  exact ⟨_, 𝒯, hA, h⟩
theorem power_eq {a b c d O : R2d} {r : ℝ} (ha : dist a O = r) (hb : dist b O = r) (hc : dist c O = r) :
    (dist d O ^ 2 - r ^ 2) * ori a b c = ori a b c * inner ℝ (a - d) (b - d) + ori b a d * inner ℝ (a - c) (b - c) := by
  have h1 : dist b O ^ 2 = dist a O ^ 2 := by rw [ha, hb]
  have h2 : dist c O ^ 2 = dist a O ^ 2 := by rw [ha, hc]
  rw [← ha]
  simp only [dist_sq_eq, ori_eq, inner_eq, PiLp.sub_apply] at *
  linear_combination ((d 0 - a 0) * (c 1 - a 1) - (d 1 - a 1) * (c 0 - a 0)) * h1
    + ((d 1 - a 1) * (b 0 - a 0) - (d 0 - a 0) * (b 1 - a 1)) * h2
theorem IsDelaunay.opposite {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) {T T' : Finset R2d} (hT : T ∈ 𝒯) (hT' : T' ∈ 𝒯)
    {a b c d : R2d} (h1 : TriOf T a b c) (h2 : TriOf T' b a d) :
    (∀ (O : R2d) (r : ℝ), (∀ t ∈ T, dist t O = r) → r ≤ dist d O) ∧
      0 ≤ ori a b c * inner ℝ (a - d) (b - d) + ori b a d * inner ℝ (a - c) (b - c) := by
  have hdY : d ∈ Y := (h.dtri hT').sub h2.hc
  refine ⟨fun O r hO => h.empty T hT O r hO d hdY, ?_⟩
  obtain ⟨O, r, hr, hO⟩ := h1.circum
  rw [← power_eq (d := d) (hO a h1.ha) (hO b h1.hb) (hO c h1.hc)]
  have h3 := h.empty T hT O r hO d hdY
  refine mul_nonneg (sub_nonneg.2 ?_) h1.2.le
  gcongr
theorem IsDelaunay.acute_across {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) {T T' : Finset R2d} (hT : T ∈ 𝒯)
    (hT' : T' ∈ 𝒯) {a b c d : R2d} (h1 : TriOf T a b c) (h2 : TriOf T' b a d) (ho : inner ℝ (a - c) (b - c) < 0) :
    0 < inner ℝ (a - d) (b - d) := by
  have h3 := (h.opposite hT hT' h1 h2).2
  have h4 := mul_neg_of_pos_of_neg h2.2 ho
  exact pos_of_mul_pos_right (by linarith : 0 < ori a b c * inner ℝ (a - d) (b - d)) h1.2.le
end
end E99Hoop
end

section -- E99Hoop.Poly.Triangulated
open scoped EuclideanGeometry
open Real Set MeasureTheory
namespace E99Hoop
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d}
theorem Hoop.corner_of_frontier (h : Hoop A k v) {y : R2d} (hy : y ∈ A) (hf : y ∈ frontier (convexHull ℝ (A : Set R2d))) :
    ∃ i, v i = y := by
  obtain ⟨i, hi⟩ := h.frontier_hull hf
  by_contra hno
  push Not at hno
  have h1 := h.left i y hy (hno i).symm (hno (i + 1)).symm
  obtain ⟨s, t, _, _, hst, rfl⟩ := hi
  have h2 := ori_comb2 (v i) (v (i + 1)) (v i) (v (i + 1)) hst
  rw [ori_left, ori_right, mul_zero, mul_zero, add_zero] at h2
  exact h1.ne' h2
theorem Hoop.rim_card (h : Hoop A k v) : (IsDelaunay.rim A).card = k := by
  have := h.neZero
  rw [← h.card_corners]
  congr 1
  ext y
  simp only [IsDelaunay.rim, Finset.mem_filter, mem_corners]
  constructor
  · rintro ⟨h1, h2⟩
    exact h.corner_of_frontier h1 h2
  · rintro ⟨i, rfl⟩
    exact ⟨h.mem i, h.segment_subset_frontier i (left_mem_segment ℝ _ _)⟩
theorem Hoop.interior_nonempty (h : Hoop A k v) : (interior (convexHull ℝ (A : Set R2d))).Nonempty := by
  have h1 : 0 < ori (v 0) (v (0 + 1)) (v (0 + 1 + 1)) :=
    h.left 0 _ (h.mem _) (h.succ_succ_ne 0) (h.ne_succ (0 + 1)).symm
  refine (interior_tri_nonempty h1).mono (interior_mono (convexHull_mono ?_))
  rintro x (rfl | rfl | rfl) <;> exact Finset.mem_coe.2 (h.mem _)
theorem Hoop.cover_without (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsMinimalOptimum n A) (i : ZMod k) {x : R2d}
    (hx : x ∈ convexHull ℝ (A : Set R2d)) : ∃ y ∈ A, y ≠ v i ∧ dist x y ≤ 1 :=
  hA.l5a ((Erdos99Lean.mem_core A (v i)).2 ⟨h.mem i, v (i + 1), h.mem _, h.side i⟩) (Erdos99Lean.convexHull_subset_omegaD A hx)
theorem Hoop.cover (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsMinimalOptimum n A) {x : R2d}
    (hx : x ∈ convexHull ℝ (A : Set R2d)) : ∃ y ∈ A, dist x y ≤ 1 := by
  obtain ⟨y, hy, -, hd⟩ := h.cover_without hA 0 hx
  exact ⟨y, hy, hd⟩
theorem Hoop.admissible (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsMinimalOptimum n A) {𝒯 : Finset (Finset R2d)}
    (h𝒯 : IsDelaunay A 𝒯) : (∀ T ∈ 𝒯, AdmissibleF T) ∧ 0 ≤ Ex 𝒯 := by
  refine h𝒯.admissible_of_short_sides (fun p hp q hq => h.sep p hp q hq) (fun x hx => ?_) fun x hx => h.cover hA hx
  obtain ⟨i, hi⟩ := h.frontier_hull hx
  exact ⟨v i, h.mem i, v (i + 1), h.mem _, hi, (h.side i).le⟩
theorem Hoop.Ex_eq (h : Hoop A k v) {𝒯 : Finset (Finset R2d)} (h𝒯 : IsDelaunay A 𝒯) :
    Ex 𝒯 = (volume (convexHull ℝ (A : Set R2d))).toReal - √3 / 4 * (2 * (A.card : ℝ) - k - 2) := by
  rw [h𝒯.Ex_eq ⟨v 0, h.mem 0⟩, h.rim_card]
theorem pi_mul_sq_le_card {n : ℕ} (hA : Erdos99Lean.IsOptimal n A) :
    π * Metric.diam (A : Set R2d) ^ 2 / 4 ≤ √3 / 4 * (2 * (A.card : ℝ)) := by
  have h1 := pow_le_pow_left₀ Metric.diam_nonneg hA.diam_le_sharp 2
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ pi_pos] at h1
  rw [hA.1]
  linarith
theorem Hoop.area_le (h : Hoop A k v) :
    (volume (convexHull ℝ (A : Set R2d))).toReal ≤ π * Metric.diam (A : Set R2d) ^ 2 / 4 := by
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  exact E99.DensityBound.volume_le_of_isCompact (A.finite_toSet.isCompact_convexHull ℝ) ⟨_, subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem 0))⟩
    Metric.diam_nonneg fun p hp q hq => h.dist_le_diam hp hq
theorem Hoop.le_area (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsMinimalOptimum n A) :
    π * Metric.diam (A : Set R2d) ^ 2 / 4 - √3 / 4 * (k + 2) ≤ (volume (convexHull ℝ (A : Set R2d))).toReal := by
  obtain ⟨𝒯, h𝒯⟩ := exists_isDelaunay h.interior_nonempty
  have h1 := (h.admissible hA h𝒯).2
  rw [h.Ex_eq h𝒯] at h1
  have h2 := pi_mul_sq_le_card hA.1
  linarith
theorem Hoop.Ex_le (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsOptimal n A) {𝒯 : Finset (Finset R2d)} (h𝒯 : IsDelaunay A 𝒯) :
    Ex 𝒯 ≤ √3 / 4 * (k + 2) := by
  rw [h.Ex_eq h𝒯]
  have h1 := h.area_le
  have h2 := pi_mul_sq_le_card hA
  linarith
theorem Hoop.Ex_le_diam (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsOptimal n A) {𝒯 : Finset (Finset R2d)} (h𝒯 : IsDelaunay A 𝒯) :
    Ex 𝒯 ≤ √3 / 4 * (π * Metric.diam (A : Set R2d) + 2) :=
  (h.Ex_le hA h𝒯).trans (mul_le_mul_of_nonneg_left (by linarith [h.card_le_pi_mul_diam]) (by positivity))
theorem Hoop.triangulated (h : Hoop A k v) {n : ℕ} (hA : Erdos99Lean.IsMinimalOptimum n A) :
    ∃ 𝒯, IsDelaunay A 𝒯 ∧ (∀ T ∈ 𝒯, AdmissibleF T) ∧ 𝒯.card + k + 2 = 2 * A.card ∧
      Ex 𝒯 = (volume (convexHull ℝ (A : Set R2d))).toReal - √3 / 4 * (2 * (A.card : ℝ) - k - 2) ∧
      0 ≤ Ex 𝒯 ∧ Ex 𝒯 ≤ √3 / 4 * (π * Metric.diam (A : Set R2d) + 2) := by
  obtain ⟨𝒯, h𝒯⟩ := exists_isDelaunay h.interior_nonempty
  have h1 := h.admissible hA h𝒯
  have h2 := h𝒯.card_eq ⟨v 0, h.mem 0⟩
  rw [h.rim_card] at h2
  exact ⟨𝒯, h𝒯, h1.1, h2, h.Ex_eq h𝒯, h1.2, h.Ex_le_diam hA.1 h𝒯⟩
end E99Hoop
end

section -- E99Hoop.Box.VertShift
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory Set
namespace E99Hoop.Box.Ve
noncomputable section
open Dens
variable {G : Set R2d} {m : Measure R2d}
theorem translate_test_pos [IsFiniteMeasure m] {A W : Set R2d} {g : R2d → R2d} (hgi : Integrable g m) (hg : HasFlux G m A g)
    (hW : IsOpen W) (hWc : Convex ℝ W) (hWG : W ⊆ G) {v : R2d}
    {φ : R2d → ℝ} (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) (hφ : IsTest {z | z ∈ W ∧ z + v ∈ W} φ) :
    (∫ z in A, φ z) - ∫ z in A, φ (z - v) ≤ ∫ z in W, max (inner ℝ v (g z)) 0 ∂m := by
  have hφu : IsTest univ φ := hφ.mono (subset_univ _)
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -(s • v)) (-v) s := fun s => by
    have h := ((hasDerivAt_id s).smul_const v).neg
    rw [one_smul] at h
    exact h
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => shiftInt A φ (-(s • v))) (shiftInt A (fderiv ℝ φ) (-(s • v)) (-v)) s := fun s => by
    have h2 := hasFDerivAt_shiftInt A hφu (-(s • v))
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => -(s • v)) s h2 (hl s)
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt).continuousOn (fun s _ => hd s)
  let φs : R2d → ℝ := fun z => φ (z + -(s • v))
  have hφs : IsTest W φs := by
    have hh : IsCompact ((fun z => z + s • v) '' tsupport φ) := hφ.compact.isCompact.image (continuous_id.add continuous_const)
    have hsub : tsupport φs ⊆ (fun z => z + s • v) '' tsupport φ := by
      refine closure_minimal (fun z hz => ⟨z + -(s • v), subset_tsupport _ hz, by simp⟩) hh.isClosed
    refine ⟨hφ.smooth.comp (contDiff_id.add contDiff_const), hh.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h3 := hφ.supp hz
    have h4 : z + s • v = (1 - s) • z + s • (z + v) := by
      rw [smul_add, sub_smul, one_smul]
      abel
    change z + s • v ∈ W
    rw [h4]
    exact hWc h3.1 h3.2 (by linarith [hs.2]) hs.1.le (by ring)
  have hder : ∀ z, fderiv ℝ φs z v = fderiv ℝ φ (z + -(s • v)) v := fun z => by
    simp only [φs]
    rw [fderiv_comp_add_right]
  have hflux : shiftInt A (fderiv ℝ φ) (-(s • v)) v = ∫ z, φs z * inner ℝ v (g z) ∂m := by
    rw [shiftInt_apply A hφu, ← hg φs v (hφs.mono hWG)]
    exact integral_congr_ae (ae_of_all _ fun z => (hder z).symm)
  have hle : ∫ z, φs z * inner ℝ v (g z) ∂m ≤ ∫ z in W, max (inner ℝ v (g z)) 0 ∂m := by
    rw [← integral_indicator hW.measurableSet]
    refine integral_mono ?_ ((hgi.const_inner v).pos_part.indicator hW.measurableSet) fun z => ?_
    · obtain ⟨M, hM⟩ := hφs.compact.exists_bound_of_continuous hφs.cont
      exact (hgi.const_inner v).bdd_mul hφs.cont.aestronglyMeasurable (ae_of_all _ hM)
    · by_cases hz : z ∈ W
      · simp only [indicator_of_mem hz]
        have h7 : 0 ≤ max (inner ℝ v (g z)) 0 := le_max_right _ _
        have h8 : φs z ≤ 1 := h1 _
        have h9 : 0 ≤ φs z := h0 _
        exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) h9).trans (mul_le_of_le_one_left h7 h8)
      · simp only [indicator_of_notMem hz, hφs.eq_zero hz, zero_mul, le_refl]
  have e0 : shiftInt A φ (-((0 : ℝ) • v)) = ∫ z in A, φ z := by simp [shiftInt]
  have e1 : shiftInt A φ (-((1 : ℝ) • v)) = ∫ z in A, φ (z - v) := by simp [shiftInt, sub_eq_add_neg]
  rw [map_neg, hflux, e0, e1, sub_zero, div_one] at hslope
  linarith
theorem translate_pos [IsFiniteMeasure m] {A W : Set R2d} (hA : MeasurableSet A) {g : R2d → R2d} (hgi : Integrable g m)
    (hg : HasFlux G m A g) (hW : IsOpen W) (hWc : Convex ℝ W) (hWb : Bornology.IsBounded W) (hWG : W ⊆ G) (v : R2d) :
    volume.real {z | (z ∈ W ∧ z + v ∈ W) ∧ z ∈ A ∧ z + v ∉ A} ≤ ∫ z in W, max (inner ℝ v (g z)) 0 ∂m := by
  set U : Set R2d := {z | z ∈ W ∧ z + v ∈ W} with hU
  set S : Set R2d := {z | (z ∈ W ∧ z + v ∈ W) ∧ z ∈ A ∧ z + v ∉ A} with hS
  have hc : Continuous fun z : R2d => z + v := continuous_id.add continuous_const
  have hUo : IsOpen U := hW.inter (hW.preimage hc)
  have hSm : MeasurableSet S := hUo.measurableSet.inter (hA.inter (hc.measurable hA.compl))
  have hWfin : volume W < ⊤ := hWb.measure_lt_top
  have hSfin : volume S ≠ ⊤ := ((measure_mono (fun _ hz => hz.1.1 : S ⊆ W)).trans_lt hWfin).ne
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using hε
  obtain ⟨K, hKS, hK, hKv⟩ := hSm.exists_isCompact_sdiff_lt hSfin hε2
  obtain ⟨V, hKV, hVo, hVv⟩ := hK.exists_isOpen_lt_add (μ := (volume : Measure R2d)) hε2
  obtain ⟨φ, hφ, h0, h1, hφK⟩ := exists_test_one hK (hUo.inter hVo) (subset_inter (hKS.trans fun z hz => hz.1) hKV)
  have hφU : IsTest U φ := hφ.mono inter_subset_left
  have hmain := translate_test_pos hgi hg hW hWc hWG h0 h1 hφU
  have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hVfin : volume V ≠ ⊤ := (hVv.trans (ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have hVK : volume.real (V \ K) ≤ ε / 2 := by
    rw [measureReal_sdiff hKV hK.measurableSet hVfin]
    have h2 : volume.real V ≤ volume.real K + ε / 2 := by
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKfin, ENNReal.ofReal_ne_top⟩) hVv.le
      rwa [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h3
    linarith
  have hSK : volume.real S ≤ volume.real K + ε / 2 := by
    have h2 : volume.real (S \ K) ≤ ε / 2 := by
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKv.le
      rwa [ENNReal.toReal_ofReal (by linarith)] at h3
    rw [measureReal_sdiff hKS hK.measurableSet hSfin] at h2
    linarith
  have e1 : ∫ z in A, φ z = ∫ y, ind A y * φ y := by
    have := shiftInt_eq_integral_indicator hA φ 0
    simpa [shiftInt, ind] using this
  have e2 : ∫ z in A, φ (z - v) = ∫ y, ind A (y + v) * φ y := by
    have := shiftInt_eq_integral_indicator hA φ (-v)
    simpa [shiftInt, ind, sub_eq_add_neg] using this
  have hi : ∀ w : R2d, Integrable (fun y => ind A (y + w) * φ y) := fun w =>
    (hφ.integrable volume).bdd_mul (c := 1)
      ((measurable_ind hA).comp (continuous_id.add continuous_const).measurable).aestronglyMeasurable
      (ae_of_all _ fun y => by
        change ‖ind A (y + w)‖ ≤ 1
        rw [Real.norm_of_nonneg (ind_nonneg _ _)]
        exact ind_le_one _ _)
  have hi0 : Integrable (fun y => ind A y * φ y) := by simpa using hi 0
  have hVKm : MeasurableSet (V \ K) := hVo.measurableSet.diff hK.measurableSet
  have hiK : Integrable (ind K) := (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hKfin)
  have hiV : Integrable (ind (V \ K)) :=
    (integrable_indicator_iff hVKm).2 (integrableOn_const ((measure_mono sdiff_subset).trans_lt hVfin.lt_top).ne)
  have hv : ∀ B : Set R2d, MeasurableSet B → ∫ y, ind B y = volume.real B := fun B hB => by
    change ∫ y, B.indicator (fun _ => (1 : ℝ)) y = _
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hlow : volume.real K - volume.real (V \ K) ≤ (∫ z in A, φ z) - ∫ z in A, φ (z - v) := by
    rw [e1, e2, ← integral_sub hi0 (hi v), ← hv K hK.measurableSet, ← hv _ hVKm, ← integral_sub hiK hiV]
    refine integral_mono (hiK.sub hiV) (hi0.sub (hi v)) fun y => ?_
    simp only
    have a0 := ind_nonneg A y
    have a1 := ind_le_one A (y + v)
    have a2 := ind_nonneg A (y + v)
    by_cases hyK : y ∈ K
    · have hyS := hKS hyK
      rw [ind_of_mem hyK, ind_of_notMem (fun h : y ∈ V \ K => h.2 hyK), ind_of_mem hyS.2.1, ind_of_notMem hyS.2.2, hφK y hyK]
      norm_num
    · by_cases hyV : y ∈ V
      · rw [ind_of_notMem hyK, ind_of_mem (show y ∈ V \ K from ⟨hyV, hyK⟩)]
        nlinarith [h0 y, h1 y, mul_nonneg a0 (h0 y), mul_le_mul a1 (h1 y) (h0 y) zero_le_one]
      · rw [ind_of_notMem hyK, ind_of_notMem (fun h : y ∈ V \ K => hyV h.1), hφ.eq_zero fun h => hyV h.2]
        norm_num
  linarith
theorem jump_le [IsFiniteMeasure m] {A W : Set R2d} (hA : MeasurableSet A) {g : R2d → R2d} (hgi : Integrable g m)
    (hg : HasFlux G m A g) (hW : IsOpen W) (hWc : Convex ℝ W) (hWb : Bornology.IsBounded W) (hWG : W ⊆ G) {K : ℝ}
    (hK : ∀ᵐ z ∂m, z ∈ W → ‖g z‖ ≤ K) (v : R2d) :
    volume.real {z | (z ∈ W ∧ z + v ∈ W) ∧ ¬(z ∈ A ↔ z + v ∈ A)} ≤ ‖v‖ * K * m.real W := by
  have h1 := translate_pos hA hgi hg hW hWc hWb hWG v
  have h2 := translate_pos hA hgi hg hW hWc hWb hWG (-v)
  set S₁ : Set R2d := {z | (z ∈ W ∧ z + v ∈ W) ∧ z ∈ A ∧ z + v ∉ A} with hS₁
  set S₂ : Set R2d := {z | (z ∈ W ∧ z + -v ∈ W) ∧ z ∈ A ∧ z + -v ∉ A} with hS₂
  have hfin : ∀ S : Set R2d, S ⊆ W → volume S ≠ ⊤ := fun S hS => ((measure_mono hS).trans_lt hWb.measure_lt_top).ne
  have h3 : volume.real ((fun z => z + v) ⁻¹' S₂) = volume.real S₂ := by
    rw [measureReal_def, measureReal_def, measure_preimage_add_right]
  have h4 : {z | (z ∈ W ∧ z + v ∈ W) ∧ ¬(z ∈ A ↔ z + v ∈ A)} ⊆ S₁ ∪ (fun z => z + v) ⁻¹' S₂ := by
    rintro z ⟨⟨a, b⟩, c⟩
    by_cases hz : z ∈ A
    · exact Or.inl ⟨⟨a, b⟩, hz, fun h => c ⟨fun _ => h, fun _ => hz⟩⟩
    · refine Or.inr ?_
      have h5 : z + v + -v = z := by abel
      refine ⟨⟨b, ?_⟩, ?_, ?_⟩
      · rw [h5]
        exact a
      · by_contra h
        exact c ⟨fun h' => absurd h' hz, fun h' => absurd h' h⟩
      · rw [h5]
        exact hz
  have h6 : volume (S₁ ∪ (fun z => z + v) ⁻¹' S₂) ≠ ⊤ := by
    refine (measure_union_lt_top (hfin _ (fun _ hz => hz.1.1 : S₁ ⊆ W)).lt_top ?_).ne
    rw [measure_preimage_add_right]
    exact (hfin _ (fun _ hz => hz.1.1 : S₂ ⊆ W)).lt_top
  have h7 := (measureReal_mono h4 h6).trans (measureReal_union_le _ _)
  rw [h3] at h7
  have hi1 := (hgi.const_inner v).pos_part.integrableOn (s := W)
  have hi2 := (hgi.const_inner (-v)).pos_part.integrableOn (s := W)
  have h8 : (∫ z in W, max (inner ℝ v (g z)) 0 ∂m) + ∫ z in W, max (inner ℝ (-v) (g z)) 0 ∂m ≤ ‖v‖ * K * m.real W := by
    rw [← integral_add hi1 hi2]
    have h9 : ∫ _z in W, ‖v‖ * K ∂m = ‖v‖ * K * m.real W := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h9]
    refine setIntegral_mono_on_ae (hi1.add hi2) (integrableOn_const (measure_ne_top _ _)) hW.measurableSet ?_
    filter_upwards [hK] with z hz hzW
    have h10 := (abs_real_inner_le_norm v (g z)).trans (mul_le_mul_of_nonneg_left (hz hzW) (norm_nonneg v))
    rw [abs_le] at h10
    rw [inner_neg_left]
    rcases le_total (inner ℝ v (g z)) 0 with h11 | h11
    · rw [max_eq_right h11, max_eq_left (by linarith)]
      linarith
    · rw [max_eq_left h11, max_eq_right (by linarith)]
      linarith
  linarith
def pt (x y : ℝ) : R2d := !₂[x, y]
theorem pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]
theorem pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]
theorem pt_add (x y h : ℝ) : pt x y + pt h 0 = pt (x + h) y := by
  apply ext2 <;> simp [pt]
theorem norm_pt (h : ℝ) (hh : 0 ≤ h) : ‖pt h 0‖ = h := by
  have h1 := norm_sq_eq (pt h 0)
  rw [pt_zero, pt_one] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) hh).1 (by rw [h1]; ring)
theorem mp_pt : MeasurePreserving (fun p : ℝ × ℝ => pt p.1 p.2) (volume.prod volume) volume := mp_coords
theorem measurable_pt : Measurable fun p : ℝ × ℝ => pt p.1 p.2 := mp_pt.measurable
theorem measurable_pt_left (y : ℝ) : Measurable fun x : ℝ => pt x y := measurable_pt.comp (measurable_id.prodMk measurable_const)
theorem continuous_coord (k : Fin 2) : Continuous fun z : R2d => z k := (EuclideanSpace.proj k : R2d →L[ℝ] ℝ).continuous
theorem volume_eq_slices {S : Set R2d} (hS : MeasurableSet S) : volume S = ∫⁻ y : ℝ, volume {x : ℝ | pt x y ∈ S} := by
  rw [← mp_pt.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (measurable_pt hS)]
  rfl
theorem measurable_slice {S : Set R2d} (hS : MeasurableSet S) : Measurable fun y : ℝ => volume {x : ℝ | pt x y ∈ S} :=
  measurable_measure_prodMk_right (measurable_pt hS)
theorem band_eq (y₁ y₂ : ℝ) : band y₁ y₂ = (fun z : R2d => z 0) ⁻¹' Ioo 0 1 ∩ (fun z : R2d => z 1) ⁻¹' Ioo y₁ y₂ := by
  ext z
  simp only [band, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo]
  tauto
theorem rect_eq (Hb : ℝ) : rect Hb = band 0 Hb := rfl
theorem isOpen_band (y₁ y₂ : ℝ) : IsOpen (band y₁ y₂) := by
  rw [band_eq]
  exact (isOpen_Ioo.preimage (continuous_coord 0)).inter (isOpen_Ioo.preimage (continuous_coord 1))
theorem convex_band (y₁ y₂ : ℝ) : Convex ℝ (band y₁ y₂) := by
  rw [band_eq]
  exact ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj 0 : R2d →L[ℝ] ℝ).toLinearMap).inter
    ((convex_Ioo y₁ y₂).linear_preimage (EuclideanSpace.proj 1 : R2d →L[ℝ] ℝ).toLinearMap)
theorem isBounded_band (y₁ y₂ : ℝ) : Bornology.IsBounded (band y₁ y₂) := by
  refine (Metric.isBounded_closedBall (x := (0 : R2d)) (r := 1 + |y₁| + |y₂|)).subset fun z hz => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have h5 := norm_sq_eq z
  have h6 : |z 1| ≤ |y₁| + |y₂| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le y₁, le_abs_self y₂, abs_nonneg y₁, abs_nonneg y₂]
  have h7 : z 1 ^ 2 ≤ (|y₁| + |y₂|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h6 2
  have h8 : 0 ≤ |y₁| + |y₂| := by positivity
  refine le_of_not_gt fun h9 => ?_
  nlinarith [norm_nonneg z]
theorem band_mono {y₁ y₂ y₃ y₄ : ℝ} (h : y₃ ≤ y₁) (h' : y₂ ≤ y₄) : band y₁ y₂ ⊆ band y₃ y₄ :=
  fun _ hz => ⟨hz.1, hz.2.1, h.trans_lt hz.2.2.1, hz.2.2.2.trans_le h'⟩
def slice (A : Set R2d) (y : ℝ) : Set ℝ := {x | pt x y ∈ A}
theorem measurableSet_slice {A : Set R2d} (hA : MeasurableSet A) (y : ℝ) : MeasurableSet (slice A y) := measurable_pt_left y hA
theorem mixed_le [IsFiniteMeasure m] {A : Set R2d} (hA : MeasurableSet A) (hAs : ∀ y, slice A y ⊆ Ioo 0 1) {g : R2d → R2d} (hgi : Integrable g m)
    (hg : HasFlux G m A g) {y₁ y₂ : ℝ} (hWG : band y₁ y₂ ⊆ G) {K : ℝ} (hK : ∀ᵐ z ∂m, z ∈ band y₁ y₂ → ‖g z‖ ≤ K) :
    volume {y | y ∈ Ioo y₁ y₂ ∧ volume (slice A y) ≠ 0 ∧ volume (Ioo (0 : ℝ) 1 \ slice A y) ≠ 0} ≤ ENNReal.ofReal (K * m.real (band y₁ y₂)) := by
  let S : ℕ → Set R2d := fun n => {z | (z ∈ band y₁ y₂ ∧ z + pt (1 / ((n : ℝ) + 1)) 0 ∈ band y₁ y₂) ∧ ¬(z ∈ A ↔ z + pt (1 / ((n : ℝ) + 1)) 0 ∈ A)}
  let F : ℕ → ℝ → ENNReal := fun n y => ENNReal.ofReal ((n : ℝ) + 1) * volume {x : ℝ | pt x y ∈ S n}
  have hSm : ∀ n, MeasurableSet (S n) := fun n => by
    have ha : Measurable fun z : R2d => z + pt (1 / ((n : ℝ) + 1)) 0 := measurable_id.add_const _
    exact ((isOpen_band _ _).measurableSet.inter (ha (isOpen_band _ _).measurableSet)).inter (MeasurableSet.iff hA (ha hA)).compl
  have hFm : ∀ n, Measurable (F n) := fun n => (measurable_slice (hSm n)).const_mul _
  have hFi : ∀ n, ∫⁻ y, F n y ≤ ENNReal.ofReal (K * m.real (band y₁ y₂)) := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := jump_le hA hgi hg (isOpen_band y₁ y₂) (convex_band y₁ y₂) (isBounded_band y₁ y₂) hWG hK (pt (1 / ((n : ℝ) + 1)) 0)
    rw [norm_pt _ (by positivity)] at h1
    have h2 : volume (S n) ≠ ⊤ := ((measure_mono (fun _ hz => hz.1.1 : S n ⊆ band y₁ y₂)).trans_lt (isBounded_band y₁ y₂).measure_lt_top).ne
    simp only [F]
    rw [lintegral_const_mul _ (measurable_slice (hSm n)), ← volume_eq_slices (hSm n), ← ENNReal.ofReal_toReal h2, ← ENNReal.ofReal_mul hn.le]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h1 hn.le).trans (le_of_eq ?_))
    field_simp
  have hle : ∫⁻ y, liminf (fun n => F n y) atTop ≤ ENNReal.ofReal (K * m.real (band y₁ y₂)) :=
    (lintegral_liminf_le hFm).trans ((liminf_le_liminf (Eventually.of_forall hFi)).trans (liminf_const _).le)
  have hlm : Measurable fun y => liminf (fun n => F n y) atTop := Measurable.liminf hFm
  have hmk := mul_meas_ge_le_lintegral (μ := (volume : Measure ℝ)) hlm 1
  rw [one_mul] at hmk
  refine ((measure_mono ?_).trans hmk).trans hle
  rintro y ⟨hy, h0, h1⟩
  refine (one_le_liminf (measurableSet_slice hA y) (hAs y) h0 h1).trans (le_of_eq ?_)
  refine congrArg (fun f : ℕ → ENNReal => liminf f atTop) (funext fun n => ?_)
  simp only [F]
  congr 2
  ext x
  simp only [jump, S, slice, band, mem_ofPred_eq, mem_Ioo, pt_add, pt_zero, pt_one]
  have := hy.1
  have := hy.2
  tauto
end
end E99Hoop.Box.Ve
end

section -- E99Hoop.Exchange.Setup
open scoped EuclideanGeometry
open Real MeasureTheory
namespace E99Hoop
namespace Exchange
noncomputable section
structure Tile (θ : ℝ) (P : Set R2d) : Prop where
  meas : MeasurableSet P
  symm : ∀ z ∈ P, -z ∈ P
  small : ∀ z ∈ P, ‖z‖ ≤ 1
  vol : volume P = ENNReal.ofReal (√3 / 2)
  cover : ∀ o z : R2d, ∃ x ∈ unitLattice θ o, z - x ∈ P
  null : ∀ v ∈ latVec θ, v ≠ 0 → volume (P ∩ {z | z - v ∈ P}) = 0
def tileArea (τ : ℝ) (o : R2d) (P : Set R2d) (s N t : ℝ) : Set R2d :=
  {z | s ≤ z 0 ∧ z 0 ≤ s + N ∧ z 1 ≤ 0 ∧ ∃ x ∈ unitLattice τ o, z - x ∈ P ∧ -t ≤ x 1}
def FiniteWall : Prop :=
  ∀ τ : ℝ, ∀ ε > 0, ∃ (T T₁ C : ℝ) (o : R2d) (X : Set R2d), 2 ≤ T ∧ T ≤ T₁ ∧ 0 ≤ C ∧ IsWallBelow (unitLattice τ o) X T ∧
    ∀ P : Set R2d, Tile τ P → ∀ N : ℝ, 1 ≤ N → ∃ s t : ℝ, T ≤ t ∧ t ≤ T₁ ∧
      volume.real (tileArea τ o P s N t) ≤ √3 / 2 * ((strip X s N t).ncard : ℝ) + N * (w τ - √3 / 4 + ε) + C
def blockBad (τ : ℝ) (o : R2d) (P : Set R2d) (N B η : ℝ) (V : Finset R2d) : Set R2d :=
  {z | (-3 ≤ z 0 ∧ z 0 ≤ N + 3) ∧ (-(B + 3) ≤ z 1 ∧ z 1 ≤ η) ∧
    ∃ x ∈ unitLattice τ o, z - x ∈ P ∧ ((∃ p ∈ V, dist x p < 1) ∨ 0 ≤ x 1 ∨ x 0 ≤ 1 ∨ N - 1 ≤ x 0)}
def WallBlock : Prop :=
  ∀ τ : ℝ, GoodTilt τ → ∀ ε > 0, ∃ N₀ B : ℝ, 0 ≤ B ∧ ∀ N : ℝ, N₀ ≤ N → ∃ ρ > 0, ∀ (τ' : ℝ) (o' : R2d) (P : Set R2d), |τ' - τ| ≤ ρ → Tile τ' P →
    ∃ V : Finset R2d, Sep (V : Set R2d) ∧ (∀ p ∈ V, (1 ≤ p 0 ∧ p 0 ≤ N - 1) ∧ -B ≤ p 1 ∧ p 1 ≤ 0) ∧
      volume.real (blockBad τ' o' P N B (ε / 2) V) ≤ √3 / 2 * (V.card : ℝ) + N * (w τ - √3 / 4 + ε)
def fr (c : R2d) (δ : ℝ) (z : R2d) : R2d := rot (-δ) (z - c)
def frInv (c : R2d) (δ : ℝ) (z : R2d) : R2d := c + rot δ z
variable {k : ℕ}
def bv (v : ZMod k → R2d) (N j : ℕ) : R2d := v (((j * N : ℕ) : ℤ) : ZMod k)
def bd (α : ℤ → ℝ) (N j : ℕ) : ℝ := α ((j * N : ℕ) : ℤ)
def bf (v : ZMod k → R2d) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : R2d) : R2d :=
  fr (bv v N j + (N : ℝ) • e (bd α N j) + η • e (bd α N j + π / 2)) (bd α N j + π) z
def Flat (α : ℤ → ℝ) (N : ℕ) (β : ℝ) (j : ℕ) : Prop := bd α N (j + 1) - bd α N j ≤ β
def BlockGeometry : Prop :=
  ∀ (N : ℕ) (B η : ℝ), 4 ≤ N → 0 ≤ B → 0 < η → η ≤ 1 / 8 → ∃ β > 0, ∃ D₀ : ℝ, 400 ≤ D₀ ∧
    ∀ (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) (α : ℤ → ℝ) (o : R2d) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set R2d) →
      (∀ j, ∀ z ∈ convexHull ℝ (A : Set R2d), bf v α N η j z 1 ≤ η) ∧
      (∀ j, Flat α N β j → ∀ z, 1 / 2 ≤ bf v α N η j z 0 → bf v α N η j z 0 ≤ N - 1 / 2 → -(B + 10) ≤ bf v α N η j z 1 → bf v α N η j z 1 ≤ 0 →
        z ∈ interior (convexHull ℝ (A : Set R2d))) ∧
      (∀ i j, i < k / N → j < k / N → i ≠ j → Flat α N β i → Flat α N β j → ∀ p q, 1 ≤ bf v α N η i p 0 → bf v α N η i p 0 ≤ N - 1 →
        -B ≤ bf v α N η i p 1 → bf v α N η i p 1 ≤ 0 → 1 ≤ bf v α N η j q 0 → bf v α N η j q 0 ≤ N - 1 →
        -B ≤ bf v α N η j q 1 → bf v α N η j q 1 ≤ 0 → 1 ≤ dist p q) ∧
      (∀ z ∈ convexHull ℝ (A : Set R2d), ∀ x ∉ interior (convexHull ℝ (A : Set R2d)), dist z x ≤ 1 →
        ∃ j ≤ k / N, (j < k / N ∧ Flat α N β j ∧ -3 ≤ bf v α N η j z 0 ∧ bf v α N η j z 0 ≤ N + 3 ∧ -3 ≤ bf v α N η j z 1) ∨
          ((j = k / N ∨ ¬ Flat α N β j) ∧ dist z (bv v N j) ≤ N + 2))
theorem rot_rot_neg (δ : ℝ) (z : R2d) : rot δ (rot (-δ) z) = z := by
  have h := Real.sin_sq_add_cos_sq δ
  apply ext2
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg]
    linear_combination z 0 * h
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg]
    linear_combination z 1 * h
theorem frInv_fr (c : R2d) (δ : ℝ) (z : R2d) : frInv c δ (fr c δ z) = z := by
  rw [frInv, fr, rot_rot_neg, add_sub_cancel]
theorem fr_frInv (c : R2d) (δ : ℝ) (z : R2d) : fr c δ (frInv c δ z) = z := by
  have h := rot_rot_neg (-δ) z
  rw [neg_neg] at h
  rw [frInv, fr, add_sub_cancel_left, h]
theorem dist_fr (c : R2d) (δ : ℝ) (p q : R2d) : dist (fr c δ p) (fr c δ q) = dist p q := by
  rw [fr, fr, dist_rot, dist_sub_right]
theorem dist_frInv (c : R2d) (δ : ℝ) (p q : R2d) : dist (frInv c δ p) (frInv c δ q) = dist p q := by
  rw [frInv, frInv, dist_add_left, dist_rot]
end
end Exchange
end E99Hoop
end

section -- E99Hoop.Interfaces.WEven
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable def mir (p : R2d) : R2d := !₂[-p 0, p 1]
@[simp] theorem mir_zero_coord (p : R2d) : mir p 0 = -p 0 := rfl
@[simp] theorem mir_one_coord (p : R2d) : mir p 1 = p 1 := rfl
@[simp] theorem mir_mir (p : R2d) : mir (mir p) = p := by
  apply ext2 <;> simp
theorem dist_mir (p q : R2d) : dist (mir p) (mir q) = dist p q := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, mir_zero_coord, mir_zero_coord, mir_one_coord, mir_one_coord]
  ring
theorem mir_mem {τ : ℝ} {o p : R2d} (h : p ∈ unitLattice τ o) : mir p ∈ unitLattice (-τ) (mir o) := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨-a - b, b, ?_⟩
  apply ext2
  · simp only [mir_zero_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  · simp only [mir_one_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
theorem mir_mem_iff {τ : ℝ} {o p : R2d} : mir p ∈ unitLattice τ o ↔ p ∈ unitLattice (-τ) (mir o) := by
  constructor
  · intro h
    simpa using mir_mem h
  · intro h
    simpa using mir_mem h
theorem IsWallBelow.mir {τ T : ℝ} {o : R2d} {X : Set R2d} (h : IsWallBelow (unitLattice τ o) X T) :
    IsWallBelow (unitLattice (-τ) (E99Hoop.mir o)) {p | E99Hoop.mir p ∈ X} T := by
  refine ⟨?_, fun p hp => by simpa using h.2.1 _ hp, fun p hp => ?_⟩
  · intro p hp q hq hne
    rw [← dist_mir]
    refine h.1 _ hp _ hq fun h' => hne ?_
    rw [← mir_mir p, h', mir_mir]
  · rw [← mir_mem_iff]
    exact h.2.2 _ (by simpa using hp)
theorem vertical_card {V : Finset R2d} {s D : ℝ} (hs : Sep (V : Set R2d)) (hV : ∀ p ∈ V, p 0 = s ∧ -D ≤ p 1 ∧ p 1 ≤ 0) (hD : 0 ≤ D) :
    (V.card : ℝ) ≤ D + 1 := by
  have h1 : V.card ≤ (Finset.range (⌊D⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⌊-p 1⌋₊) ?_ ?_
    · intro p hp
      obtain ⟨_, h2, _⟩ := hV p hp
      rw [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))
    · intro p hp q hq hpq
      by_contra hne
      obtain ⟨a1, _, a3⟩ := hV p hp
      obtain ⟨b1, _, b3⟩ := hV q hq
      have h3 := hs p hp q hq hne
      have h4 : 1 ≤ dist p q ^ 2 := by nlinarith
      rw [dist_sq_eq, a1, b1] at h4
      have c1 := Nat.floor_le (show 0 ≤ -p 1 by linarith)
      have c2 := Nat.lt_floor_add_one (-p 1)
      have c3 := Nat.floor_le (show 0 ≤ -q 1 by linarith)
      have c4 := Nat.lt_floor_add_one (-q 1)
      simp only at hpq
      rw [hpq] at c1 c2
      nlinarith
  rw [Finset.card_range] at h1
  have h2 : (V.card : ℝ) ≤ (⌊D⌋₊ : ℝ) + 1 := by exact_mod_cast h1
  linarith [Nat.floor_le hD]
theorem stretchCost_mir {X : Set R2d} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {T K : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (s N : ℝ) (hN : 0 < N) :
    stretchCost {p | mir p ∈ X} T K (-(s + N)) N ≤ stretchCost X T K s N + √3 / 2 * (T + K + 1) := by
  classical
  set A : Set R2d := {p ∈ X | s < p 0 ∧ p 0 ≤ s + N ∧ -(T + K) ≤ p 1} with hA
  set V : Set R2d := {p ∈ X | p 0 = s ∧ -(T + K) ≤ p 1} with hV
  have big := strip_finite hs hy s (N + 1) (T + K)
  have fS := strip_finite hs hy s N (T + K)
  have fA : A.Finite := big.subset fun p hp => ⟨hp.1, hp.2.1.le, by linarith [hp.2.2.1], hp.2.2.2⟩
  have fV : V.Finite := big.subset fun p hp => ⟨hp.1, hp.2.1.ge, by linarith [hp.2.1], hp.2.2⟩
  have e1 : ∑ᶠ p ∈ strip {p | mir p ∈ X} (-(s + N)) N (T + K), ramp T K (-p 1) = ∑ᶠ p ∈ A, ramp T K (-p 1) := by
    refine finsum_mem_eq_of_bijOn mir ⟨?_, ?_, ?_⟩ fun p _ => by simp
    · rintro p ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by simp only [mir_zero_coord]; linarith, by simp only [mir_zero_coord]; linarith, by simpa using h4⟩
    · intro p _ q _ h
      rw [← mir_mir p, h, mir_mir]
    · rintro q ⟨h1, h2, h3, h4⟩
      refine ⟨mir q, ⟨?_, by simp only [mir_zero_coord]; linarith, by simp only [mir_zero_coord]; linarith, by simpa using h4⟩, mir_mir q⟩
      change mir (mir q) ∈ X
      rwa [mir_mir]
  have e2 : ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1) ≤ ∑ᶠ p ∈ A, ramp T K (-p 1) + (T + K + 1) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ fS, finsum_mem_eq_finite_toFinset_sum _ fA]
    have sub : fS.toFinset ⊆ fA.toFinset ∪ fV.toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset] at hp
      obtain ⟨h1, h2, h3, h4⟩ := hp
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      rcases h2.eq_or_lt with h | h
      · exact Or.inr ⟨h1, h.symm, h4⟩
      · exact Or.inl ⟨h1, h, h3.le, h4⟩
    have c : (fV.toFinset.card : ℝ) ≤ T + K + 1 := by
      refine vertical_card (s := s) (hs.mono fun p hp => ?_) (fun p hp => ?_) (by linarith)
      · exact (fV.mem_toFinset.1 hp).1
      · have := fV.mem_toFinset.1 hp
        exact ⟨this.2.1, this.2.2, hy p this.1⟩
    calc ∑ p ∈ fS.toFinset, ramp T K (-p 1) ≤ ∑ p ∈ fA.toFinset ∪ fV.toFinset, ramp T K (-p 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _ => ramp_nonneg _ _ _
      _ ≤ ∑ p ∈ fA.toFinset, ramp T K (-p 1) + ∑ p ∈ fV.toFinset, ramp T K (-p 1) := by
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _)
      _ ≤ ∑ p ∈ fA.toFinset, ramp T K (-p 1) + ∑ _p ∈ fV.toFinset, (1 : ℝ) := by
          gcongr
          exact ramp_le_one _ _ _
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          linarith
  unfold stretchCost
  rw [e1]
  have h3 : 0 ≤ √3 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left e2 h3]
theorem CostLE.mir {τ c : ℝ} {o : R2d} {X : Set R2d} (h : CostLE (unitLattice τ o) X c) :
    CostLE (unitLattice (-τ) (E99Hoop.mir o)) {p | E99Hoop.mir p ∈ X} c := by
  intro δ hδ M
  obtain ⟨T, K, s, N, hT, hK, hN, hM, hMN, hW, hc⟩ := h (δ / 2) (by positivity) (max M (2 / δ))
  have hD : 0 < T + K + 1 := by linarith
  refine ⟨T, K, -(s + N), N, hT, hK, hN, (le_max_left _ _).trans hM, (mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le).trans hMN, hW.mir, ?_⟩
  have h1 := stretchCost_mir hW.1 hW.2.1 hT hK s N hN
  have h2 : 2 / δ * (T + K + 1) ≤ N := (mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le).trans hMN
  have h3 : T + K + 1 ≤ δ / 2 * N := by
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ δ / 2 by positivity)
    have h5 : δ / 2 * (2 / δ * (T + K + 1)) = T + K + 1 := by field_simp
    linarith
  have h6 : √3 / 2 ≤ 1 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  nlinarith [mul_le_mul_of_nonneg_right h6 hD.le]
theorem HasRow.mir {X : Set R2d} (h : HasRow X) : HasRow {p | E99Hoop.mir p ∈ X} := by
  intro m
  have h1 : E99Hoop.mir !₂[(m : ℝ), 0] = !₂[((-m : ℤ) : ℝ), 0] := by
    apply ext2 <;> simp
  change E99Hoop.mir !₂[(m : ℝ), 0] ∈ X
  rw [h1]
  exact h (-m)
theorem wallCosts_neg_subset (τ : ℝ) : wallCosts τ ⊆ wallCosts (-τ) := fun _ ⟨_, _, h⟩ => ⟨_, _, h.mir⟩
theorem rimCosts_neg_subset (τ : ℝ) : rimCosts τ ⊆ rimCosts (-τ) := fun _ ⟨_, _, h1, h2⟩ => ⟨_, _, h1.mir, h2.mir⟩
theorem wallCosts_neg (τ : ℝ) : wallCosts (-τ) = wallCosts τ :=
  Set.Subset.antisymm (by simpa using wallCosts_neg_subset (-τ)) (wallCosts_neg_subset τ)
theorem rimCosts_neg (τ : ℝ) : rimCosts (-τ) = rimCosts τ :=
  Set.Subset.antisymm (by simpa using rimCosts_neg_subset (-τ)) (rimCosts_neg_subset τ)
theorem w_neg (τ : ℝ) : w (-τ) = w τ := by rw [w, w, wallCosts_neg]
theorem eRim_neg (τ : ℝ) : eRim (-τ) = eRim τ := by rw [eRim, eRim, rimCosts_neg]
end E99Hoop
end
