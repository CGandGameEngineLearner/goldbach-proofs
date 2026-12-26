import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part005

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

section -- Erdos99Lean.LexMin
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem exists_moved_point (A : Finset R2d) (t w : R2d) (D : ℝ) (ht : t ∈ A) (hw : w ∈ A)
    (htw : dist t w = D) (hD : 1 < D) (hle : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    (hfar : ∀ q ∈ A, q ≠ t → 1 < dist t q) :
    ∃ t' : R2d, ∀ q ∈ A, q ≠ t → 1 < dist t' q ∧ dist t' q < D := by
  have hDpos : 0 < D := by linarith
  have hDne : D ≠ 0 := hDpos.ne'
  have hwt : w ≠ t := by
    intro h
    rw [h, dist_self] at htw
    linarith
  have hS : (A.erase t).Nonempty := ⟨w, Finset.mem_erase.2 ⟨hwt, hw⟩⟩
  obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image (A.erase t) (fun q => dist t q) hS
  have hq₀' := Finset.mem_erase.1 hq₀
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = dist t q₀ - 1 := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have h1 := hfar q₀ hq₀'.2 hq₀'.1
    linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (1 / 2) (δ / (2 * D)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact lt_min (by norm_num) (div_pos hδ (mul_pos two_pos hDpos))
  have hε1 : ε ≤ 1 / 2 := by
    rw [hεdef]
    exact min_le_left _ _
  have hε2 : ε * D ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * D) := by
      rw [hεdef]
      exact min_le_right _ _
    have h2 : ε * D ≤ δ / (2 * D) * D := mul_le_mul_of_nonneg_right h1 hDpos.le
    have h3 : δ / (2 * D) * D = δ / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hDne]
    linarith
  have hnorm : ‖w - t‖ = D := by
    rw [← dist_eq_norm, dist_comm]
    exact htw
  refine ⟨t + ε • (w - t), fun q hq hqt => ⟨?_, ?_⟩⟩
  · have h1 : dist t (t + ε • (w - t)) = ε * D := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε0.le,
        hnorm]
    have h2 : dist t q ≤ dist t (t + ε • (w - t)) + dist (t + ε • (w - t)) q :=
      dist_triangle _ _ _
    have h3 : dist t q₀ ≤ dist t q := hmin q (Finset.mem_erase.2 ⟨hqt, hq⟩)
    linarith
  · have hcomb : t + ε • (w - t) - q = (1 - ε) • (t - q) + ε • (w - q) := by
      module
    rw [dist_eq_norm, hcomb]
    refine norm_combo_lt_of_ne ?_ ?_ ?_ (by linarith) hε0 (by ring)
    · rw [← dist_eq_norm]
      exact hle t ht q hq
    · rw [← dist_eq_norm]
      exact hle w hw q hq
    · intro h
      exact hwt (sub_left_inj.1 h).symm
def IsFreeSpot (A : Finset R2d) (t t' : R2d) : Prop :=
  ∀ q ∈ A, q ≠ t → 1 < dist t' q ∧ dist t' q < Metric.diam (A : Set R2d)
noncomputable def moveTo (A : Finset R2d) (t t' : R2d) : Finset R2d := insert t' (A.erase t)
theorem not_mem_erase_of_isFreeSpot (A : Finset R2d) (t t' : R2d) (hs : IsFreeSpot A t t') :
    t' ∉ A.erase t := by
  intro h
  have h1 := (hs t' (Finset.mem_erase.1 h).2 (Finset.mem_erase.1 h).1).1
  rw [dist_self] at h1
  linarith
theorem card_moveTo (A : Finset R2d) (t t' : R2d) (hs : IsFreeSpot A t t') (ht : t ∈ A) :
    (moveTo A t t').card = A.card := by
  unfold moveTo
  rw [Finset.card_insert_of_notMem (not_mem_erase_of_isFreeSpot A t t' hs),
    Finset.card_erase_add_one ht]
theorem mem_erase_of_dist_eq_one (A : Finset R2d) (t t' : R2d) (hs : IsFreeSpot A t t')
    (x y : R2d) (hx : x ∈ moveTo A t t') (hy : y ∈ moveTo A t t') (hd : dist x y = 1) :
    x ∈ A.erase t ∧ y ∈ A.erase t := by
  have aux : ∀ z ∈ moveTo A t t', dist t' z ≠ 1 := by
    intro z hz hdz
    rcases Finset.mem_insert.1 hz with hzt | hz'
    · rw [hzt, dist_self] at hdz
      exact zero_ne_one hdz
    · have h1 := (hs z (Finset.mem_erase.1 hz').2 (Finset.mem_erase.1 hz').1).1
      linarith
  constructor
  · rcases Finset.mem_insert.1 hx with hxt | hx'
    · rw [hxt] at hd
      exact (aux y hy hd).elim
    · exact hx'
  · rcases Finset.mem_insert.1 hy with hyt | hy'
    · rw [hyt, dist_comm] at hd
      exact (aux x hx hd).elim
    · exact hy'
theorem hasMinDist1_moveTo (A : Finset R2d) (t t' : R2d) (hs : IsFreeSpot A t t')
    (hmd : Erdos99.HasMinDist1 A) (hno : ∀ q ∈ A, dist t q ≠ 1) :
    Erdos99.HasMinDist1 (moveTo A t t') := by
  constructor
  · intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with hxt | hx'
    · rcases Finset.mem_insert.1 hy with hyt | hy'
      · exact (hxy (hxt.trans hyt.symm)).elim
      · rw [hxt]
        exact (hs y (Finset.mem_erase.1 hy').2 (Finset.mem_erase.1 hy').1).1.le
    · rcases Finset.mem_insert.1 hy with hyt | hy'
      · rw [hyt, dist_comm]
        exact (hs x (Finset.mem_erase.1 hx').2 (Finset.mem_erase.1 hx').1).1.le
      · exact hmd.1 x (Finset.mem_erase.1 hx').2 y (Finset.mem_erase.1 hy').2 hxy
  · obtain ⟨p, hp, q, hq, hd⟩ := hmd.2
    have hpt : p ≠ t := by
      intro h
      rw [h] at hd
      exact hno q hq hd
    have hqt : q ≠ t := by
      intro h
      rw [h, dist_comm] at hd
      exact hno p hp hd
    exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hpt, hp⟩),
      q, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hqt, hq⟩), hd⟩
theorem diam_moveTo_le (A : Finset R2d) (t t' : R2d) (hs : IsFreeSpot A t t') :
    Metric.diam ((moveTo A t t' : Finset R2d) : Set R2d) ≤ Metric.diam (A : Set R2d) := by
  refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
  intro x hx y hy
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with hxt | hx'
  · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with hyt | hy'
    · rw [hxt, hyt, dist_self]
      exact Metric.diam_nonneg
    · rw [hxt]
      exact (hs y (Finset.mem_erase.1 hy').2 (Finset.mem_erase.1 hy').1).2.le
  · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with hyt | hy'
    · rw [hyt, dist_comm]
      exact (hs x (Finset.mem_erase.1 hx').2 (Finset.mem_erase.1 hx').1).2.le
    · exact dist_le_diam A x y (Finset.mem_erase.1 hx').2 (Finset.mem_erase.1 hy').2
theorem triangleFree_moveTo (A : Finset R2d) (t t' : R2d) (hs : IsFreeSpot A t t')
    (hA : TriangleFree A) : TriangleFree (moveTo A t t') := by
  rintro ⟨p, hp, q, hq, r, hr, h1, h2, h3⟩
  have hpq := mem_erase_of_dist_eq_one A t t' hs p q hp hq h1
  have hqr := mem_erase_of_dist_eq_one A t t' hs q r hq hr h2
  exact hA ⟨p, (Finset.mem_erase.1 hpq.1).2, q, (Finset.mem_erase.1 hpq.2).2,
    r, (Finset.mem_erase.1 hqr.2).2, h1, h2, h3⟩
theorem numUnitPairs_moveTo_le (A : Finset R2d) (t t' : R2d) (hs : IsFreeSpot A t t') :
    numUnitPairs (moveTo A t t') ≤ numUnitPairs A := by
  unfold numUnitPairs
  apply Finset.card_le_card
  intro pq hpq
  obtain ⟨x, y⟩ := pq
  rw [mem_unitPairs] at hpq ⊢
  have h := mem_erase_of_dist_eq_one A t t' hs x y hpq.1 hpq.2.1 hpq.2.2
  exact ⟨(Finset.mem_erase.1 h.1).2, (Finset.mem_erase.1 h.2).2, hpq.2.2⟩
theorem numDiamPairs_moveTo_lt (A : Finset R2d) (t t' w : R2d) (hs : IsFreeSpot A t t')
    (ht : t ∈ A) (hw : w ∈ A) (hwt : w ≠ t)
    (htw : dist t w = Metric.diam (A : Set R2d))
    (hpos : 0 < Metric.diam (A : Set R2d))
    (hdiam : Metric.diam ((moveTo A t t' : Finset R2d) : Set R2d) = Metric.diam (A : Set R2d)) :
    numDiamPairs (moveTo A t t') < numDiamPairs A := by
  unfold numDiamPairs
  apply Finset.card_lt_card
  have hsub : diamPairs (moveTo A t t') ⊆ diamPairs A := by
    intro pq hpq
    obtain ⟨x, y⟩ := pq
    rw [mem_diamPairs, hdiam] at hpq
    rw [mem_diamPairs]
    obtain ⟨hx, hy, hd⟩ := hpq
    have key : ∀ z ∈ moveTo A t t', dist t' z ≠ Metric.diam (A : Set R2d) := by
      intro z hz hdz
      rcases Finset.mem_insert.1 hz with hzt | hz'
      · rw [hzt, dist_self] at hdz
        linarith
      · have h1 := (hs z (Finset.mem_erase.1 hz').2 (Finset.mem_erase.1 hz').1).2
        linarith
    have hx' : x ∈ A.erase t := by
      rcases Finset.mem_insert.1 hx with hxt | hx'
      · rw [hxt] at hd
        exact (key y hy hd).elim
      · exact hx'
    have hy' : y ∈ A.erase t := by
      rcases Finset.mem_insert.1 hy with hyt | hy'
      · rw [hyt, dist_comm] at hd
        exact (key x hx hd).elim
      · exact hy'
    exact ⟨(Finset.mem_erase.1 hx').2, (Finset.mem_erase.1 hy').2, hd⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨(t, w), (mem_diamPairs A t w).2 ⟨ht, hw, htw⟩, ?_⟩
  intro hmem
  rw [mem_diamPairs] at hmem
  rcases Finset.mem_insert.1 hmem.1 with htt | ht'
  · have h1 := (hs w hw hwt).2
    rw [← htt, htw] at h1
    linarith
  · exact (Finset.mem_erase.1 ht').1 rfl
theorem diamPoints_subset_core (n : ℕ) (A : Finset R2d) (h : IsLexMinimalOptimum n A) :
    diamPoints A ⊆ core A := by
  intro t htT
  by_contra htC
  obtain ⟨ht, w, hw, htw⟩ := (mem_diamPoints A t).1 htT
  have hmin : IsMinimalOptimum n A := h.1
  have hopt : IsOptimal n A := hmin.1
  have hcard : A.card = n := hopt.1
  have hmd : Erdos99.HasMinDist1 A := hopt.2.1
  have hAmin := ((isOptimal_iff n A).1 hopt).2.2
  have hno : ∀ q ∈ A, dist t q ≠ 1 := by
    intro q hq hd
    exact htC ((mem_core A t).2 ⟨ht, q, hq, hd⟩)
  have hfar : ∀ q ∈ A, q ≠ t → 1 < dist t q := by
    intro q hq hqt
    have h1 : 1 ≤ dist t q := hmd.1 t ht q hq (Ne.symm hqt)
    exact lt_of_le_of_ne h1 (Ne.symm (hno q hq))
  have hD1 : 1 ≤ Metric.diam (A : Set R2d) := one_le_diam A hmd
  have hwt : w ≠ t := by
    intro hEq
    rw [hEq, dist_self] at htw
    linarith
  have hD : 1 < Metric.diam (A : Set R2d) := by
    rw [← htw]
    exact hfar w hw hwt
  obtain ⟨t', hs⟩ := exists_moved_point A t w (Metric.diam (A : Set R2d)) ht hw htw hD
    (fun p hp q hq => dist_le_diam A p q hp hq) hfar
  have hs' : IsFreeSpot A t t' := hs
  have hcardB : (moveTo A t t').card = n := by
    rw [card_moveTo A t t' hs' ht, hcard]
  have hmdB : Erdos99.HasMinDist1 (moveTo A t t') := hasMinDist1_moveTo A t t' hs' hmd hno
  have hdiam : Metric.diam ((moveTo A t t' : Finset R2d) : Set R2d) = Metric.diam (A : Set R2d) :=
    le_antisymm (diam_moveTo_le A t t' hs') (hAmin _ hcardB hmdB)
  have hoptB : IsOptimal n (moveTo A t t') := by
    refine (isOptimal_iff n _).2 ⟨hcardB, hmdB, fun C hC1 hC2 => ?_⟩
    rw [hdiam]
    exact hAmin C hC1 hC2
  have hminB : IsMinimalOptimum n (moveTo A t t') :=
    ⟨hoptB, triangleFree_moveTo A t t' hs' hmin.2.1,
      fun C hC1 hC2 => le_trans (numUnitPairs_moveTo_le A t t' hs') (hmin.2.2 C hC1 hC2)⟩
  have hlt : numDiamPairs (moveTo A t t') < numDiamPairs A :=
    numDiamPairs_moveTo_lt A t t' w hs' ht hw hwt htw (by linarith) hdiam
  exact absurd (h.2 _ hminB) (not_le.2 hlt)
def G3oT : Prop :=
  ¬ ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d),
      Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, IsMinimalOptimum (ν k) (A k) ∧ diamPoints (A k) ⊆ core (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0)
theorem erdos_99_iff_split_diamCore :
    Erdos99.erdos_99_prop ↔ ((∀ ε > 0, G2 ε) ∧ G3oT) := by
  constructor
  · intro h
    have h1 := erdos_99_iff_split.1 h
    refine ⟨h1.1, ?_⟩
    rintro ⟨ν, A, hν, hA, hlim⟩
    exact h1.2 ⟨ν, A, hν, fun k => (hA k).1, hlim⟩
  · rintro ⟨h2, h3⟩
    refine erdos_99_iff_split_lex.2 ⟨h2, ?_⟩
    rintro ⟨ν, A, hν, hA, hlim⟩
    exact h3 ⟨ν, A, hν,
      fun k => ⟨(hA k).1, diamPoints_subset_core (ν k) (A k) (hA k)⟩, hlim⟩
end Erdos99Lean
end

section -- Reduction.Core01#s0
namespace Erdos99Migration
theorem reflTransGenSymmetric {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.head (hsym _ _ hab)
end Erdos99Migration
section Basic
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
namespace Erdos99
def Admissible (n : ℕ) (X : Finset Plane) : Prop :=
  X.card = n ∧ IsSeparated X
def rot (x : Plane) : Plane := !₂[-(x 1), x 0]
def aStar : ℝ := Real.sqrt 3 / 2
def cDensity : ℝ := π / (2 * Real.sqrt 3)
def minDiam (n : ℕ) : ℝ :=
  if h : ∃ X : Finset Plane, X.card = n ∧ EHypR X then diam (Classical.choose h)
  else Real.sqrt (4 * aStar * n / π)
def IsOptimal (n : ℕ) (X : Finset Plane) : Prop :=
  Admissible n X ∧ EHypR X ∧ diam X = minDiam n
def numOptimalClasses (_n : ℕ) : ℕ∞ := ((0 : ℕ) : ℕ∞)
lemma numOptimalClasses_lt_top (n : ℕ) : numOptimalClasses n < ⊤ := by
  unfold numOptimalClasses
  first | exact ENat.coe_lt_top 0 | exact WithTop.coe_lt_top (0 : ℕ) | simp
lemma isOptimal_choose {n : ℕ} (h : ∃ X : Finset Plane, X.card = n ∧ EHypR X) :
    IsOptimal n (Classical.choose h) := by
  have hW := Classical.choose_spec h
  exact ⟨⟨hW.1, hW.2.separated⟩, hW.2, by rw [minDiam, dif_pos h]⟩
lemma dist_le_diam {X : Finset Plane} {x y : Plane} (hx : x ∈ X) (hy : y ∈ X) :
    dist x y ≤ diam X :=
  Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy
lemma IsOptimal.diam_eq {n : ℕ} {X : Finset Plane} (hX : IsOptimal n X) :
    diam X = minDiam n := hX.2.2
lemma IsOptimal.diam_pos {n : ℕ} {X : Finset Plane} (hX : IsOptimal n X) (hn : 2 ≤ n) :
    0 < diam X := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (hX.1.1 ▸ hn : 1 < X.card)
  exact one_pos.trans_le ((hX.1.2 x hx y hy hxy).trans (dist_le_diam hx hy))
lemma card_le_two_diam_add_one_sq {X : Finset Plane} (hX : IsSeparated X) :
    (X.card : ℝ) ≤ (2 * diam X + 1) ^ 2 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp; positivity
  set D := diam X
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hdisj : (X : Set Plane).PairwiseDisjoint (fun x => Metric.ball x (1/2 : ℝ)) := by
    intro x hx y hy hxy
    exact Metric.ball_disjoint_ball (by have := hX x hx y hy hxy; linarith)
  have hsub : (⋃ x ∈ X, Metric.ball x (1/2 : ℝ)) ⊆ Metric.ball x0 (D + 1/2) := by
    refine Set.iUnion₂_subset fun x hx => Metric.ball_subset_ball' ?_
    have := dist_le_diam hx hx0; linarith
  have hmeas := MeasureTheory.measure_mono (μ := (MeasureTheory.volume : MeasureTheory.Measure Plane)) hsub
  rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hmeas
  simp only [MeasureTheory.Measure.addHaar_ball _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    MeasureTheory.Measure.addHaar_ball _ _ (by positivity : (0:ℝ) ≤ D + 1/2), Finset.sum_const,
    finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul] at hmeas
  have hpos : MeasureTheory.volume (Metric.ball (0 : Plane) 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ one_pos).ne'
  have hfin : MeasureTheory.volume (Metric.ball (0 : Plane) 1) ≠ ⊤ :=
    MeasureTheory.measure_ball_lt_top.ne
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hpos hfin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmeas
  nlinarith
lemma minDiam_nonneg_and_card_le (n : ℕ) :
    0 ≤ minDiam n ∧ (n : ℝ) ≤ (2 * minDiam n + 1) ^ 2 := by
  unfold minDiam
  split_ifs with h
  · have hW := Classical.choose_spec h
    refine ⟨Metric.diam_nonneg, ?_⟩
    have h1 := card_le_two_diam_add_one_sq hW.2.separated
    rwa [hW.1] at h1
  · have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.one_le_sqrt]; norm_num
    have ha : (1 : ℝ) / 2 ≤ aStar := by
      unfold aStar; linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hc : (n : ℝ) / 4 ≤ 4 * aStar * (n : ℝ) / π := by
      rw [le_div_iff₀ Real.pi_pos]
      nlinarith [mul_nonneg hn (sub_nonneg.2 Real.pi_le_four), mul_nonneg hn (sub_nonneg.2 ha)]
    have h0 : 0 ≤ 4 * aStar * (n : ℝ) / π := le_trans (by positivity) hc
    generalize 4 * aStar * (n : ℝ) / π = c at hc h0 ⊢
    refine ⟨Real.sqrt_nonneg c, ?_⟩
    nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg c]
lemma tendsto_minDiam : Tendsto minDiam atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_gt_atTop ⌈(2 * |b| + 1) ^ 2⌉₊] with n hn
  have h1 := (minDiam_nonneg_and_card_le n).2
  have h2 : (2 * |b| + 1) ^ 2 < n := (Nat.lt_of_ceil_lt hn)
  have h0 : 0 ≤ minDiam n := (minDiam_nonneg_and_card_le n).1
  by_contra hlt
  push_neg at hlt
  have : 2 * minDiam n + 1 < 2 * |b| + 1 := by linarith [le_abs_self b]
  nlinarith
lemma exists_spread_of_separated_real (S : Finset ℝ) (hS : S.Nonempty)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    ∃ x ∈ S, ∃ y ∈ S, (S.card : ℝ) - 1 ≤ y - x := by
  induction S using Finset.induction_on_max with
  | empty => simp at hS
  | insert a s hlt ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, by simp, a, by simp, by simp⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := ih hs (fun x hx y hy h =>
      hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) h)
    have hya := hlt y hy
    have h1 := hsep a (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) hya.ne'
    rw [abs_of_pos (sub_pos.2 hya)] at h1
    have hcard : ((insert a s).card : ℝ) = s.card + 1 := by
      rw [Finset.card_insert_of_notMem (fun h => (hlt a h).false)]; push_cast; ring
    exact ⟨x, Finset.mem_insert_of_mem hx, a, Finset.mem_insert_self _ _, by linarith⟩
lemma eventually_not_collinear :
    ∀ᶠ n in atTop, ∀ X, IsOptimal n X → ¬ Collinear ℝ (X : Set Plane) :=
  Filter.Eventually.of_forall fun _ _ hX => hX.2.1.notCollinear
end Erdos99
end
end Basic
section DiamGraph
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
namespace Erdos99
def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0
lemma dist_sq_coord (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]
lemma mem_hullVertices_of_diam {X : Finset Plane} {x y : Plane} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) (hd : dist x y = diam X) : x ∈ hullVertices X := by
  refine Finset.mem_filter.2 ⟨hx, mem_extremePoints.2 ⟨subset_convexHull ℝ _ hx, ?_⟩⟩
  have hD : 0 < diam X := hd ▸ dist_pos.2 hxy
  have hsub : convexHull ℝ (X : Set Plane) ⊆ Metric.closedBall y (diam X) :=
    convexHull_min (fun z hz => Metric.mem_closedBall.2 (dist_le_diam hz hy))
      (convex_closedBall _ _)
  intro x₁ h₁ x₂ h₂ hseg
  by_cases h12 : x₁ = x₂
  · subst h12
    rw [openSegment_same] at hseg
    exact ⟨hseg.symm, hseg.symm⟩
  · have := (strictConvex_closedBall ℝ y (diam X)).openSegment_subset (hsub h₁) (hsub h₂) h12 hseg
    rw [interior_closedBall _ hD.ne'] at this
    exact absurd (Metric.mem_ball.1 this) (by rw [hd]; exact lt_irrefl _)
noncomputable def diamNbrs (X : Finset Plane) (x : Plane) : Finset Plane :=
  X.filter (fun y => dist x y = diam X ∧ y ≠ x)
lemma far_aux (a1 a2 b1 b2 e1 e2 D : ℝ) (hD : 0 < D)
    (ha : a1 ^ 2 + a2 ^ 2 = D ^ 2) (hb : b1 ^ 2 + b2 ^ 2 = D ^ 2) (he : e1 ^ 2 + e2 ^ 2 = D ^ 2)
    (h1 : 0 < a1 * e2 - a2 * e1) (h2 : 0 < e1 * b2 - e2 * b1) :
    D ^ 2 < (a1 - e1 - b1) ^ 2 + (a2 - e2 - b2) ^ 2 := by
  have k1 : 0 ≤ (D ^ 2 - (a1 * e1 + a2 * e2)) * (D ^ 2 + (b1 * e1 + b2 * e2)) := by
    apply mul_nonneg <;> nlinarith [sq_nonneg (a1 - e1), sq_nonneg (a2 - e2), sq_nonneg (b1 + e1),
      sq_nonneg (b2 + e2)]
  have k2 := mul_pos h1 h2
  have key : D ^ 2 * ((a1 - e1 - b1) ^ 2 + (a2 - e2 - b2) ^ 2 - D ^ 2) =
      2 * ((D ^ 2 - (a1 * e1 + a2 * e2)) * (D ^ 2 + (b1 * e1 + b2 * e2))) +
        2 * ((a1 * e2 - a2 * e1) * (e1 * b2 - e2 * b1)) := by
    have hD2 : D ^ 2 = e1 ^ 2 + e2 ^ 2 := he.symm
    rw [show (a1 - e1 - b1) ^ 2 + (a2 - e2 - b2) ^ 2 = (a1 ^ 2 + a2 ^ 2) + (e1 ^ 2 + e2 ^ 2) +
      (b1 ^ 2 + b2 ^ 2) - 2 * (a1 * e1 + a2 * e2) - 2 * (a1 * b1 + a2 * b2) +
        2 * (e1 * b1 + e2 * b2) by ring, ha, hb, he]
    rw [hD2]; ring
  have : 0 < D ^ 2 * ((a1 - e1 - b1) ^ 2 + (a2 - e2 - b2) ^ 2 - D ^ 2) := by rw [key]; linarith
  have := (pos_iff_pos_of_mul_pos this).1 (by positivity)
  linarith
lemma inner_pos_aux (u1 u2 v1 v2 D : ℝ) (hu : u1 ^ 2 + u2 ^ 2 = D ^ 2)
    (hv : v1 ^ 2 + v2 ^ 2 = D ^ 2) (huv : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 ≤ D ^ 2) :
    D ^ 2 / 2 ≤ u1 * v1 + u2 * v2 := by nlinarith
lemma parallel_aux (u1 u2 v1 v2 D : ℝ) (hD : 0 < D) (hu : u1 ^ 2 + u2 ^ 2 = D ^ 2)
    (hv : v1 ^ 2 + v2 ^ 2 = D ^ 2) (huv : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 ≤ D ^ 2)
    (hdet : u1 * v2 - u2 * v1 = 0) : u1 = v1 ∧ u2 = v2 := by
  have hp := inner_pos_aux u1 u2 v1 v2 D hu hv huv
  have lag : (u1 * v1 + u2 * v2) ^ 2 + (u1 * v2 - u2 * v1) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by ring
  rw [hdet, hu, hv] at lag
  have hD2 : 0 < D ^ 2 := by positivity
  have hin : u1 * v1 + u2 * v2 = D ^ 2 := by
    have : (u1 * v1 + u2 * v2 - D ^ 2) * (u1 * v1 + u2 * v2 + D ^ 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith
  have hz : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 = 0 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (u1 - v1), sq_nonneg (u2 - v2)]
lemma trans_aux (u1 u2 v1 v2 w1 w2 D : ℝ) (hv : v1 ^ 2 + v2 ^ 2 = D ^ 2) (hD : 0 < D)
    (i1 : 0 < u1 * v1 + u2 * v2) (i2 : 0 < v1 * w1 + v2 * w2)
    (h1 : 0 < u1 * v2 - u2 * v1) (h2 : 0 < v1 * w2 - v2 * w1) : 0 < u1 * w2 - u2 * w1 := by
  have key : (u1 * w2 - u2 * w1) * (v1 ^ 2 + v2 ^ 2) =
      (u1 * v2 - u2 * v1) * (v1 * w1 + v2 * w2) + (v1 * w2 - v2 * w1) * (u1 * v1 + u2 * v2) := by
    ring
  rw [hv] at key
  have : 0 < (u1 * w2 - u2 * w1) * D ^ 2 := by rw [key]; positivity
  exact (pos_iff_pos_of_mul_pos this).2 (by positivity)
lemma diam_far {x y x' y' : Plane} {D : ℝ} (hD : 0 < D) (hxy : dist x y = D)
    (hxx : dist x x' = D) (hyy : dist y y' = D)
    (h1 : 0 < det2 (x' - x) (y - x)) (h2 : 0 < det2 (y' - y) (x - y)) : D < dist x' y' := by
  have e1 := dist_sq_coord x y; have e2 := dist_sq_coord x x'; have e3 := dist_sq_coord y y'
  rw [hxy] at e1; rw [hxx] at e2; rw [hyy] at e3
  simp only [det2, PiLp.sub_apply] at h1 h2
  have := far_aux (x' 0 - x 0) (x' 1 - x 1) (y' 0 - y 0) (y' 1 - y 1) (y 0 - x 0) (y 1 - x 1) D hD
    (by rw [e2]; ring) (by rw [e3]; ring) (by rw [e1]; ring) h1 (by linarith)
  have hlt : D ^ 2 < dist x' y' ^ 2 := by rw [dist_sq_coord]; convert this using 2 <;> ring
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hlt
lemma finset_exists_first {α : Type*} (s : Finset α) (hs : s.Nonempty) (r : α → α → Prop)
    (htrans : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, r a b → r b c → r a c)
    (htot : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b ∨ r b a) :
    ∃ m ∈ s, ∀ y ∈ s, y ≠ m → r m y := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, by simp, fun y hy hne => by simp at hy; exact absurd hy hne⟩
    obtain ⟨m, hm, hmin⟩ := ih ht
      (fun a ha b hb c hc => htrans a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
        c (Finset.mem_insert_of_mem hc))
      (fun a ha b hb => htot a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
    have ham : a ≠ m := fun h => hat (h ▸ hm)
    rcases htot a (Finset.mem_insert_self _ _) m (Finset.mem_insert_of_mem hm) ham with h | h
    · refine ⟨a, Finset.mem_insert_self _ _, fun y hy hne => ?_⟩
      have hyt : y ∈ t := (Finset.mem_insert.1 hy).resolve_left hne
      by_cases hym : y = m
      · exact hym ▸ h
      · exact htrans a (Finset.mem_insert_self _ _) m (Finset.mem_insert_of_mem hm) y hy h
          (hmin y hyt hym)
    · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy hne => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hyt
      · exact h
      · exact hmin y hyt hne
lemma exists_cw_neighbor (X : Finset Plane) (x : Plane) (hN : (diamNbrs X x).Nonempty) :
    ∃ m ∈ diamNbrs X x, ∀ y ∈ diamNbrs X x, y ≠ m → 0 < det2 (m - x) (y - x) := by
  have mem : ∀ y ∈ diamNbrs X x, y ∈ X ∧ dist x y = diam X ∧ y ≠ x := fun y hy => by
    simpa [diamNbrs] using hy
  have nrm : ∀ y ∈ diamNbrs X x, (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = diam X ^ 2 := fun y hy => by
    rw [← (mem y hy).2.1, dist_sq_coord]; ring
  have close : ∀ y ∈ diamNbrs X x, ∀ z ∈ diamNbrs X x,
      (y 0 - x 0 - (z 0 - x 0)) ^ 2 + (y 1 - x 1 - (z 1 - x 1)) ^ 2 ≤ diam X ^ 2 :=
    fun y hy z hz => by
      have := pow_le_pow_left₀ dist_nonneg (dist_le_diam (mem y hy).1 (mem z hz).1) 2
      rw [dist_sq_coord] at this
      convert this using 2 <;> first | ring | rfl
  obtain ⟨y0, hy0⟩ := hN
  have hD : 0 < diam X := (mem y0 hy0).2.1 ▸ dist_pos.2 (mem y0 hy0).2.2.symm
  have inner_pos : ∀ y ∈ diamNbrs X x, ∀ z ∈ diamNbrs X x,
      0 < (y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1) := fun y hy z hz => by
    have := inner_pos_aux _ _ _ _ _ (nrm y hy) (nrm z hz) (close y hy z hz)
    have : 0 < diam X ^ 2 / 2 := by positivity
    linarith
  apply finset_exists_first _ ⟨y0, hy0⟩
  · intro a ha b hb c hc hab hbc
    simp only [det2, PiLp.sub_apply] at hab hbc ⊢
    exact trans_aux _ _ _ _ _ _ _ (nrm b hb) hD (inner_pos a ha b hb) (inner_pos b hb c hc) hab hbc
  · intro a ha b hb hab
    simp only [det2, PiLp.sub_apply]
    by_contra hcon
    push_neg at hcon
    have hdet : (a 0 - x 0) * (b 1 - x 1) - (a 1 - x 1) * (b 0 - x 0) = 0 := by linarith
    obtain ⟨h0, h1⟩ := parallel_aux _ _ _ _ _ hD (nrm a ha) (nrm b hb) (close a ha b hb) hdet
    exact hab (by ext i; fin_cases i <;> simp <;> linarith)
theorem diamPairs_card_le_hullVertices (X : Finset Plane) :
    (diamPairs X).card ≤ (hullVertices X).card := by
  choose! g hg using fun x (h : (diamNbrs X x).Nonempty) => exists_cw_neighbor X x h
  have hsub : diamPairs X ⊆ (hullVertices X).image (fun v => s(v, g v)) := by
    intro p hp
    simp only [diamPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy, hd⟩, rfl⟩ := hp
    have hyN : y ∈ diamNbrs X x := by simp [diamNbrs, hy, hd, hxy.symm]
    have hxN : x ∈ diamNbrs X y := by simp [diamNbrs, hx, dist_comm, hd, hxy]
    obtain ⟨hgx, hgx'⟩ := hg x ⟨y, hyN⟩
    obtain ⟨hgy, hgy'⟩ := hg y ⟨x, hxN⟩
    simp only [Finset.mem_image]
    by_cases h1 : g x = y
    · exact ⟨x, mem_hullVertices_of_diam hx hy hxy hd, by rw [h1]⟩
    by_cases h2 : g y = x
    · refine ⟨y, mem_hullVertices_of_diam hy hx hxy.symm (by rw [dist_comm, hd]), ?_⟩
      rw [h2, Sym2.eq_swap]
    exfalso
    have d1 := hgx' y hyN (Ne.symm h1)
    have d2 := hgy' x hxN (Ne.symm h2)
    have m1 : g x ∈ X ∧ dist x (g x) = diam X := by
      simp only [diamNbrs, Finset.mem_filter] at hgx; exact ⟨hgx.1, hgx.2.1⟩
    have m2 : g y ∈ X ∧ dist y (g y) = diam X := by
      simp only [diamNbrs, Finset.mem_filter] at hgy; exact ⟨hgy.1, hgy.2.1⟩
    have hD : 0 < diam X := hd ▸ dist_pos.2 hxy
    have := diam_far hD hd m1.2 m2.2 d1 d2
    exact absurd (dist_le_diam m1.1 m2.1) (not_le.2 this)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le
end Erdos99
end
end DiamGraph
section Tracks
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
namespace Erdos99
def rhombi (X : Finset Plane) : Finset (Finset Plane) :=
  (X.powersetCard 4).filter (fun S => ∃ a b c d : Plane, S = {a, b, c, d} ∧
    dist a b = 1 ∧ dist b c = 1 ∧ dist c d = 1 ∧ dist d a = 1)
lemma rhombus_diagonals_gt_one {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
    {a b c d : Plane} (hS : ({a, b, c, d} : Finset Plane) ∈ rhombi X)
    (hab : dist a b = 1) (hbc : dist b c = 1) (hcd : dist c d = 1) (hda : dist d a = 1) :
    1 < dist a c ∧ 1 < dist b d := by
  obtain ⟨hP, -⟩ := Finset.mem_filter.1 hS
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hP
  have mem : ∀ x ∈ ({a, b, c, d} : Finset Plane), x ∈ X := fun x hx => hsub hx
  have ha := mem a (by simp); have hb := mem b (by simp)
  have hc := mem c (by simp); have hd := mem d (by simp)
  have hac : a ≠ c := by
    rintro rfl
    have : ({a, b, a, d} : Finset Plane).card ≤ 3 := by
      have : ({a, b, a, d} : Finset Plane) = {a, b, d} := by ext; simp; tauto
      rw [this]; exact Finset.card_le_three
    omega
  have hbd : b ≠ d := by
    rintro rfl
    have : ({a, b, c, b} : Finset Plane).card ≤ 3 := by
      have : ({a, b, c, b} : Finset Plane) = {a, b, c} := by ext; simp; tauto
      rw [this]; exact Finset.card_le_three
    omega
  exact ⟨lt_of_le_of_ne (hX a ha c hc hac) fun h => htri ⟨a, ha, b, hb, c, hc, hab, hbc, h.symm⟩,
    lt_of_le_of_ne (hX b hb d hd hbd) fun h => htri ⟨b, hb, c, hc, d, hd, hbc, hcd, h.symm⟩⟩
def OppositeSides (X : Finset Plane) (e e' : Sym2 Plane) : Prop :=
  ∃ a b c d : Plane, ({a, b, c, d} : Finset Plane) ∈ rhombi X ∧
    dist a b = 1 ∧ dist b c = 1 ∧ dist c d = 1 ∧ dist d a = 1 ∧ e = s(a, b) ∧ e' = s(c, d)
def rhombusEdges (X : Finset Plane) : Finset (Sym2 Plane) :=
  (unitEdges X).filter (fun e => ∃ e', OppositeSides X e e')
def trackOf (X : Finset Plane) (e : Sym2 Plane) : Finset (Sym2 Plane) :=
  (rhombusEdges X).filter (fun e' => Relation.EqvGen (OppositeSides X) e e')
def tracks (X : Finset Plane) : Finset (Finset (Sym2 Plane)) :=
  (rhombusEdges X).image (trackOf X)
def Crosses (T : Finset (Sym2 Plane)) (R : Finset Plane) : Prop :=
  ∃ e ∈ T, ∀ x ∈ e, x ∈ R
def trackLength (X : Finset Plane) (T : Finset (Sym2 Plane)) : ℕ :=
  ((rhombi X).filter (Crosses T)).card
def crossingGraph (X : Finset Plane) : SimpleGraph (Finset (Sym2 Plane)) where
  Adj T T' := T ≠ T' ∧ T ∈ tracks X ∧ T' ∈ tracks X ∧ ∃ R ∈ rhombi X, Crosses T R ∧ Crosses T' R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.imp fun _ hR => ⟨hR.1, hR.2.2, hR.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
end Erdos99
end
end Tracks
section RhombusGeom
open scoped BigOperators Real
noncomputable section
open Classical
namespace Erdos99
lemma rh_lagrange_aux (p0 p1 q0 q1 : ℝ) (hpq : p0^2 + p1^2 = q0^2 + q1^2)
    (hdet : p0 * q1 - p1 * q0 = 0) : (p0 + q0 = 0 ∧ p1 + q1 = 0) ∨ (p0 = q0 ∧ p1 = q1) := by
  have key : ((p0 + q0)^2 + (p1 + q1)^2) * ((p0 - q0)^2 + (p1 - q1)^2) = 0 := by
    linear_combination (p0^2 + p1^2 - q0^2 - q1^2) * hpq + 4 * (p0 * q1 - p1 * q0) * hdet
  rcases mul_eq_zero.1 key with h | h
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith
lemma rh_para_aux (a0 a1 b0 b1 c0 c1 d0 d1 : ℝ) (h1 : (a0-b0)^2+(a1-b1)^2=1)
    (h2 : (b0-c0)^2+(b1-c1)^2=1) (h3 : (c0-d0)^2+(c1-d1)^2=1) (h4 : (d0-a0)^2+(d1-a1)^2=1)
    (hac : a0 ≠ c0 ∨ a1 ≠ c1) (hbd : b0 ≠ d0 ∨ b1 ≠ d1) :
    a0 + c0 = b0 + d0 ∧ a1 + c1 = b1 + d1 := by
  have hp : (b0 - (a0 + c0)/2) * (a0 - c0) + (b1 - (a1 + c1)/2) * (a1 - c1) = 0 := by nlinarith
  have hq : (d0 - (a0 + c0)/2) * (a0 - c0) + (d1 - (a1 + c1)/2) * (a1 - c1) = 0 := by nlinarith
  have hpq : (b0 - (a0 + c0)/2)^2 + (b1 - (a1 + c1)/2)^2 =
      (d0 - (a0 + c0)/2)^2 + (d1 - (a1 + c1)/2)^2 := by nlinarith
  have hdet0 : ((b0 - (a0 + c0)/2) * (d1 - (a1 + c1)/2) - (b1 - (a1 + c1)/2) * (d0 - (a0 + c0)/2))
      * (a0 - c0) = 0 := by
    linear_combination (d1 - (a1 + c1)/2) * hp - (b1 - (a1 + c1)/2) * hq
  have hdet1 : ((b0 - (a0 + c0)/2) * (d1 - (a1 + c1)/2) - (b1 - (a1 + c1)/2) * (d0 - (a0 + c0)/2))
      * (a1 - c1) = 0 := by
    linear_combination -(d0 - (a0 + c0)/2) * hp + (b0 - (a0 + c0)/2) * hq
  have hdet : (b0 - (a0 + c0)/2) * (d1 - (a1 + c1)/2) - (b1 - (a1 + c1)/2) * (d0 - (a0 + c0)/2) = 0 := by
    rcases hac with h | h
    · exact (mul_eq_zero.1 hdet0).resolve_right (sub_ne_zero.2 h)
    · exact (mul_eq_zero.1 hdet1).resolve_right (sub_ne_zero.2 h)
  rcases rh_lagrange_aux _ _ _ _ hpq hdet with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · constructor <;> linarith
  · exfalso; rcases hbd with h | h
    · exact h (by linarith)
    · exact h (by linarith)
lemma plane_ext_iff {x y : Plane} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
lemma coord_ne_of_ne {x y : Plane} (h : x ≠ y) : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
  by_contra hc; push_neg at hc; exact h (plane_ext_iff.2 hc)
lemma rhombus_parallelogram {a b c d : Plane} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : dist a b = 1) (hbc : dist b c = 1) (hcd : dist c d = 1) (hda : dist d a = 1) :
    a + c = b + d := by
  have e1 := dist_sq_coord a b; have e2 := dist_sq_coord b c
  have e3 := dist_sq_coord c d; have e4 := dist_sq_coord d a
  rw [hab] at e1; rw [hbc] at e2; rw [hcd] at e3; rw [hda] at e4
  obtain ⟨h0, h1⟩ := rh_para_aux _ _ _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
    (by linarith) (coord_ne_of_ne hac) (coord_ne_of_ne hbd)
  rw [plane_ext_iff]; simp [h0, h1]
lemma distinct_of_card_four {a b c d : Plane} (h : ({a, b, c, d} : Finset Plane).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have key : ∀ x y z : Plane, ({a, b, c, d} : Finset Plane) ⊆ {x, y, z} → False := by
    intro x y z hs
    have := (Finset.card_le_card hs).trans Finset.card_le_three
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact key a c d (by intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · exact key a b d (by intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · exact key a b c (by intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · exact key a b d (by intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · exact key a b c (by intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · exact key a b c (by intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
lemma inner_sub_eq (x y z w : Plane) : inner ℝ (x - y) (z - w) =
    (x 0 - y 0) * (z 0 - w 0) + (x 1 - y 1) * (z 1 - w 1) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
structure RhombusData (X : Finset Plane) (R : Finset Plane) (a b c d : Plane) : Prop where
  eq : R = {a, b, c, d}
  mem : ({a, b, c, d} : Finset Plane) ∈ rhombi X
  ha : a ∈ X
  hb : b ∈ X
  hc : c ∈ X
  hd : d ∈ X
  hab : dist a b = 1
  hbc : dist b c = 1
  hcd : dist c d = 1
  hda : dist d a = 1
  para : a + c = b + d
  diag1 : 1 < dist a c
  diag2 : 1 < dist b d
  distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
lemma exists_rhombusData {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
    {R : Finset Plane} (hR : R ∈ rhombi X) : ∃ a b c d, RhombusData X R a b c d := by
  obtain ⟨hP, a, b, c, d, rfl, hab, hbc, hcd, hda⟩ := Finset.mem_filter.1 hR
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hP
  have hdist := distinct_of_card_four hcard
  obtain ⟨d1, d2⟩ := rhombus_diagonals_gt_one hX htri hR hab hbc hcd hda
  exact ⟨a, b, c, d, rfl, hR, hsub (by simp), hsub (by simp), hsub (by simp), hsub (by simp),
    hab, hbc, hcd, hda, rhombus_parallelogram hdist.2.1 hdist.2.2.2.2.1 hab hbc hcd hda, d1, d2,
    hdist⟩
lemma RhombusData.abs_inner_lt {X R} {a b c d : Plane} (h : RhombusData X R a b c d) :
    |inner ℝ (a - b) (b - c)| < 1 / 2 := by
  have e1 := dist_sq_coord a b; have e2 := dist_sq_coord b c
  have e5 := dist_sq_coord a c; have e6 := dist_sq_coord b d
  have hp := h.para
  rw [plane_ext_iff] at hp
  simp only [PiLp.add_apply] at hp
  rw [h.hab] at e1; rw [h.hbc] at e2
  have q5 : 1 < dist a c ^ 2 := by nlinarith [h.diag1]
  have q6 : 1 < dist b d ^ 2 := by nlinarith [h.diag2]
  rw [inner_sub_eq, abs_lt]
  have hd0 : d 0 = a 0 + c 0 - b 0 := by linarith [hp.1]
  have hd1 : d 1 = a 1 + c 1 - b 1 := by linarith [hp.2]
  rw [e6, hd0, hd1] at q6
  rw [e5] at q5
  constructor <;> nlinarith
def dv (e : Sym2 Plane) : Plane := e.out.1 - e.out.2
lemma dv_mk (x y : Plane) : dv s(x, y) = x - y ∨ dv s(x, y) = y - x := by
  have h : s((s(x, y)).out.1, (s(x, y)).out.2) = s(x, y) := by simp [Sym2.mk]
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; simp [dv, h1, h2]
  · right; simp [dv, h1, h2]
def SameDir (e f : Sym2 Plane) : Prop := dv e = dv f ∨ dv e = -dv f
lemma SameDir.refl (e : Sym2 Plane) : SameDir e e := Or.inl rfl
lemma SameDir.symm {e f : Sym2 Plane} (h : SameDir e f) : SameDir f e := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])
lemma SameDir.trans {e f g : Sym2 Plane} (h1 : SameDir e f) (h2 : SameDir f g) : SameDir e g := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.trans h2)
  · exact Or.inr (by rw [h1, h2])
  · exact Or.inl (by rw [h1, h2, neg_neg])
lemma abs_inner_of_sameDir {e e' f f' : Sym2 Plane} (he : SameDir e e') (hf : SameDir f f') :
    |inner ℝ (dv e) (dv f)| = |inner ℝ (dv e') (dv f')| := by
  rcases he with he | he <;> rcases hf with hf | hf <;>
    simp [he, hf, inner_neg_left, inner_neg_right, abs_neg]
lemma abs_inner_dv_mk (x y z w : Plane) :
    |inner ℝ (dv s(x, y)) (dv s(z, w))| = |inner ℝ (x - y) (z - w)| := by
  rcases dv_mk x y with h1 | h1 <;> rcases dv_mk z w with h2 | h2 <;> rw [h1, h2] <;>
    simp only [← neg_sub x y, ← neg_sub z w, inner_neg_left, inner_neg_right, abs_neg, neg_neg]
lemma norm_dv_of_mem_unitEdges {X : Finset Plane} {e : Sym2 Plane} (he : e ∈ unitEdges X) :
    ‖dv e‖ = 1 := by
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 he
  simp only [Finset.mem_filter] at hp
  rcases dv_mk x y with h | h <;> rw [h, ← dist_eq_norm]
  · exact hp.2
  · rw [dist_comm]; exact hp.2
lemma oppositeSides_sameDir {X : Finset Plane} {e e' : Sym2 Plane} (h : OppositeSides X e e') :
    SameDir e e' := by
  obtain ⟨a, b, c, d, hR, hab, hbc, hcd, hda, rfl, rfl⟩ := h
  have hcard := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hR).1).2
  have hd := distinct_of_card_four hcard
  have hp := rhombus_parallelogram hd.2.1 hd.2.2.2.2.1 hab hbc hcd hda
  have hcd' : c - d = -(a - b) := by
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm c a, hp, add_comm]
  rcases dv_mk a b with h1 | h1 <;> rcases dv_mk c d with h2 | h2 <;> rw [SameDir, h1, h2]
  · right; rw [hcd', neg_neg]
  · left; rw [← neg_sub c d, hcd', neg_neg]
  · left; rw [hcd', neg_sub]
  · right; rw [← neg_sub c d, hcd']; simp
lemma eqvGen_sameDir {X : Finset Plane} {e f : Sym2 Plane}
    (h : Relation.EqvGen (OppositeSides X) e f) : SameDir e f := by
  induction h with
  | rel _ _ h => exact oppositeSides_sameDir h
  | refl => exact SameDir.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
lemma mem_trackOf {X : Finset Plane} {e f : Sym2 Plane} :
    f ∈ trackOf X e ↔ f ∈ rhombusEdges X ∧ Relation.EqvGen (OppositeSides X) e f :=
  Finset.mem_filter
lemma trackOf_eq_of_eqvGen {X : Finset Plane} {e f : Sym2 Plane}
    (h : Relation.EqvGen (OppositeSides X) e f) : trackOf X e = trackOf X f := by
  ext g
  simp only [mem_trackOf]
  constructor
  · rintro ⟨hg, h'⟩; exact ⟨hg, (h.symm _ _).trans _ _ _ h'⟩
  · rintro ⟨hg, h'⟩; exact ⟨hg, h.trans _ _ _ h'⟩
lemma eq_trackOf_of_mem {X : Finset Plane} {T : Finset (Sym2 Plane)} {e : Sym2 Plane}
    (hT : T ∈ tracks X) (he : e ∈ T) : T = trackOf X e := by
  obtain ⟨e0, -, rfl⟩ := Finset.mem_image.1 hT
  exact trackOf_eq_of_eqvGen (mem_trackOf.1 he).2
lemma mem_trackOf_self {X : Finset Plane} {e : Sym2 Plane} (he : e ∈ rhombusEdges X) :
    e ∈ trackOf X e :=
  mem_trackOf.2 ⟨he, Relation.EqvGen.refl _⟩
lemma exists_rep_of_mem_tracks {X : Finset Plane} {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X) :
    ∃ e ∈ T, e ∈ unitEdges X := by
  obtain ⟨e0, h0, rfl⟩ := Finset.mem_image.1 hT
  exact ⟨e0, mem_trackOf_self h0, (Finset.mem_filter.1 h0).1⟩
lemma sameDir_of_mem_trackOf {X : Finset Plane} {e f : Sym2 Plane} (hf : f ∈ trackOf X e) :
    SameDir f e :=
  (eqvGen_sameDir (mem_trackOf.1 hf).2).symm
namespace RhombusData
variable {X R : Finset Plane} {a b c d : Plane}
lemma rotate (h : RhombusData X R a b c d) : RhombusData X R b c d a := by
  have e : ({b, c, d, a} : Finset Plane) = {a, b, c, d} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h.distinct
  exact ⟨e ▸ h.eq, e ▸ h.mem, h.hb, h.hc, h.hd, h.ha, h.hbc, h.hcd, h.hda, h.hab,
    by rw [add_comm c a, h.para, add_comm], h.diag2, by rw [dist_comm]; exact h.diag1,
    ⟨d4, d5, d1.symm, d6, d2.symm, d3.symm⟩⟩
lemma opp (h : RhombusData X R a b c d) : OppositeSides X s(a, b) s(c, d) :=
  ⟨a, b, c, d, h.mem, h.hab, h.hbc, h.hcd, h.hda, rfl, rfl⟩
lemma unit_ab (h : RhombusData X R a b c d) : s(a, b) ∈ unitEdges X :=
  Finset.mem_image.2 ⟨(a, b), by simp [h.ha, h.hb, h.hab], rfl⟩
lemma rhombusEdge_ab (h : RhombusData X R a b c d) : s(a, b) ∈ rhombusEdges X :=
  Finset.mem_filter.2 ⟨h.unit_ab, _, h.opp⟩
lemma edge_cases (h : RhombusData X R a b c d) {x y : Plane} (hx : x ∈ R) (hy : y ∈ R)
    (hxy : dist x y = 1) :
    s(x, y) = s(a, b) ∨ s(x, y) = s(b, c) ∨ s(x, y) = s(c, d) ∨ s(x, y) = s(d, a) := by
  have d1 := h.diag1; have d2 := h.diag2
  rw [h.eq] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp_all [Sym2.eq_swap, dist_comm]
lemma crosses (h : RhombusData X R a b c d) {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X)
    (hc : Crosses T R) : T = trackOf X s(a, b) ∨ T = trackOf X s(b, c) := by
  obtain ⟨e, heT, hin⟩ := hc
  have hTe := eq_trackOf_of_mem hT heT
  obtain ⟨e0, -, rfl⟩ := Finset.mem_image.1 hT
  have heu : e ∈ unitEdges X := (Finset.mem_filter.1 (mem_trackOf.1 heT).1).1
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 heu
  simp only [Finset.mem_filter] at hp
  have hx := hin x (Sym2.mem_mk_left _ _)
  have hy := hin y (Sym2.mem_mk_right _ _)
  rw [hTe]
  rcases h.edge_cases hx hy hp.2 with e | e | e | e <;> rw [e]
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl (trackOf_eq_of_eqvGen (Relation.EqvGen.rel _ _ h.opp)).symm
  · exact Or.inr (trackOf_eq_of_eqvGen (Relation.EqvGen.rel _ _ h.rotate.opp)).symm
lemma crosses_ab (h : RhombusData X R a b c d) : Crosses (trackOf X s(a, b)) R :=
  ⟨_, mem_trackOf_self h.rhombusEdge_ab, fun z hz => by
    rw [h.eq]; rcases Sym2.mem_iff.1 hz with rfl | rfl <;> simp⟩
lemma abs_inner_dv_lt (h : RhombusData X R a b c d) :
    |inner ℝ (dv s(a, b)) (dv s(b, c))| < 1 / 2 := by
  rw [abs_inner_dv_mk]; exact h.abs_inner_lt
lemma trackOf_ne (h : RhombusData X R a b c d) : trackOf X s(a, b) ≠ trackOf X s(b, c) := by
  intro he
  have hm : s(b, c) ∈ trackOf X s(a, b) := he ▸ mem_trackOf_self h.rotate.rhombusEdge_ab
  have hs := sameDir_of_mem_trackOf hm
  have h1 := h.abs_inner_dv_lt
  rw [abs_inner_of_sameDir (SameDir.refl _) hs, real_inner_self_eq_norm_sq,
    norm_dv_of_mem_unitEdges h.unit_ab] at h1
  norm_num at h1
end RhombusData
theorem rhombus_two_tracks_of_separated {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {R : Finset Plane} (hR : R ∈ rhombi X) :
    ∃ T ∈ tracks X, ∃ T' ∈ tracks X, T ≠ T' ∧
      ∀ T'' ∈ tracks X, Crosses T'' R ↔ (T'' = T ∨ T'' = T') := by
  obtain ⟨a, b, c, d, h⟩ := exists_rhombusData hX htri hR
  refine ⟨_, Finset.mem_image_of_mem _ h.rhombusEdge_ab, _,
    Finset.mem_image_of_mem _ h.rotate.rhombusEdge_ab, h.trackOf_ne, fun T hT => ⟨h.crosses hT, ?_⟩⟩
  rintro (rfl | rfl)
  · exact h.crosses_ab
  · exact h.rotate.crosses_ab
lemma abs_inner_lt_of_adj {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
    {T T' : Finset (Sym2 Plane)} (hadj : (crossingGraph X).Adj T T') {e f : Sym2 Plane}
    (he : e ∈ T) (hf : f ∈ T') : |inner ℝ (dv e) (dv f)| < 1 / 2 := by
  obtain ⟨hne, hT, hT', R, hR, hc, hc'⟩ := hadj
  obtain ⟨a, b, c, d, h⟩ := exists_rhombusData hX htri hR
  have key := h.abs_inner_dv_lt
  rcases h.crosses hT hc with rfl | rfl <;> rcases h.crosses hT' hc' with rfl | rfl
  · exact absurd rfl hne
  · rwa [abs_inner_of_sameDir (sameDir_of_mem_trackOf he) (sameDir_of_mem_trackOf hf)]
  · rw [abs_inner_of_sameDir (sameDir_of_mem_trackOf he) (sameDir_of_mem_trackOf hf),
      real_inner_comm]; exact key
  · exact absurd rfl hne
lemma inner_coord (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
lemma gram_identity (u0 u1 v0 v1 w0 w1 : ℝ) :
    (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) * (w0 ^ 2 + w1 ^ 2)
      - (u0 ^ 2 + u1 ^ 2) * (v0 * w0 + v1 * w1) ^ 2 - (v0 ^ 2 + v1 ^ 2) * (u0 * w0 + u1 * w1) ^ 2
      - (w0 ^ 2 + w1 ^ 2) * (u0 * v0 + u1 * v1) ^ 2
      + 2 * (u0 * v0 + u1 * v1) * (v0 * w0 + v1 * w1) * (u0 * w0 + u1 * w1) = 0 := by
  ring
lemma gram_aux (x y z : ℝ) (g : 1 - y ^ 2 - z ^ 2 - x ^ 2 + 2 * x * y * z = 0)
    (h1 : |x| < 1 / 2) (h2 : |y| < 1 / 2) (h3 : |z| < 1 / 2) : False := by
  have hxyz : |x * y * z| < 1 / 8 := by
    rw [abs_mul, abs_mul]
    have := mul_lt_mul'' (mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)) h3
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
    linarith
  have ex : x ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have ey : y ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  have ez : z ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
  have := neg_abs_le (x * y * z)
  linarith
lemma no_three_spread_unit_vectors (u v w : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h1 : |inner ℝ u v| < 1 / 2) (h2 : |inner ℝ v w| < 1 / 2) (h3 : |inner ℝ u w| < 1 / 2) :
    False := by
  have nu : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq u; rw [hu, inner_coord] at this; linarith
  have nv : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq v; rw [hv, inner_coord] at this; linarith
  have nw : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq w; rw [hw, inner_coord] at this; linarith
  rw [inner_coord] at h1 h2 h3
  have gram := gram_identity (u 0) (u 1) (v 0) (v 1) (w 0) (w 1)
  rw [nu, nv, nw] at gram
  exact gram_aux _ _ _ (by linarith) h1 h2 h3
theorem crossingGraph_cliqueFree_of_separated {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) : (crossingGraph X).CliqueFree 3 := by
  intro s hs
  obtain ⟨T1, T2, T3, h12, h13, h23, rfl⟩ := SimpleGraph.is3Clique_iff.1 hs
  obtain ⟨e1, he1, hu1⟩ := exists_rep_of_mem_tracks h12.2.1
  obtain ⟨e2, he2, hu2⟩ := exists_rep_of_mem_tracks h12.2.2.1
  obtain ⟨e3, he3, hu3⟩ := exists_rep_of_mem_tracks h13.2.2.1
  exact no_three_spread_unit_vectors _ _ _ (norm_dv_of_mem_unitEdges hu1)
    (norm_dv_of_mem_unitEdges hu2) (norm_dv_of_mem_unitEdges hu3)
    (abs_inner_lt_of_adj hX htri h12 he1 he2) (abs_inner_lt_of_adj hX htri h23 he2 he3)
    (abs_inner_lt_of_adj hX htri h13 he1 he3)
end Erdos99
end
end RhombusGeom
section Rows
open scoped BigOperators Real
noncomputable section
open Classical Module
namespace Erdos99
lemma inner_rot_self (z : Plane) : inner ℝ z (rot z) = 0 := by
  simp [rot, PiLp.inner_apply, Fin.sum_univ_two]; ring
end Erdos99
end
end Rows
section TrackLength
open scoped BigOperators Real
noncomputable section
open Classical
namespace Erdos99
def mid (e : Sym2 Plane) : Plane := (1 / 2 : ℝ) • (e.out.1 + e.out.2)
lemma mid_mk (x y : Plane) : mid s(x, y) = (1 / 2 : ℝ) • (x + y) := by
  have h : s((s(x, y)).out.1, (s(x, y)).out.2) = s(x, y) := by simp [Sym2.mk]
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [mid, h1, h2]
  · simp [mid, h1, h2, add_comm]
lemma rot_neg (u : Plane) : rot (-u) = -rot u := by
  ext i; fin_cases i <;> simp [rot]
lemma norm_sq_coord (w : Plane) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]; ring
lemma inner_rot_coord (w u : Plane) : inner ℝ w (rot u) = -(w 0 * u 1) + w 1 * u 0 := by
  rw [inner_coord]; simp [rot]
lemma inner_sq_add_inner_rot_sq (u w : Plane) :
    inner ℝ w u ^ 2 + inner ℝ w (rot u) ^ 2 = ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [inner_rot_coord, inner_coord, norm_sq_coord, norm_sq_coord]; ring
lemma inner_eq_frame (u w1 w2 : Plane) (hu : ‖u‖ = 1) :
    inner ℝ w1 w2 = inner ℝ w1 u * inner ℝ w2 u + inner ℝ w1 (rot u) * inner ℝ w2 (rot u) := by
  have h := norm_sq_coord u
  rw [hu] at h
  rw [inner_rot_coord, inner_rot_coord, inner_coord, inner_coord, inner_coord]
  linear_combination (w1 0 * w2 0 + w1 1 * w2 1) * h
lemma norm_sub_lt_one_of_same_side (u w1 w2 : Plane) (hu : ‖u‖ = 1) (hw1 : ‖w1‖ = 1)
    (hw2 : ‖w2‖ = 1) (h1 : |inner ℝ w1 u| < 1 / 2) (h2 : |inner ℝ w2 u| < 1 / 2)
    (hs : 0 < inner ℝ w1 (rot u) * inner ℝ w2 (rot u)) : ‖w1 - w2‖ < 1 := by
  have e1 := inner_sq_add_inner_rot_sq u w1
  have e2 := inner_sq_add_inner_rot_sq u w2
  rw [hu, hw1] at e1; rw [hu, hw2] at e2
  have hframe := inner_eq_frame u w1 w2 hu
  set a1 := inner ℝ w1 u; set a2 := inner ℝ w2 u
  set b1 := inner ℝ w1 (rot u); set b2 := inner ℝ w2 (rot u)
  have ha1 : a1 ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg a1]
  have ha2 : a2 ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg a2]
  have hb : 9 / 16 < (b1 * b2) ^ 2 := by
    rw [mul_pow]; nlinarith
  have hb' : 3 / 4 < b1 * b2 := by nlinarith
  have ha : -(1 / 4) < a1 * a2 := by
    have := abs_mul a1 a2
    have : |a1 * a2| < 1 / 4 := by
      rw [abs_mul]
      have := mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _); linarith
    linarith [neg_abs_le (a1 * a2)]
  have hsq : ‖w1 - w2‖ ^ 2 < 1 := by
    rw [@norm_sub_sq_real, hw1, hw2, hframe]; nlinarith
  nlinarith [norm_nonneg (w1 - w2)]
lemma aStar_lt_of_sq {x : ℝ} (hx : 0 < x) (h : 3 / 4 < x ^ 2) : aStar < x := by
  unfold aStar
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 ≤ √3 := Real.sqrt_nonneg 3
  nlinarith
lemma rhombusData_of_mem {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
    {a b c d : Plane} (hR : ({a, b, c, d} : Finset Plane) ∈ rhombi X)
    (hab : dist a b = 1) (hbc : dist b c = 1) (hcd : dist c d = 1) (hda : dist d a = 1) :
    RhombusData X {a, b, c, d} a b c d := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hR).1
  have hdist := distinct_of_card_four hcard
  obtain ⟨d1, d2⟩ := rhombus_diagonals_gt_one hX htri hR hab hbc hcd hda
  exact ⟨rfl, hR, hsub (by simp), hsub (by simp), hsub (by simp), hsub (by simp),
    hab, hbc, hcd, hda, rhombus_parallelogram hdist.2.1 hdist.2.2.2.2.1 hab hbc hcd hda, d1, d2,
    hdist⟩
lemma oppositeSides_data {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
    {e f : Sym2 Plane} (h : OppositeSides X e f) :
    ∃ a b c d, RhombusData X {a, b, c, d} a b c d ∧ e = s(a, b) ∧ f = s(c, d) := by
  obtain ⟨a, b, c, d, hR, hab, hbc, hcd, hda, rfl, rfl⟩ := h
  exact ⟨a, b, c, d, rhombusData_of_mem hX htri hR hab hbc hcd hda, rfl, rfl⟩
lemma oppositeSides_symm {X : Finset Plane} {e f : Sym2 Plane} (h : OppositeSides X e f) :
    OppositeSides X f e := by
  obtain ⟨a, b, c, d, hR, hab, hbc, hcd, hda, rfl, rfl⟩ := h
  refine ⟨c, d, a, b, ?_, hcd, hda, hab, hbc, rfl, rfl⟩
  have : ({c, d, a, b} : Finset Plane) = {a, b, c, d} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rwa [this]
def ht (u : Plane) (e : Sym2 Plane) : ℝ := inner ℝ (mid e) (rot u)
def DirOf (u : Plane) (e : Sym2 Plane) : Prop := dv e = u ∨ dv e = -u
lemma RhombusData.c_eq {X R : Finset Plane} {a b c d : Plane} (h : RhombusData X R a b c d) :
    c = b + (d - a) := by
  have := h.para
  calc c = (a + c) - a := by abel
    _ = b + (d - a) := by rw [this]; abel
lemma RhombusData.step {X R : Finset Plane} {a b c d u : Plane} (h : RhombusData X R a b c d)
    (hdir : DirOf u s(a, b)) :
    ht u s(c, d) - ht u s(a, b) = inner ℝ (d - a) (rot u) ∧ |inner ℝ (d - a) u| < 1 / 2 ∧
      ‖d - a‖ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ht, ht, ← inner_sub_left, mid_mk, mid_mk, h.c_eq]
    congr 1
    module
  · have key := h.abs_inner_lt
    have hbc : b - c = -(d - a) := by rw [h.c_eq]; abel
    rw [hbc, inner_neg_right, abs_neg, real_inner_comm] at key
    have hu' : u = a - b ∨ u = -(a - b) := by
      rcases hdir with hd | hd <;> rcases dv_mk a b with h1 | h1 <;> rw [h1] at hd
      · exact Or.inl hd.symm
      · right; rw [← hd, neg_sub]
      · right; rw [← neg_neg u, ← hd]
      · left; rw [← neg_neg u, ← hd, neg_sub]
    rcases hu' with rfl | rfl
    · exact key
    · rw [inner_neg_right, abs_neg]; exact key
  · rw [← dist_eq_norm]; exact h.hda
lemma sq_gap_of_step {u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : |inner ℝ w u| < 1 / 2) :
    3 / 4 < inner ℝ w (rot u) ^ 2 := by
  have e := inner_sq_add_inner_rot_sq u w
  rw [hu, hw] at e
  have : inner ℝ w u ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ w u)]
  linarith
section
variable {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
include hX htri
lemma step_sq_gap {u : Plane} (hu : ‖u‖ = 1) {e f : Sym2 Plane} (hd : DirOf u e)
    (h : OppositeSides X e f) : 3 / 4 < (ht u f - ht u e) ^ 2 := by
  obtain ⟨a, b, c, d, hR, rfl, rfl⟩ := oppositeSides_data hX htri h
  obtain ⟨g, i, n⟩ := hR.step hd
  rw [g]; exact sq_gap_of_step hu n i
lemma opp_unique {u : Plane} (hu : ‖u‖ = 1) {e f1 f2 : Sym2 Plane} (hd : DirOf u e)
    (o1 : OppositeSides X e f1) (o2 : OppositeSides X e f2)
    (hs : 0 < (ht u f1 - ht u e) * (ht u f2 - ht u e)) : f1 = f2 := by
  obtain ⟨a1, b1, c1, d1, h1, he1, rfl⟩ := oppositeSides_data hX htri o1
  obtain ⟨a2, b2, c2, d2, h2, he2, rfl⟩ := oppositeSides_data hX htri o2
  obtain ⟨g1, i1, n1⟩ := h1.step (he1 ▸ hd)
  obtain ⟨g2, i2, n2⟩ := h2.step (he2 ▸ hd)
  have g1' : ht u s(c1, d1) - ht u e = inner ℝ (d1 - a1) (rot u) := by rw [he1]; exact g1
  have g2' : ht u s(c2, d2) - ht u e = inner ℝ (d2 - a2) (rot u) := by rw [he2]; exact g2
  rw [g1', g2'] at hs
  have hclose := norm_sub_lt_one_of_same_side u _ _ hu n1 n2 i1 i2 hs
  have hc1 := h1.c_eq
  have hc2 := h2.c_eq
  have hsep : ∀ x ∈ X, ∀ y ∈ X, dist x y < 1 → x = y := fun x hx y hy hxy => by
    by_contra hne; exact absurd (hX x hx y hy hne) (not_le.2 hxy)
  rcases Sym2.eq_iff.1 (he1.symm.trans he2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hdd : d1 = d2 := hsep _ h1.hd _ h2.hd (by
      rw [dist_eq_norm, show d1 - d2 = (d1 - a1) - (d2 - a1) by abel]; exact hclose)
    subst hdd
    rw [hc1, hc2]
  · have hdc : d1 = c2 := hsep _ h1.hd _ h2.hc (by
      rw [dist_eq_norm, hc2, show d1 - (a1 + (d2 - b1)) = (d1 - a1) - (d2 - b1) by abel]
      exact hclose)
    have hw : d1 - a1 = d2 - b1 := by
      rw [hdc, hc2]; abel
    have hcd : c1 = d2 := by rw [hc1, hw]; abel
    rw [hcd, hdc, Sym2.eq_swap]
end
lemma aStar_pos : 0 < aStar := by unfold aStar; positivity
lemma opp_mem_track {X : Finset Plane} {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X)
    {e f : Sym2 Plane} (he : e ∈ T) (h : OppositeSides X e f) : f ∈ T := by
  rw [eq_trackOf_of_mem hT he]
  refine mem_trackOf.2 ⟨Finset.mem_filter.2 ⟨?_, e, oppositeSides_symm h⟩,
    Relation.EqvGen.rel _ _ h⟩
  obtain ⟨a, b, c, d, hR, hab, hbc, hcd, hda, rfl, rfl⟩ := h
  have hsub := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hR).1).1
  exact Finset.mem_image.2 ⟨(c, d), by simp [hsub (by simp : c ∈ _), hsub (by simp : d ∈ _), hcd],
    rfl⟩
def upE (X : Finset Plane) (u : Plane) (e : Sym2 Plane) : Sym2 Plane :=
  if h : ∃ f, OppositeSides X e f ∧ ht u e < ht u f then h.choose else e
lemma upE_spec {X : Finset Plane} {u : Plane} {e : Sym2 Plane} (hne : upE X u e ≠ e) :
    OppositeSides X e (upE X u e) ∧ ht u e < ht u (upE X u e) := by
  by_cases h : ∃ f, OppositeSides X e f ∧ ht u e < ht u f
  · simp only [upE, dif_pos h]; exact h.choose_spec
  · simp [upE, dif_neg h] at hne
section
variable {X : Finset Plane} (hX : IsSeparated X) (htri : ¬ HasUnitTriangle X)
  {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X) {u : Plane} (hu : ‖u‖ = 1)
  (hdir : ∀ e ∈ T, DirOf u e)
include hX htri hT hu hdir
omit hT in
lemma upE_eq {e f : Sym2 Plane} (he : e ∈ T) (o : OppositeSides X e f) (hlt : ht u e < ht u f) :
    upE X u e = f := by
  have hex : ∃ f, OppositeSides X e f ∧ ht u e < ht u f := ⟨f, o, hlt⟩
  have hs : OppositeSides X e (upE X u e) ∧ ht u e < ht u (upE X u e) := by
    simp only [upE, dif_pos hex]; exact hex.choose_spec
  exact opp_unique hX htri hu (hdir e he) hs.1 o (mul_pos (by linarith [hs.2]) (by linarith))
omit hX htri hu hdir in
lemma upE_mem {e : Sym2 Plane} (he : e ∈ T) : upE X u e ∈ T := by
  by_cases h : upE X u e = e
  · rwa [h]
  · exact opp_mem_track hT he (upE_spec h).1
omit hT in
lemma upE_gap {e : Sym2 Plane} (he : e ∈ T) (hne : upE X u e ≠ e) :
    ht u e + aStar < ht u (upE X u e) := by
  obtain ⟨o, hlt⟩ := upE_spec hne
  have := aStar_lt_of_sq (by linarith) (step_sq_gap hX htri hu (hdir e he) o)
  linarith
omit hX htri hu hdir in
lemma iterate_upE_mem {m : Sym2 Plane} (hm : m ∈ T) (k : ℕ) : (upE X u)^[k] m ∈ T := by
  induction k with
  | zero => exact hm
  | succ k ih => rw [Function.iterate_succ_apply']; exact upE_mem hT ih
lemma iterate_upE_mono {m : Sym2 Plane} (hm : m ∈ T) (i j : ℕ) (hij : i ≤ j) :
    (upE X u)^[j] m = (upE X u)^[i] m ∨
      ht u ((upE X u)^[i] m) + aStar < ht u ((upE X u)^[j] m) := by
  induction j, hij using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ j hij ih =>
    rw [Function.iterate_succ_apply']
    set x := (upE X u)^[j] m
    have hx : x ∈ T := iterate_upE_mem (u := u) hT hm j
    by_cases h : upE X u x = x
    · rw [h]; exact ih
    · have hg := upE_gap hX htri hu hdir hx h
      have hpos := aStar_pos
      right
      rcases ih with ih | ih
      · rw [← ih]; exact hg
      · linarith
lemma mem_range_iterate {m : Sym2 Plane} (hm : m ∈ T) (hmin : ∀ f ∈ T, ht u m ≤ ht u f)
    {f : Sym2 Plane} (hf : f ∈ T) : ∃ k, (upE X u)^[k] m = f := by
  have hclos : ∀ x y, (∃ k, (upE X u)^[k] m = x) → OppositeSides X x y →
      ∃ k, (upE X u)^[k] m = y := by
    rintro x y ⟨k, rfl⟩ o
    have hx := iterate_upE_mem (u := u) hT hm k
    have hy := opp_mem_track hT hx o
    have hgap := step_sq_gap hX htri hu (hdir _ hx) o
    rcases lt_or_gt_of_ne (show ht u ((upE X u)^[k] m) ≠ ht u y from fun h => by
      rw [h, sub_self] at hgap; norm_num at hgap) with hlt | hlt
    · exact ⟨k + 1, by rw [Function.iterate_succ_apply']; exact upE_eq hX htri hu hdir hx o hlt⟩
    · induction k with
      | zero =>
        exact absurd (hmin y hy) (not_le.2 (by simpa using hlt))
      | succ k ih =>
        set z := (upE X u)^[k] m
        have hz : z ∈ T := iterate_upE_mem (u := u) hT hm k
        rw [Function.iterate_succ_apply'] at o hx hgap hlt
        by_cases h : upE X u z = z
        · rw [h] at o hx hgap hlt; exact ih o hx hgap hlt
        · obtain ⟨o', hlt'⟩ := upE_spec h
          refine ⟨k, opp_unique hX htri hu (hdir _ hx) (oppositeSides_symm o') o
            (mul_pos_of_neg_of_neg (by linarith) (by linarith))⟩
  have hTm := eq_trackOf_of_mem hT hm
  rw [hTm] at hf
  have heq := (mem_trackOf.1 hf).2
  suffices H : ∀ a b, Relation.EqvGen (OppositeSides X) a b →
      ((∃ k, (upE X u)^[k] m = a) ↔ (∃ k, (upE X u)^[k] m = b)) from
    (H m f heq).1 ⟨0, rfl⟩
  intro a b hab
  induction hab with
  | rel a b h => exact ⟨fun ha => hclos a b ha h, fun hb => hclos b a hb (oppositeSides_symm h)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
lemma ht_sep {e f : Sym2 Plane} (he : e ∈ T) (hf : f ∈ T) (hne : e ≠ f) :
    aStar < |ht u e - ht u f| := by
  obtain ⟨m, hm, hmin⟩ := T.exists_min_image (ht u) ⟨e, he⟩
  obtain ⟨i, rfl⟩ := mem_range_iterate hX htri hT hu hdir hm hmin he
  obtain ⟨j, rfl⟩ := mem_range_iterate hX htri hT hu hdir hm hmin hf
  rcases le_total i j with hij | hij
  · rcases iterate_upE_mono hX htri hT hu hdir hm i j hij with h | h
    · exact absurd h.symm hne
    · rw [abs_sub_comm, abs_of_pos (by linarith [aStar_pos])]; linarith
  · rcases iterate_upE_mono hX htri hT hu hdir hm j i hij with h | h
    · exact absurd h hne
    · rw [abs_of_pos (by linarith [aStar_pos])]; linarith
end
lemma norm_rot (u : Plane) : ‖rot u‖ = ‖u‖ := by
  have h1 := norm_sq_coord (rot u)
  have h2 := norm_sq_coord u
  have e0 : rot u 0 = -(u 1) := by simp [rot]
  have e1 : rot u 1 = u 0 := by simp [rot]
  rw [e0, e1] at h1
  have : ‖rot u‖ ^ 2 = ‖u‖ ^ 2 := by rw [h1, h2]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
lemma trackLength_add_one_le_card {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X) :
    trackLength X T + 1 ≤ T.card := by
  obtain ⟨e0, he0, hu0⟩ := exists_rep_of_mem_tracks hT
  set u := dv e0
  have hu : ‖u‖ = 1 := norm_dv_of_mem_unitEdges hu0
  have hTe0 := eq_trackOf_of_mem hT he0
  have hdir : ∀ e ∈ T, DirOf u e := fun e he => by
    rw [hTe0] at he; exact sameDir_of_mem_trackOf he
  have hunit : ∀ e ∈ T, e ∈ unitEdges X := fun e he => by
    rw [hTe0] at he; exact (Finset.mem_filter.1 (mem_trackOf.1 he).1).1
  set Tup := T.filter (fun e => ∃ f, OppositeSides X e f ∧ ht u e < ht u f)
  have h1 : trackLength X T ≤ Tup.card := by
    refine Finset.card_le_card_of_forall_subsingleton
      (fun R e => ∃ f, OppositeSides X e f ∧ ht u e < ht u f ∧ ∀ z, z ∈ R ↔ (z ∈ e ∨ z ∈ f))
      ?_ ?_
    · intro R hR
      obtain ⟨hR, hc⟩ := Finset.mem_filter.1 hR
      obtain ⟨a, b, c, d, h⟩ := exists_rhombusData hX htri hR
      have key : ∀ {a b c d : Plane}, RhombusData X R a b c d → T = trackOf X s(a, b) →
          ∃ e ∈ Tup, ∃ f, OppositeSides X e f ∧ ht u e < ht u f ∧
            ∀ z, z ∈ R ↔ (z ∈ e ∨ z ∈ f) := by
        intro a b c d h hTab
        have hab : s(a, b) ∈ T := hTab ▸ mem_trackOf_self h.rhombusEdge_ab
        have hcd : s(c, d) ∈ T := opp_mem_track hT hab h.opp
        have hmem : ∀ z, z ∈ R ↔ (z ∈ s(a, b) ∨ z ∈ s(c, d)) := fun z => by
          rw [h.eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]; tauto
        have hgap := step_sq_gap hX htri hu (hdir _ hab) h.opp
        rcases lt_or_gt_of_ne (show ht u s(a, b) ≠ ht u s(c, d) from fun he => by
          rw [he, sub_self] at hgap; norm_num at hgap) with hlt | hlt
        · exact ⟨_, Finset.mem_filter.2 ⟨hab, _, h.opp, hlt⟩, _, h.opp, hlt, hmem⟩
        · exact ⟨_, Finset.mem_filter.2 ⟨hcd, _, oppositeSides_symm h.opp, hlt⟩, _,
            oppositeSides_symm h.opp, hlt, fun z => (hmem z).trans or_comm⟩
      rcases h.crosses hT hc with hTab | hTbc
      · exact key h hTab
      · exact key h.rotate hTbc
    · intro e he R1 hR1 R2 hR2
      obtain ⟨f1, o1, l1, m1⟩ := hR1.2
      obtain ⟨f2, o2, l2, m2⟩ := hR2.2
      have hf : f1 = f2 := opp_unique hX htri hu (hdir e (Finset.mem_filter.1 he).1) o1 o2
        (mul_pos (by linarith) (by linarith))
      subst hf
      ext z; rw [m1, m2]
  obtain ⟨top, htop, hmax⟩ := T.exists_max_image (ht u) ⟨e0, he0⟩
  have h2 : Tup.card + 1 ≤ T.card := by
    have hss : Tup ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have : top ∈ Tup := heq ▸ htop
      obtain ⟨f, o, hlt⟩ := (Finset.mem_filter.1 this).2
      exact absurd (hmax f (opp_mem_track hT htop o)) (not_le.2 hlt)
    exact Finset.card_lt_card hss
  omega
end Erdos99
end
end TrackLength
section HullPerimeter
open scoped BigOperators Real
open MeasureTheory
noncomputable section
open Classical
namespace Erdos99
lemma integral_abs_cos_pi : ∫ x in (0:ℝ)..π, |Real.cos x| = 2 := by
  have hper : Function.Periodic (fun x => |Real.cos x|) π := fun x => by
    simp [Real.cos_add_pi]
  have h1 := hper.intervalIntegral_add_eq 0 (-(π/2))
  simp only [zero_add] at h1
  rw [h1, show -(π/2) + π = π/2 by ring]
  rw [intervalIntegral.integral_congr (g := Real.cos) (fun x hx => by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx))]
  simp [integral_cos]; norm_num
lemma integral_abs_lin (a b : ℝ) :
    ∫ x in (0:ℝ)..π, |a * Real.cos x + b * Real.sin x| = 2 * √(a ^ 2 + b ^ 2) := by
  set z : ℂ := ⟨a, b⟩
  have ha : ‖z‖ * Real.cos (Complex.arg z) = a := Complex.norm_mul_cos_arg z
  have hb : ‖z‖ * Real.sin (Complex.arg z) = b := Complex.norm_mul_sin_arg z
  have hr : ‖z‖ = √(a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
  have e : ∀ x, a * Real.cos x + b * Real.sin x = ‖z‖ * Real.cos (x - Complex.arg z) := by
    intro x; rw [Real.cos_sub, ← ha, ← hb]; ring
  simp_rw [e, abs_mul, abs_norm]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
    (fun x => |Real.cos x|)]
  have hper : Function.Periodic (fun x => |Real.cos x|) π := fun x => by
    simp [Real.cos_add_pi]
  have h1 := hper.intervalIntegral_add_eq (0 - Complex.arg z) 0
  simp only [zero_add] at h1
  rw [show π - Complex.arg z = (0 - Complex.arg z) + π by ring, h1, integral_abs_cos_pi, hr]
  ring
lemma det2_comb (d a b q : Plane) (l : ℝ) :
    det2 d ((1 - l) • a + l • b - q) = (1 - l) * det2 d (a - q) + l * det2 d (b - q) := by
  simp [det2]; ring
lemma det2_self_smul (d : Plane) (l : ℝ) : det2 d (l • d) = 0 := by
  simp [det2]; ring
lemma det2_rot (d n : Plane) : det2 d (rot n) = inner ℝ d n := by
  rw [inner_coord]; simp [det2, rot]
lemma det2_sub_right (d a b : Plane) : det2 d (a - b) = det2 d a - det2 d b := by
  simp [det2]; ring
lemma det2_smul_right (d a : Plane) (l : ℝ) : det2 d (l • a) = l * det2 d a := by
  simp [det2]; ring
lemma eq_smul_of_det2_eq_zero {d z : Plane} (hd : d ≠ 0) (h : det2 d z = 0) :
    ∃ s : ℝ, z = s • d := by
  have hn : d 0 ^ 2 + d 1 ^ 2 ≠ 0 := by
    intro h0
    apply hd
    have h1 : d 0 = 0 := by nlinarith
    have h2 : d 1 = 0 := by nlinarith
    rw [plane_ext_iff]; simp [h1, h2]
  refine ⟨(z 0 * d 0 + z 1 * d 1) / (d 0 ^ 2 + d 1 ^ 2), ?_⟩
  unfold det2 at h
  rw [plane_ext_iff]
  simp only [PiLp.smul_apply, smul_eq_mul]
  constructor
  · field_simp; linear_combination (-(d 1)) * h
  · field_simp; linear_combination (d 0) * h
section
variable {X : Finset Plane}
lemma mem_of_mem_hullVertices {x : Plane} (hx : x ∈ hullVertices X) : x ∈ X :=
  (Finset.mem_filter.1 hx).1
lemma extreme_of_mem_hullVertices {x : Plane} (hx : x ∈ hullVertices X) :
    x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set Plane)) :=
  (Finset.mem_filter.1 hx).2
lemma not_mem_openSegment_of_hull {u v w : Plane} (hu : u ∈ hullVertices X) (hv : v ∈ X)
    (hw : w ∈ X) (hvu : v ≠ u) (h : u ∈ openSegment ℝ v w) : False :=
  hvu ((mem_extremePoints.1 (extreme_of_mem_hullVertices hu)).2 v
    (subset_convexHull ℝ _ hv) w (subset_convexHull ℝ _ hw) h).1
lemma hullVertices_not_collinear {u v w : Plane} (hu : u ∈ hullVertices X)
    (hv : v ∈ hullVertices X) (hw : w ∈ hullVertices X) (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hdet : det2 (v - u) (w - u) = 0) : False := by
  have hd : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  obtain ⟨s, hs⟩ := eq_smul_of_det2_eq_zero hd hdet
  have hv' := mem_of_mem_hullVertices hv
  have hw' := mem_of_mem_hullVertices hw
  have hu' := mem_of_mem_hullVertices hu
  have hwu : w = u + s • (v - u) := by rw [← hs]; abel
  rcases lt_trichotomy s 0 with h0 | h0 | h0
  ·
    refine not_mem_openSegment_of_hull hu hv' hw' huv.symm ⟨-s / (1 - s), 1 / (1 - s),
      div_pos (by linarith) (by linarith), div_pos one_pos (by linarith), ?_, ?_⟩
    · have : (1 - s) ≠ 0 := by linarith
      field_simp; ring
    · rw [hwu]
      have : (1 - s) ≠ 0 := by linarith
      rw [plane_ext_iff]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      constructor <;> field_simp <;> ring
  · exact huw (by rw [hwu, h0, zero_smul, add_zero])
  · rcases lt_trichotomy s 1 with h1 | h1 | h1
    ·
      refine not_mem_openSegment_of_hull hw hu' hv' huw ⟨1 - s, s, by linarith, h0, by ring, ?_⟩
      rw [hwu]; module
    · exact hvw (by rw [hwu, h1, one_smul]; abel)
    ·
      refine not_mem_openSegment_of_hull hv hu' hw' huv ⟨1 - 1 / s, 1 / s,
        by rw [sub_pos, div_lt_one (by linarith)]; exact h1, by positivity, by ring, ?_⟩
      rw [hwu]
      have : s ≠ 0 := by linarith
      rw [plane_ext_iff]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      constructor <;> field_simp <;> ring
lemma exists_exposing {v : Plane} (hv : v ∈ hullVertices X) :
    ∃ g : Plane, ∀ x ∈ X, x ≠ v → inner ℝ (x - v) g < 0 := by
  set t := convexHull ℝ ((X : Set Plane) \ {v})
  have hvt : v ∉ t := by
    intro h
    have h1 : v ∈ Set.extremePoints ℝ t :=
      inter_extremePoints_subset_extremePoints_of_subset
        (convexHull_mono Set.diff_subset) ⟨h, extreme_of_mem_hullVertices hv⟩
    have := extremePoints_convexHull_subset h1
    exact this.2 rfl
  obtain ⟨f, u, hfu, hb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((X.finite_toSet.diff).isCompact_convexHull (𝕜 := ℝ) |>.isClosed) hvt
  refine ⟨-(InnerProductSpace.toDual ℝ Plane).symm f, fun x hx hxv => ?_⟩
  have hx' : x ∈ t := subset_convexHull ℝ _ ⟨hx, hxv⟩
  rw [inner_neg_right, real_inner_comm, InnerProductSpace.toDual_symm_apply, map_sub]
  linarith [hb x hx']
lemma frame_det2 (a z g : Plane) :
    inner ℝ a g * inner ℝ z (rot g) - inner ℝ a (rot g) * inner ℝ z g = ‖g‖ ^ 2 * det2 a z := by
  rw [inner_rot_coord, inner_rot_coord, inner_coord, inner_coord, norm_sq_coord]
  simp [det2]; ring
def hullPairs (X : Finset Plane) : Finset (Plane × Plane) :=
  (hullVertices X).offDiag.filter (fun p =>
    (∀ x ∈ hullVertices X, 0 ≤ det2 (p.2 - p.1) (x - p.1)) ∨
      (∀ x ∈ hullVertices X, det2 (p.2 - p.1) (x - p.1) ≤ 0))
lemma two_le_card_hullPairs_fst {v : Plane} (hv : v ∈ hullVertices X)
    (hb : 3 ≤ (hullVertices X).card) :
    2 ≤ ((hullPairs X).filter (fun p => p.1 = v)).card := by
  obtain ⟨g, hg⟩ := exists_exposing hv
  set S := (hullVertices X).erase v
  have hS : 2 ≤ S.card := by rw [Finset.card_erase_of_mem hv]; omega
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hneg : ∀ x ∈ S, inner ℝ (x - v) g < 0 := fun x hx =>
    hg x (mem_of_mem_hullVertices (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
  set φ : Plane → ℝ := fun x => inner ℝ (x - v) (rot g) / (-inner ℝ (x - v) g)
  have cmp : ∀ a ∈ S, ∀ z ∈ S, φ z ≤ φ a → 0 ≤ det2 (a - v) (z - v) := by
    intro a ha z hz h
    have h1 := hneg a ha; have h2 := hneg z hz
    simp only [φ] at h
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
    have e := frame_det2 (a - v) (z - v) g
    have hg0 : 0 < ‖g‖ ^ 2 := by
      have : g ≠ 0 := by rintro rfl; simp at h1
      positivity
    have : 0 ≤ ‖g‖ ^ 2 * det2 (a - v) (z - v) := by rw [← e]; nlinarith
    exact (mul_nonneg_iff_of_pos_left hg0).1 this
  obtain ⟨w1, hw1, hmax⟩ := S.exists_max_image φ hSne
  obtain ⟨w2, hw2, hmin⟩ := S.exists_min_image φ hSne
  have hv1 := Finset.mem_of_mem_erase hw1
  have hv2 := Finset.mem_of_mem_erase hw2
  have p1 : (v, w1) ∈ (hullPairs X).filter (fun p => p.1 = v) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
      ⟨hv, hv1, (Finset.ne_of_mem_erase hw1).symm⟩, Or.inl fun x hx => ?_⟩, rfl⟩
    by_cases hxv : x = v
    · subst hxv; simp [det2]
    · exact cmp w1 hw1 x (Finset.mem_erase.2 ⟨hxv, hx⟩) (hmax x (Finset.mem_erase.2 ⟨hxv, hx⟩))
  have p2 : (v, w2) ∈ (hullPairs X).filter (fun p => p.1 = v) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
      ⟨hv, hv2, (Finset.ne_of_mem_erase hw2).symm⟩, Or.inr fun x hx => ?_⟩, rfl⟩
    by_cases hxv : x = v
    · subst hxv; simp [det2]
    · have hx' : x ∈ S := Finset.mem_erase.2 ⟨hxv, hx⟩
      have := cmp x hx' w2 hw2 (hmin x hx')
      have e : det2 (w2 - v) (x - v) = -det2 (x - v) (w2 - v) := by simp [det2]; ring
      linarith
  have hne : w1 ≠ w2 := by
    intro h12
    subst h12
    obtain ⟨x, hx, hxw⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) w1
    have c1 := cmp w1 hw1 x hx (hmax x hx)
    have c2 := cmp x hx w1 hw1 (hmin x hx)
    have e : det2 (x - v) (w1 - v) = -det2 (w1 - v) (x - v) := by simp [det2]; ring
    exact hullVertices_not_collinear hv hv1 (Finset.mem_of_mem_erase hx)
      (Finset.ne_of_mem_erase hw1).symm (Finset.ne_of_mem_erase hx).symm hxw.symm (by linarith)
  have : ({(v, w1), (v, w2)} : Finset (Plane × Plane)) ⊆
      (hullPairs X).filter (fun p => p.1 = v) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact p1
    · exact p2
  refine le_trans ?_ (Finset.card_le_card this)
  rw [Finset.card_pair (by simp [hne])]
lemma two_mul_card_le_card_hullPairs (hb : 3 ≤ (hullVertices X).card) :
    2 * (hullVertices X).card ≤ (hullPairs X).card := by
  have hmaps : ∀ p ∈ hullPairs X, p.1 ∈ hullVertices X := fun p hp =>
    (Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v hv => two_le_card_hullPairs_fst hv hb
end
def CrossesLvl (n : Plane) (t : ℝ) (p : Plane × Plane) : Prop :=
  (inner ℝ p.1 n - t) * (inner ℝ p.2 n - t) < 0
def crossPar (n : Plane) (t : ℝ) (p : Plane × Plane) : ℝ :=
  (t - inner ℝ p.1 n) / (inner ℝ p.2 n - inner ℝ p.1 n)
def crossPt (n : Plane) (t : ℝ) (p : Plane × Plane) : Plane :=
  (1 - crossPar n t p) • p.1 + crossPar n t p • p.2
lemma CrossesLvl.ne {n : Plane} {t : ℝ} {p : Plane × Plane} (h : CrossesLvl n t p) :
    inner ℝ p.2 n - inner ℝ p.1 n ≠ 0 := by
  intro h0
  unfold CrossesLvl at h
  have : inner ℝ p.2 n = inner ℝ p.1 n := by linarith
  rw [this] at h; nlinarith
lemma CrossesLvl.par_mem {n : Plane} {t : ℝ} {p : Plane × Plane} (h : CrossesLvl n t p) :
    0 < crossPar n t p ∧ crossPar n t p < 1 := by
  unfold CrossesLvl at h
  unfold crossPar
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [div_lt_one_of_neg (by linarith)]; linarith
  · constructor
    · exact div_pos (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
lemma crossPt_lvl {n : Plane} {t : ℝ} {p : Plane × Plane} (h : CrossesLvl n t p) :
    inner ℝ (crossPt n t p) n = t := by
  have hne := h.ne
  unfold crossPt crossPar
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  field_simp
  ring
lemma eq_smul_rot_of_inner_eq_zero {n z : Plane} (hn : ‖n‖ = 1) (hz : inner ℝ z n = 0) :
    z = inner ℝ z (rot n) • rot n := by
  have h := norm_sq_coord n
  rw [hn] at h
  rw [inner_coord] at hz
  rw [inner_rot_coord, plane_ext_iff]
  simp only [PiLp.smul_apply, smul_eq_mul, rot]
  simp
  constructor
  · linear_combination (z 0) * h + (n 0) * hz
  · linear_combination (z 1) * h + (n 1) * hz
section
variable {X : Finset Plane}
lemma hullPairs_sign {q : Plane × Plane} (hq : q ∈ hullPairs X) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ hullVertices X, 0 ≤ σ * det2 (q.2 - q.1) (x - q.1) := by
  rcases (Finset.mem_filter.1 hq).2 with h | h
  · exact ⟨1, Or.inl rfl, fun x hx => by simpa using h x hx⟩
  · exact ⟨-1, Or.inr rfl, fun x hx => by have := h x hx; linarith⟩
lemma hullPairs_mem {p : Plane × Plane} (hp : p ∈ hullPairs X) :
    p.1 ∈ hullVertices X ∧ p.2 ∈ hullVertices X ∧ p.1 ≠ p.2 :=
  Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1
lemma hullPairs_sign_comb {q : Plane × Plane} {σ : ℝ}
    (hσ : ∀ x ∈ hullVertices X, 0 ≤ σ * det2 (q.2 - q.1) (x - q.1)) {a b : Plane}
    (ha : a ∈ hullVertices X) (hb : b ∈ hullVertices X) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    0 ≤ σ * det2 (q.2 - q.1) ((1 - l) • a + l • b - q.1) := by
  rw [det2_comb]
  have := hσ a ha; have := hσ b hb
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (hσ a ha), mul_nonneg h0 (hσ b hb)]
lemma det2_crossPt_self {n : Plane} {t : ℝ} (q : Plane × Plane) :
    det2 (q.2 - q.1) (crossPt n t q - q.1) = 0 := by
  have : crossPt n t q - q.1 = crossPar n t q • (q.2 - q.1) := by
    unfold crossPt; module
  rw [this, det2_self_smul]
lemma crossPt_ne {n : Plane} {t : ℝ} {p q : Plane × Plane} (hp : p ∈ hullPairs X)
    (hq : q ∈ hullPairs X) (cp : CrossesLvl n t p)
    (hpq : s(p.1, p.2) ≠ s(q.1, q.2)) : crossPt n t p ≠ crossPt n t q := by
  intro heq
  obtain ⟨σ, hσ1, hσ⟩ := hullPairs_sign hq
  obtain ⟨hp1, hp2, hp12⟩ := hullPairs_mem hp
  obtain ⟨hq1, hq2, hq12⟩ := hullPairs_mem hq
  have h0 : det2 (q.2 - q.1) (crossPt n t p - q.1) = 0 := by rw [heq]; exact det2_crossPt_self q
  obtain ⟨l0, l1⟩ := cp.par_mem
  have e := det2_comb (q.2 - q.1) p.1 p.2 q.1 (crossPar n t p)
  unfold crossPt at h0
  rw [e] at h0
  have s1 := hσ p.1 hp1; have s2 := hσ p.2 hp2
  have hσ0 : σ ≠ 0 := by rcases hσ1 with rfl | rfl <;> norm_num
  have z1 : det2 (q.2 - q.1) (p.1 - q.1) = 0 := by
    rcases hσ1 with rfl | rfl
    · nlinarith [mul_pos (sub_pos.2 l1) l0]
    · nlinarith [mul_pos (sub_pos.2 l1) l0]
  have z2 : det2 (q.2 - q.1) (p.2 - q.1) = 0 := by
    rcases hσ1 with rfl | rfl
    · nlinarith [mul_pos (sub_pos.2 l1) l0]
    · nlinarith [mul_pos (sub_pos.2 l1) l0]
  have third : ∀ x ∈ hullVertices X, x ≠ q.1 → x ≠ q.2 → det2 (q.2 - q.1) (x - q.1) = 0 →
      False := fun x hx h1 h2 hz =>
    hullVertices_not_collinear hq1 hq2 hx hq12 (Ne.symm h1) (Ne.symm h2) hz
  by_cases a1 : p.1 = q.1 ∨ p.1 = q.2
  · by_cases a2 : p.2 = q.1 ∨ p.2 = q.2
    · apply hpq
      rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
      · exact absurd (a1.trans a2.symm) hp12
      · rw [a1, a2]
      · rw [a1, a2, Sym2.eq_swap]
      · exact absurd (a1.trans a2.symm) hp12
    · push_neg at a2; exact third p.2 hp2 a2.1 a2.2 z2
  · push_neg at a1; exact third p.1 hp1 a1.1 a1.2 z1
lemma crossPt_no_middle {n : Plane} (hn : ‖n‖ = 1) {t : ℝ} {p q r : Plane × Plane}
    (hp : p ∈ hullPairs X) (hq : q ∈ hullPairs X) (hr : r ∈ hullPairs X)
    (cp : CrossesLvl n t p) (cq : CrossesLvl n t q) (cr : CrossesLvl n t r)
    (h1 : inner ℝ (crossPt n t p) (rot n) < inner ℝ (crossPt n t q) (rot n))
    (h2 : inner ℝ (crossPt n t q) (rot n) < inner ℝ (crossPt n t r) (rot n)) : False := by
  obtain ⟨σ, hσ1, hσ⟩ := hullPairs_sign hq
  obtain ⟨hp1, hp2, -⟩ := hullPairs_mem hp
  obtain ⟨hr1, hr2, -⟩ := hullPairs_mem hr
  set P := crossPt n t p; set Q := crossPt n t q; set R := crossPt n t r
  set sp := inner ℝ P (rot n); set sq := inner ℝ Q (rot n); set sr := inner ℝ R (rot n)
  have oQP : Q - P = (sq - sp) • rot n := by
    have := eq_smul_rot_of_inner_eq_zero hn (z := Q - P)
      (by rw [inner_sub_left, crossPt_lvl cq, crossPt_lvl cp, sub_self])
    rw [this, inner_sub_left]
  have oRP : R - P = (sr - sp) • rot n := by
    have := eq_smul_rot_of_inner_eq_zero hn (z := R - P)
      (by rw [inner_sub_left, crossPt_lvl cr, crossPt_lvl cp, sub_self])
    rw [this, inner_sub_left]
  set β := (sq - sp) / (sr - sp)
  have hβ0 : 0 < β := div_pos (by linarith) (by linarith)
  have hβ1 : β < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hQ : Q = (1 - β) • P + β • R := by
    have : Q - P = β • (R - P) := by
      have hne : sr - sp ≠ 0 := by linarith
      rw [oQP, oRP, smul_smul]; congr 1; exact (div_mul_cancel₀ _ hne).symm
    calc Q = P + (Q - P) := by abel
      _ = (1 - β) • P + β • R := by rw [this]; module
  set d := q.2 - q.1
  have hQ0 : det2 d (Q - q.1) = 0 := det2_crossPt_self q
  rw [hQ, det2_comb] at hQ0
  obtain ⟨l0, l1⟩ := cp.par_mem
  obtain ⟨m0, m1⟩ := cr.par_mem
  have sP := hullPairs_sign_comb hσ hp1 hp2 l0.le l1.le
  have sR := hullPairs_sign_comb hσ hr1 hr2 m0.le m1.le
  change 0 ≤ σ * det2 d (P - q.1) at sP
  change 0 ≤ σ * det2 d (R - q.1) at sR
  have zP : det2 d (P - q.1) = 0 := by
    rcases hσ1 with rfl | rfl <;> nlinarith [mul_pos (sub_pos.2 hβ1) hβ0]
  have zR : det2 d (R - q.1) = 0 := by
    rcases hσ1 with rfl | rfl <;> nlinarith [mul_pos (sub_pos.2 hβ1) hβ0]
  have : det2 d (R - P) = 0 := by
    rw [show R - P = (R - q.1) - (P - q.1) by abel, det2_sub_right, zR, zP, sub_self]
  rw [oRP, det2_smul_right, det2_rot] at this
  have hd : inner ℝ d n = 0 := by
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · exact h
  apply cq.ne
  rw [← inner_sub_left]; exact hd
lemma card_crossing_le {n : Plane} (hn : ‖n‖ = 1) (t : ℝ) :
    ((hullPairs X).filter (CrossesLvl n t)).card ≤ 4 := by
  set C := (hullPairs X).filter (CrossesLvl n t)
  set I := C.image (fun p => s(p.1, p.2))
  have hmem : ∀ p ∈ C, p ∈ hullPairs X ∧ CrossesLvl n t p := fun p hp => Finset.mem_filter.1 hp
  have hI : I.card ≤ 2 := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨e1, he1, e2, he2, e3, he3, h12, h13, h23⟩ := Finset.two_lt_card.1 hlt
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he2
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 he3
    obtain ⟨hp, cp⟩ := hmem p hp
    obtain ⟨hq, cq⟩ := hmem q hq
    obtain ⟨hr, cr⟩ := hmem r hr
    have pos_ne : ∀ {a b : Plane × Plane}, a ∈ hullPairs X → b ∈ hullPairs X →
        CrossesLvl n t a → CrossesLvl n t b → s(a.1, a.2) ≠ s(b.1, b.2) →
        inner ℝ (crossPt n t a) (rot n) ≠ inner ℝ (crossPt n t b) (rot n) := by
      intro a b ha hb ca cb hab he
      apply crossPt_ne ha hb ca hab
      have := eq_smul_rot_of_inner_eq_zero hn (z := crossPt n t a - crossPt n t b)
        (by rw [inner_sub_left, crossPt_lvl ca, crossPt_lvl cb, sub_self])
      rw [inner_sub_left, he, sub_self, zero_smul] at this
      exact sub_eq_zero.1 this
    have n12 := pos_ne hp hq cp cq h12
    have n13 := pos_ne hp hr cp cr h13
    have n23 := pos_ne hq hr cq cr h23
    rcases lt_or_gt_of_ne n12 with a | a <;> rcases lt_or_gt_of_ne n13 with b | b <;>
      rcases lt_or_gt_of_ne n23 with c | c
    · exact crossPt_no_middle hn hp hq hr cp cq cr a c
    · exact crossPt_no_middle hn hp hr hq cp cr cq b c
    · linarith
    · exact crossPt_no_middle hn hr hp hq cr cp cq b a
    · exact crossPt_no_middle hn hq hp hr cq cp cr a b
    · linarith
    · exact crossPt_no_middle hn hq hr hp cq cr cp c b
    · exact crossPt_no_middle hn hr hq hp cr cq cp c a
  have hfib : ∀ e ∈ I, (C.filter (fun p => s(p.1, p.2) = e)).card ≤ 2 := by
    intro e he
    obtain ⟨p0, -, rfl⟩ := Finset.mem_image.1 he
    refine le_trans (Finset.card_le_card (t := {p0, (p0.2, p0.1)}) ?_) Finset.card_le_two
    intro p hp
    have := (Finset.mem_filter.1 hp).2
    rcases Sym2.eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [Prod.ext_iff, h1, h2]
    · simp [Prod.ext_iff, h1, h2]
  calc C.card ≤ 2 * I.card := Finset.card_le_mul_card_image C 2 hfib
    _ ≤ 4 := by omega
end
lemma mem_Ioo_min_max_iff (A B t : ℝ) :
    t ∈ Set.Ioo (min A B) (max A B) ↔ (A - t) * (B - t) < 0 := by
  rcases le_total A B with h | h
  · rw [min_eq_left h, max_eq_right h, Set.mem_Ioo, mul_neg_iff]
    constructor
    · rintro ⟨h1, h2⟩; right; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · rw [min_eq_right h, max_eq_left h, Set.mem_Ioo, mul_neg_iff]
    constructor
    · rintro ⟨h1, h2⟩; left; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
lemma integrable_indicator_one_Ioo (a b : ℝ) :
    Integrable ((Set.Ioo a b).indicator (fun _ => (1:ℝ))) :=
  (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
lemma sum_abs_inner_hullPairs_le {X : Finset Plane} {n : Plane} (hn : ‖n‖ = 1)
    (hV : (hullVertices X).Nonempty) :
    ∑ p ∈ hullPairs X, |inner ℝ (p.2 - p.1) n| ≤ 4 * diam X := by
  set L := (hullVertices X).image (fun x => inner ℝ x n)
  have hL : L.Nonempty := hV.image _
  set m0 := L.min' hL
  set M0 := L.max' hL
  have hlev : ∀ x ∈ hullVertices X, m0 ≤ inner ℝ x n ∧ inner ℝ x n ≤ M0 := fun x hx =>
    ⟨L.min'_le _ (Finset.mem_image_of_mem _ hx), L.le_max' _ (Finset.mem_image_of_mem _ hx)⟩
  have hwidth : M0 - m0 ≤ diam X := by
    obtain ⟨xM, hxM, hM⟩ := Finset.mem_image.1 (L.max'_mem hL)
    obtain ⟨xm, hxm, hm⟩ := Finset.mem_image.1 (L.min'_mem hL)
    have h1 : M0 - m0 = inner ℝ (xM - xm) n := by
      rw [inner_sub_left, hM, hm]
    have h2 := real_inner_le_norm (xM - xm) n
    rw [hn, mul_one, ← dist_eq_norm] at h2
    have h3 := dist_le_diam (mem_of_mem_hullVertices hxM) (mem_of_mem_hullVertices hxm)
    linarith
  have hm0M0 : m0 ≤ M0 := L.min'_le_max' hL
  set a : Plane × Plane → ℝ := fun p => min (inner ℝ p.1 n) (inner ℝ p.2 n)
  set b : Plane × Plane → ℝ := fun p => max (inner ℝ p.1 n) (inner ℝ p.2 n)
  have habs : ∀ p : Plane × Plane, |inner ℝ (p.2 - p.1) n| =
      ∫ t, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t := by
    intro p
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le
      (min_le_max), smul_eq_mul, mul_one, inner_sub_left, max_sub_min_eq_abs]
  simp_rw [habs]
  rw [← integral_finsetSum _ (fun p _ => integrable_indicator_one_Ioo _ _)]
  have hpt : ∀ t, ∑ p ∈ hullPairs X, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t ≤
      (Set.Icc m0 M0).indicator (fun _ => (4:ℝ)) t := by
    intro t
    have hsum : ∑ p ∈ hullPairs X, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t =
        (((hullPairs X).filter (CrossesLvl n t)).card : ℝ) := by
      simp only [Set.indicator_apply]
      rw [Finset.sum_boole]
      congr 2
      ext p
      simp only [Finset.mem_filter, a, b, mem_Ioo_min_max_iff, CrossesLvl]
    rw [hsum]
    by_cases ht : t ∈ Set.Icc m0 M0
    · rw [Set.indicator_of_mem ht]
      exact_mod_cast card_crossing_le hn t
    · rw [Set.indicator_of_notMem ht]
      have : (hullPairs X).filter (CrossesLvl n t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hc
        obtain ⟨h1, h2, -⟩ := hullPairs_mem hp
        unfold CrossesLvl at hc
        rw [← mem_Ioo_min_max_iff] at hc
        apply ht
        obtain ⟨l1, u1⟩ := hlev _ h1
        obtain ⟨l2, u2⟩ := hlev _ h2
        exact ⟨le_trans (le_min l1 l2) hc.1.le, le_trans hc.2.le (max_le u1 u2)⟩
      rw [this]; simp
  refine (integral_mono (integrable_finsetSum _ fun p _ => integrable_indicator_one_Ioo _ _)
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) hpt).trans ?_
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hm0M0,
    smul_eq_mul]
  linarith
def unitVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]
lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [unitVec, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
lemma inner_unitVec (d : Plane) (θ : ℝ) :
    inner ℝ d (unitVec θ) = d 0 * Real.cos θ + d 1 * Real.sin θ := by
  rw [inner_coord]; simp [unitVec]
theorem hullVertices_card_le_pi_mul_diam {X : Finset Plane} (hX : IsSeparated X)
    (h2 : 2 ≤ X.card) : ((hullVertices X).card : ℝ) ≤ π * diam X := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < X.card)
  have hD : 1 ≤ diam X := (hX x hx y hy hxy).trans (dist_le_diam hx hy)
  have hpi := Real.pi_gt_three
  by_cases hb : (hullVertices X).card ≤ 3
  · have : ((hullVertices X).card : ℝ) ≤ 3 := by exact_mod_cast hb
    nlinarith
  push_neg at hb
  have hV : (hullVertices X).Nonempty := Finset.card_pos.1 (by omega)
  have hP := two_mul_card_le_card_hullPairs (X := X) (by omega)
  set F : ℝ → ℝ := fun θ => ∑ p ∈ hullPairs X, |inner ℝ (p.2 - p.1) (unitVec θ)|
  have hcont : ∀ p : Plane × Plane,
      Continuous (fun θ => |(p.2 - p.1) 0 * Real.cos θ + (p.2 - p.1) 1 * Real.sin θ|) :=
    fun p => by fun_prop
  have hF : F = fun θ => ∑ p ∈ hullPairs X,
      |(p.2 - p.1) 0 * Real.cos θ + (p.2 - p.1) 1 * Real.sin θ| := by
    funext θ; simp only [F, inner_unitVec]
  have hup : ∫ θ in (0:ℝ)..π, F θ ≤ ∫ θ in (0:ℝ)..π, 4 * diam X := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le ?_ (by simp) fun θ _ =>
      sum_abs_inner_hullPairs_le (norm_unitVec θ) hV
    rw [hF]
    exact (continuous_finsetSum _ fun p _ => hcont p).intervalIntegrable _ _
  have hval : ∫ θ in (0:ℝ)..π, F θ = ∑ p ∈ hullPairs X, 2 * ‖p.2 - p.1‖ := by
    rw [hF, intervalIntegral.integral_finsetSum fun p _ => (hcont p).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_abs_lin, ← norm_sq_coord, Real.sqrt_sq (norm_nonneg _)]
  have hlow : (2 * (hullPairs X).card : ℝ) ≤ ∑ p ∈ hullPairs X, 2 * ‖p.2 - p.1‖ := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨h1, h2, h12⟩ := hullPairs_mem hp
    have := hX _ (mem_of_mem_hullVertices h2) _ (mem_of_mem_hullVertices h1) (Ne.symm h12)
    rw [dist_eq_norm] at this
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hup
  have hP' : (2 * (hullVertices X).card : ℝ) ≤ (hullPairs X).card := by exact_mod_cast hP
  nlinarith
end Erdos99
end
end HullPerimeter
section HullSides
open scoped BigOperators Real
noncomputable section
open Classical
namespace Erdos99
def IsCcwHullSide (X : Finset Plane) (v w : Plane) : Prop :=
  v ∈ hullVertices X ∧ w ∈ hullVertices X ∧ v ≠ w ∧ ∀ y ∈ X, 0 ≤ det2 (w - v) (y - v)
def ccwHullSides (X : Finset Plane) : Finset (Plane × Plane) :=
  (X ×ˢ X).filter (fun p => IsCcwHullSide X p.1 p.2)
def unitHullSides (X : Finset Plane) : Finset (Plane × Plane) :=
  (ccwHullSides X).filter (fun p => dist p.1 p.2 = 1)
def twoEdgeReturns (X : Finset Plane) : Finset (Plane × Plane × Plane) :=
  (X ×ˢ X ×ˢ X).filter (fun t => IsCcwHullSide X t.1 t.2.2 ∧ dist t.1 t.2.1 = 1 ∧
    dist t.2.1 t.2.2 = 1 ∧ 1 < dist t.1 t.2.2)
def srcLen (X : Finset Plane) (e : Sym2 Plane) : ℕ := trackLength X (trackOf X e)
def IsTerminal (X : Finset Plane) (e : Sym2 Plane) : Prop :=
  ∀ f₁ f₂, OppositeSides X e f₁ → OppositeSides X e f₂ → f₁ = f₂
lemma det2_swap (u v : Plane) : det2 v u = -det2 u v := by unfold det2; ring
lemma det2_neg_neg (u v : Plane) : det2 (-u) (-v) = det2 u v := by
  unfold det2; simp
lemma IsCcwHullSide.succ_unique {X : Finset Plane} {v w w' : Plane} (h : IsCcwHullSide X v w)
    (h' : IsCcwHullSide X v w') : w = w' := by
  by_contra hne
  obtain ⟨hv, hw, hvw, hl⟩ := h
  obtain ⟨-, hw', hvw', hl'⟩ := h'
  have a1 := hl w' (mem_of_mem_hullVertices hw')
  have a2 := hl' w (mem_of_mem_hullVertices hw)
  rw [det2_swap] at a2
  exact hullVertices_not_collinear hv hw hw' hvw hvw' hne (by linarith)
lemma IsCcwHullSide.pred_unique {X : Finset Plane} {v v' w : Plane} (h : IsCcwHullSide X v w)
    (h' : IsCcwHullSide X v' w) : v = v' := by
  by_contra hne
  obtain ⟨hv, hw, hvw, hl⟩ := h
  obtain ⟨hv', -, hvw', hl'⟩ := h'
  have a1 := hl v' (mem_of_mem_hullVertices hv')
  have a2 := hl' v (mem_of_mem_hullVertices hv)
  have e1 : det2 (w - v) (v' - v) = -det2 (v - w) (v' - w) := by unfold det2; simp; ring
  have e2 : det2 (w - v') (v - v') = det2 (v - w) (v' - w) := by unfold det2; simp; ring
  exact hullVertices_not_collinear hw hv hv' hvw.symm hvw'.symm hne (by linarith)
lemma mem_rhombusEdges_of_opp {X : Finset Plane} {e f : Sym2 Plane} (h : OppositeSides X e f) :
    e ∈ rhombusEdges X := by
  refine Finset.mem_filter.2 ⟨?_, f, h⟩
  obtain ⟨a, b, c, d, hR, hab, -, -, -, rfl, -⟩ := h
  have hsub := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hR).1).1
  exact Finset.mem_image.2 ⟨(a, b), by simp [hsub (by simp : a ∈ _), hsub (by simp : b ∈ _), hab],
    rfl⟩
lemma mem_rhombusEdges_of_eqvGen {X : Finset Plane} {e f : Sym2 Plane}
    (h : Relation.EqvGen (OppositeSides X) e f) (hf : f ∈ rhombusEdges X) :
    e ∈ rhombusEdges X := by
  by_contra he
  have key : ∀ a b, Relation.EqvGen (OppositeSides X) a b → (a = e ↔ b = e) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      have ha : a ≠ e := fun hae => he (hae ▸ mem_rhombusEdges_of_opp h)
      have hb : b ≠ e := fun hbe => he (hbe ▸ mem_rhombusEdges_of_opp (oppositeSides_symm h))
      exact ⟨fun h => absurd h ha, fun h => absurd h hb⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have : f = e := (key e f h).1 rfl
  exact he (this ▸ hf)
lemma mem_rhombusEdges_of_srcLen_pos {X : Finset Plane} {e : Sym2 Plane} (h : 0 < srcLen X e) :
    e ∈ rhombusEdges X := by
  obtain ⟨R, hR⟩ := Finset.card_pos.1 h
  obtain ⟨f, hf, -⟩ := (Finset.mem_filter.1 hR).2
  obtain ⟨hf1, hf2⟩ := mem_trackOf.1 hf
  exact mem_rhombusEdges_of_eqvGen hf2 hf1
lemma trackOf_mem_tracks {X : Finset Plane} {e : Sym2 Plane} (h : e ∈ rhombusEdges X) :
    trackOf X e ∈ tracks X := Finset.mem_image_of_mem _ h
lemma terminal_aux (A B P R N : ℝ) (hA : A ^ 2 < 1 / 4) (hAB : A ^ 2 + B ^ 2 = 1)
    (hPR : P ^ 2 + R ^ 2 = N) (hP : 4 * P ^ 2 < 3 * N) (h0 : 0 ≤ A * P + B * R) :
    0 < B * R := by
  have hN : 0 < N := by nlinarith [sq_nonneg P]
  have hB : 3 / 4 < B ^ 2 := by linarith
  have hR : N / 4 < R ^ 2 := by linarith
  have h1 : (A * P) ^ 2 ≤ (1 / 4) * P ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hA.le (sq_nonneg P)
  have h1' : (A * P) ^ 2 < 3 * N / 16 := by linarith
  have h2 : 3 / 4 * R ^ 2 < (B * R) ^ 2 := by
    rw [mul_pow]; exact mul_lt_mul_of_pos_right hB (by linarith)
  have h2' : 3 * N / 16 < (B * R) ^ 2 := by linarith
  by_contra hneg
  push_neg at hneg
  have h3 : -(B * R) ≤ A * P := by linarith
  have h4 : 0 ≤ -(B * R) := by linarith
  have : (B * R) ^ 2 ≤ (A * P) ^ 2 := by nlinarith
  linarith
lemma isTerminal_of_halfplane {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {p q n : Plane} (hpq : dist p q = 1)
    (hhalf : ∀ z ∈ X, 0 ≤ inner ℝ (z - p) n)
    (hang : 4 * inner ℝ (q - p) n ^ 2 < 3 * ‖n‖ ^ 2) : IsTerminal X s(p, q) := by
  set u := q - p
  have hu : ‖u‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hpq
  have hd : DirOf u s(p, q) := by
    rcases dv_mk p q with h | h
    · right; simp [h, u]
    · left; simp [h, u]
  have key : ∀ f, OppositeSides X s(p, q) f →
      0 < (ht u f - ht u s(p, q)) * inner ℝ n (rot u) := by
    intro f o
    obtain ⟨a, b, c, d, h, he, rfl⟩ := oppositeSides_data hX htri o
    obtain ⟨g, i, nm⟩ := h.step (he ▸ hd)
    rw [he, g]
    set y := d - a
    have hpy : p + y ∈ X := by
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show p + (d - p) = d by abel]; exact h.hd
      · rw [show p + (d - q) = c by rw [h.c_eq]; try abel]; exact h.hc
    have h0 : 0 ≤ inner ℝ y n := by
      have := hhalf _ hpy; rwa [add_sub_cancel_left] at this
    have fr := inner_eq_frame u y n hu
    have e1 := inner_sq_add_inner_rot_sq u y
    have e2 := inner_sq_add_inner_rot_sq u n
    rw [hu, nm] at e1
    rw [hu] at e2
    have hP : inner ℝ n u = inner ℝ u n := real_inner_comm _ _
    have hA : inner ℝ y u ^ 2 < 1 / 4 := by
      have := abs_lt.1 i; nlinarith
    have hP2 : 4 * inner ℝ n u ^ 2 < 3 * ‖n‖ ^ 2 := by rw [hP]; exact hang
    rw [fr] at h0
    exact terminal_aux _ _ _ _ _ hA (by linarith) (by rw [e2]; ring) hP2 h0
  intro f1 f2 o1 o2
  have k1 := key f1 o1
  have k2 := key f2 o2
  refine opp_unique hX htri hu hd o1 o2 ?_
  by_contra hle
  push_neg at hle
  have := mul_pos k1 k2
  nlinarith [sq_nonneg (inner ℝ n (rot u))]
lemma inner_rot_eq_det2 (u z : Plane) : inner ℝ z (rot u) = det2 u z := by
  rw [inner_rot_coord]; unfold det2; ring
lemma isTerminal_of_mem_unitHullSides {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {v w : Plane} (h : (v, w) ∈ unitHullSides X) :
    IsTerminal X s(v, w) := by
  obtain ⟨h1, hd⟩ := Finset.mem_filter.1 h
  obtain ⟨-, -, -, -, hl⟩ := Finset.mem_filter.1 h1
  refine isTerminal_of_halfplane hX htri hd (n := rot (w - v)) (fun z hz => ?_) ?_
  · rw [inner_rot_eq_det2]; exact hl z hz
  · rw [inner_rot_eq_det2]
    have : det2 (w - v) (w - v) = 0 := by unfold det2; ring
    rw [this, norm_rot, ← dist_eq_norm, dist_comm, hd]; norm_num
lemma port_det_sq {v x w : Plane} (h1 : dist v x = 1) (h2 : dist x w = 1) :
    4 * det2 (w - v) (x - v) ^ 2 = 4 * ‖w - v‖ ^ 2 - ‖w - v‖ ^ 4 := by
  have e1 := dist_sq_coord v x
  have e2 := dist_sq_coord x w
  rw [h1] at e1; rw [h2] at e2
  rw [show ‖w - v‖ ^ 4 = (‖w - v‖ ^ 2) ^ 2 by ring, norm_sq_coord]
  unfold det2
  simp only [PiLp.sub_apply]
  set a0 := w 0 - v 0
  set a1 := w 1 - v 1
  set b0 := x 0 - v 0
  set b1 := x 1 - v 1
  have h1' : b0 ^ 2 + b1 ^ 2 = 1 := by simp only [b0, b1]; linarith
  have h2' : (b0 - a0) ^ 2 + (b1 - a1) ^ 2 = 1 := by
    simp only [a0, a1, b0, b1]; linear_combination -e2
  linear_combination (4 * (a0 ^ 2 + a1 ^ 2) - (2 * (a0 * b0 + a1 * b1) + (a0 ^ 2 + a1 ^ 2))) * h1' +
    (2 * (a0 * b0 + a1 * b1) + (a0 ^ 2 + a1 ^ 2)) * h2'
lemma isTerminal_of_mem_twoEdgeReturns {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {v x w : Plane} (h : (v, x, w) ∈ twoEdgeReturns X) :
    IsTerminal X s(v, x) ∧ IsTerminal X s(x, w) := by
  obtain ⟨-, ⟨-, -, -, hl⟩, h1, h2, h3⟩ := Finset.mem_filter.1 h
  simp only at hl h1 h2 h3
  have hdet := port_det_sq h1 h2
  have hn : ‖rot (w - v)‖ ^ 2 = ‖w - v‖ ^ 2 := by rw [norm_rot]
  have hd1 : 1 < ‖w - v‖ ^ 2 := by
    rw [← dist_eq_norm, dist_comm]; nlinarith
  have hang : 4 * det2 (w - v) (x - v) ^ 2 < 3 * ‖w - v‖ ^ 2 := by
    rw [hdet]; nlinarith
  constructor
  · refine isTerminal_of_halfplane hX htri h1 (n := rot (w - v)) (fun z hz => ?_) ?_
    · rw [inner_rot_eq_det2]; exact hl z hz
    · rw [inner_rot_eq_det2, hn]; exact hang
  · rw [Sym2.eq_swap]
    refine isTerminal_of_halfplane hX htri (by rw [dist_comm]; exact h2) (n := rot (w - v))
      (fun z hz => ?_) ?_
    · rw [inner_rot_eq_det2]
      have : det2 (w - v) (z - w) = det2 (w - v) (z - v) := by unfold det2; simp; ring
      rw [this]; exact hl z hz
    · rw [inner_rot_eq_det2, hn]
      have : det2 (w - v) (x - w) = det2 (w - v) (x - v) := by unfold det2; simp; ring
      rw [this]; exact hang
lemma card_filter_isTerminal_le_two {X : Finset Plane} (hX : IsSeparated X)
    (htri : ¬ HasUnitTriangle X) {T : Finset (Sym2 Plane)} (hT : T ∈ tracks X) :
    (T.filter (IsTerminal X)).card ≤ 2 := by
  obtain ⟨e0, he0, hu0⟩ := exists_rep_of_mem_tracks hT
  set u := dv e0
  have hu : ‖u‖ = 1 := norm_dv_of_mem_unitEdges hu0
  have hTe0 := eq_trackOf_of_mem hT he0
  have hdir : ∀ e ∈ T, DirOf u e := fun e he => by
    rw [hTe0] at he; exact sameDir_of_mem_trackOf he
  obtain ⟨m, hm, hmin⟩ := T.exists_min_image (ht u) ⟨e0, he0⟩
  obtain ⟨top, htop, hmax⟩ := T.exists_max_image (ht u) ⟨e0, he0⟩
  have hsub : T.filter (IsTerminal X) ⊆ {m, top} := by
    intro f hf
    obtain ⟨hfT, hterm⟩ := Finset.mem_filter.1 hf
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    push_neg at hne
    obtain ⟨hfm, hft⟩ := hne
    have hup : upE X u f ≠ f := by
      intro hfix
      obtain ⟨j, hj⟩ := mem_range_iterate hX htri hT hu hdir hm hmin htop
      obtain ⟨i, hi⟩ := mem_range_iterate hX htri hT hu hdir hm hmin hfT
      rcases le_total i j with hij | hij
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
        rw [add_comm, Function.iterate_add_apply, hi, Function.iterate_fixed hfix] at hj
        exact hft hj
      · rcases iterate_upE_mono hX htri hT hu hdir hm j i hij with h | h
        · rw [hi, hj] at h; exact hft h
        · rw [hi, hj] at h; have := hmax f hfT; linarith [aStar_pos]
    obtain ⟨oup, hltup⟩ := upE_spec hup
    have hex : ∃ k, (upE X u)^[k] m = f := mem_range_iterate hX htri hT hu hdir hm hmin hfT
    set k := Nat.find hex
    have hk : (upE X u)^[k] m = f := Nat.find_spec hex
    have hk0 : k ≠ 0 := by
      intro h0; rw [h0] at hk; exact hfm hk.symm
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    set g := (upE X u)^[k'] m
    have hgf : upE X u g = f := by
      rw [← hk, hk', Function.iterate_succ_apply']
    have hgne : g ≠ f := fun h => Nat.find_min hex (show k' < k by omega) h
    have hug : upE X u g ≠ g := by rw [hgf]; exact hgne.symm
    obtain ⟨odown, hltdown⟩ := upE_spec hug
    rw [hgf] at odown hltdown
    have := hterm _ _ oup (oppositeSides_symm odown)
    rw [this] at hltup
    linarith
  exact (Finset.card_le_card hsub).trans Finset.card_le_two
end Erdos99
end
end HullSides
end
