import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part023
import Conjectures.Erdos.P99.Part033
import Conjectures.Erdos.P99.Part043
import Conjectures.Erdos.P99.Part049
import Conjectures.Erdos.P99.Part051
import Conjectures.Erdos.P99.Part055
import Conjectures.Erdos.P99.Part059
import Conjectures.Erdos.P99.Part061
import Conjectures.Erdos.P99.Part062
import Conjectures.Erdos.P99.Part065
import Conjectures.Erdos.P99.Part066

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

section -- E99Hoop.Poly.Hoop
open scoped EuclideanGeometry
open scoped Classical
open Real Set
namespace E99Hoop
structure Hoop (A : Finset R2d) (k : ℕ) (v : ZMod k → R2d) : Prop where
  sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q
  three : 3 ≤ k
  inj : Function.Injective v
  mem : ∀ i, v i ∈ A
  side : ∀ i, dist (v i) (v (i + 1)) = 1
  left : ∀ i, ∀ p ∈ A, p ≠ v i → p ≠ v (i + 1) → 0 < cross (v (i + 1) - v i) (p - v i)
  partner : ∀ i, ∃ p ∈ A, dist (v i) p = Metric.diam (A : Set R2d)
  only : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∃ i, (p = v i ∧ q = v (i + 1)) ∨ (q = v i ∧ p = v (i + 1))
theorem isBareHoop_iff {A : Finset R2d} : Erdos99Lean.IsBareHoop A ↔ ∃ k v, Hoop A k v := by
  constructor
  · rintro ⟨h1, k, hk, v, h2, h3, h4, h5, h6, h7⟩
    exact ⟨k, v, h1, hk, h2, h3, h4, h5, h6, h7⟩
  · rintro ⟨k, v, h⟩
    exact ⟨h.sep, k, h.three, v, h.inj, h.mem, h.side, h.left, h.partner, h.only⟩
noncomputable def corners {k : ℕ} [NeZero k] (v : ZMod k → R2d) : Finset R2d := Finset.univ.image v
theorem mem_corners {k : ℕ} [NeZero k] {v : ZMod k → R2d} {x : R2d} : x ∈ corners v ↔ ∃ i, v i = x := by
  simp [corners]
namespace Hoop
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d}
theorem neZero (h : Hoop A k v) : NeZero k := ⟨by have := h.three; omega⟩
theorem two_ne (h : Hoop A k v) : (2 : ZMod k) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ZMod k) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd (by norm_num) h1
  have := h.three
  omega
theorem ne_succ (h : Hoop A k v) (i : ZMod k) : v i ≠ v (i + 1) := by
  intro h0
  have := h.side i
  rw [h0, dist_self] at this
  exact zero_ne_one this
theorem succ_succ_ne (h : Hoop A k v) (i : ZMod k) : v (i + 1 + 1) ≠ v i := by
  intro h0
  have h1 := h.inj h0
  apply h.two_ne
  have h2 : i + (1 + 1) = i + 0 := by rw [← add_assoc, h1, add_zero]
  rw [← one_add_one_eq_two]
  exact add_left_cancel h2
theorem norm_dir (h : Hoop A k v) (i : ZMod k) : ‖v (i + 1) - v i‖ = 1 := by
  rw [← dist_eq_norm, dist_comm]
  exact h.side i
theorem left_nonneg (h : Hoop A k v) (i : ZMod k) {p : R2d} (hp : p ∈ A) : 0 ≤ cross (v (i + 1) - v i) (p - v i) := by
  by_cases h1 : p = v i
  · rw [h1, sub_self]
    simp [cross]
  by_cases h2 : p = v (i + 1)
  · rw [h2, cross_self]
  exact (h.left i p hp h1 h2).le
theorem turn_pos (h : Hoop A k v) (i : ZMod k) : 0 < cross (v (i + 1) - v i) (v (i + 1 + 1) - v (i + 1)) := by
  have h1 := h.left i (v (i + 1 + 1)) (h.mem _) (h.succ_succ_ne i) (h.ne_succ (i + 1)).symm
  have h2 : v (i + 1 + 1) - v i = (v (i + 1 + 1) - v (i + 1)) + (v (i + 1) - v i) := by abel
  rwa [h2, cross_add_right, cross_self, add_zero] at h1
theorem one_le_diam (h : Hoop A k v) : 1 ≤ Metric.diam (A : Set R2d) := by
  rw [← h.side 0]
  exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (h.mem _) (h.mem _)
theorem mem_hullVertices (h : Hoop A k v) (i : ZMod k) : v i ∈ Erdos99.hullVertices A := by
  obtain ⟨p, hp, hd⟩ := h.partner i
  refine Erdos99.mem_hullVertices_of_diam (h.mem i) hp ?_ hd
  intro h0
  rw [← h0, dist_self] at hd
  have := h.one_le_diam
  linarith
section Corners
variable [NeZero k]
theorem corners_subset (h : Hoop A k v) : corners v ⊆ A := by
  intro x hx
  obtain ⟨i, rfl⟩ := mem_corners.1 hx
  exact h.mem i
theorem card_corners (h : Hoop A k v) : (corners v).card = k := by
  rw [corners, Finset.card_image_of_injective _ h.inj, Finset.card_univ, ZMod.card]
theorem three_le_card (h : Hoop A k v) : 3 ≤ (corners v).card := by
  rw [h.card_corners]
  exact h.three
theorem inConvexPosition (h : Hoop A k v) : Erdos99Lean.InConvexPosition (corners v) := by
  intro x hx
  have hsub : convexHull ℝ (corners v : Set R2d) ⊆ convexHull ℝ (A : Set R2d) :=
    convexHull_mono (Finset.coe_subset.2 h.corners_subset)
  refine inter_extremePoints_subset_extremePoints_of_subset hsub ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 hx), ?_⟩
  obtain ⟨i, rfl⟩ := mem_corners.1 hx
  exact Erdos99.extreme_of_mem_hullVertices (h.mem_hullVertices i)
theorem isSide (h : Hoop A k v) (i : ZMod k) : Erdos99Lean.IsSide (corners v) (v i) (v (i + 1)) :=
  ⟨mem_corners.2 ⟨i, rfl⟩, mem_corners.2 ⟨i + 1, rfl⟩, h.ne_succ i, fun _ hc => h.left_nonneg i (h.corners_subset hc)⟩
theorem polySucc_eq (h : Hoop A k v) (i : ZMod k) : Erdos99Lean.polySucc (corners v) (v i) = v (i + 1) :=
  (Erdos99Lean.isSide_polySucc h.inConvexPosition h.three_le_card (mem_corners.2 ⟨i, rfl⟩)).succ_unique
    h.inConvexPosition (h.isSide i)
theorem edgeDir_eq (h : Hoop A k v) (i : ZMod k) : Erdos99Lean.edgeDir (corners v) (v i) = v (i + 1) - v i := by
  unfold Erdos99Lean.edgeDir Erdos99Lean.edgeLen
  rw [h.polySucc_eq, h.norm_dir, inv_one, one_smul]
theorem mem_hull_corners (h : Hoop A k v) {z : R2d} (hz : ∀ i, 0 ≤ cross (v (i + 1) - v i) (z - v i)) :
    z ∈ convexHull ℝ (corners v : Set R2d) := by
  apply Erdos99Lean.mem_convexHull_of_depth_nonneg h.inConvexPosition h.three_le_card
  intro c hc
  obtain ⟨i, rfl⟩ := mem_corners.1 hc
  rw [h.edgeDir_eq, Erdos99Lean.inner_rot_eq_det2]
  exact hz i
end Corners
theorem hull_left (h : Hoop A k v) (i : ZMod k) {z : R2d} (hz : z ∈ convexHull ℝ (A : Set R2d)) :
    0 ≤ cross (v (i + 1) - v i) (z - v i) := by
  have h1 := Erdos99Lean.le_inner_of_mem_convexHullR (u := J (v (i + 1) - v i)) (c := inner ℝ (J (v (i + 1) - v i)) (v i))
    (fun x hx => by
      have := h.left_nonneg i hx
      rw [← inner_J_left, inner_sub_right] at this
      linarith) hz
  rw [← inner_J_left, inner_sub_right]
  linarith
theorem mem_hull_iff (h : Hoop A k v) {z : R2d} :
    z ∈ convexHull ℝ (A : Set R2d) ↔ ∀ i, 0 ≤ cross (v (i + 1) - v i) (z - v i) := by
  have := h.neZero
  exact ⟨fun hz i => h.hull_left i hz,
    fun hz => convexHull_mono (Finset.coe_subset.2 h.corners_subset) (h.mem_hull_corners hz)⟩
theorem hull_corners [NeZero k] (h : Hoop A k v) : convexHull ℝ (corners v : Set R2d) = convexHull ℝ (A : Set R2d) :=
  Subset.antisymm (convexHull_mono (Finset.coe_subset.2 h.corners_subset))
    fun _ hz => h.mem_hull_corners fun i => h.hull_left i hz
theorem mem_interior_iff (h : Hoop A k v) {z : R2d} :
    z ∈ interior (convexHull ℝ (A : Set R2d)) ↔ ∀ i, 0 < cross (v (i + 1) - v i) (z - v i) := by
  have := h.neZero
  constructor
  · intro hz i
    exact ori_pos_of_mem_interior (h.ne_succ i) (fun w hw => h.hull_left i hw) hz
  · intro hz
    have ho : IsOpen (⋂ i, {z | 0 < ori (v i) (v (i + 1)) z}) := isOpen_iInter_of_finite fun i => isOpen_ori_pos _ _
    refine interior_maximal ?_ ho (mem_iInter.2 hz)
    intro w hw
    exact h.mem_hull_iff.2 fun i => le_of_lt (mem_iInter.1 hw i)
theorem frontier_hull (h : Hoop A k v) {z : R2d} (hz : z ∈ frontier (convexHull ℝ (A : Set R2d))) :
    ∃ i, z ∈ segment ℝ (v i) (v (i + 1)) := by
  have := h.neZero
  rw [← h.hull_corners] at hz
  obtain ⟨a, ha, hza⟩ := Erdos99Lean.frontier_subset_sides h.inConvexPosition h.three_le_card hz
  obtain ⟨i, rfl⟩ := mem_corners.1 ha
  rw [h.polySucc_eq] at hza
  exact ⟨i, hza⟩
theorem segment_subset_frontier (h : Hoop A k v) (i : ZMod k) :
    segment ℝ (v i) (v (i + 1)) ⊆ frontier (convexHull ℝ (A : Set R2d)) := by
  intro z hz
  have hmem := subset_convexHull ℝ (A : Set R2d)
  have hzK := (convex_convexHull ℝ (A : Set R2d)).segment_subset (hmem (h.mem i)) (hmem (h.mem (i + 1))) hz
  refine ⟨subset_closure hzK, fun hint => ?_⟩
  have h1 := h.mem_interior_iff.1 hint i
  obtain ⟨s, t, _, _, hst, rfl⟩ := hz
  have h2 := ori_comb2 (v i) (v (i + 1)) (v i) (v (i + 1)) hst
  rw [ori_left, ori_right] at h2
  have h3 : ori (v i) (v (i + 1)) (s • v i + t • v (i + 1)) = cross (v (i + 1) - v i) (s • v i + t • v (i + 1) - v i) := rfl
  rw [← h3, h2] at h1
  simp at h1
theorem hullVertices_eq (h : Hoop A k v) (x : R2d) : x ∈ Erdos99.hullVertices A ↔ ∃ i, v i = x := by
  have := h.neZero
  constructor
  · intro hx
    have h1 := Erdos99.extreme_of_mem_hullVertices hx
    rw [← h.hull_corners] at h1
    exact mem_corners.1 (Finset.mem_coe.1 (extremePoints_convexHull_subset h1))
  · rintro ⟨i, rfl⟩
    exact h.mem_hullVertices i
theorem partner_corner (h : Hoop A k v) {i : ZMod k} {p : R2d} (hp : p ∈ A)
    (hd : dist (v i) p = Metric.diam (A : Set R2d)) : ∃ j, v j = p := by
  apply (h.hullVertices_eq p).1
  refine Erdos99.mem_hullVertices_of_diam hp (h.mem i) ?_ (by rw [dist_comm]; exact hd)
  intro h0
  rw [h0, dist_self] at hd
  have := h.one_le_diam
  linarith
theorem diamPoints_eq (h : Hoop A k v) (x : R2d) : x ∈ Erdos99Lean.diamPoints A ↔ ∃ i, v i = x := by
  unfold Erdos99Lean.diamPoints
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, q, hq, hd⟩
    apply (h.hullVertices_eq x).1
    refine Erdos99.mem_hullVertices_of_diam hx hq ?_ hd
    intro h0
    rw [h0, dist_self] at hd
    have := h.one_le_diam
    linarith
  · rintro ⟨i, rfl⟩
    exact ⟨h.mem i, h.partner i⟩
theorem ccwHullSides_eq (h : Hoop A k v) (p : R2d × R2d) :
    p ∈ Erdos99.ccwHullSides A ↔ ∃ i, p = (v i, v (i + 1)) := by
  rw [Erdos99.mem_ccwHullSides]
  have hs : ∀ i, Erdos99.IsCcwHullSide A (v i) (v (i + 1)) := fun i =>
    ⟨h.mem_hullVertices i, h.mem_hullVertices (i + 1), h.ne_succ i, fun y hy => h.left_nonneg i hy⟩
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := (h.hullVertices_eq _).1 hp.1
    refine ⟨i, Prod.ext hi.symm ?_⟩
    rw [← hi] at hp
    exact hp.succ_unique (hs i)
  · rintro ⟨i, rfl⟩
    exact hs i
theorem dist_le_diam (_h : Hoop A k v) {x y : R2d} (hx : x ∈ convexHull ℝ (A : Set R2d)) (hy : y ∈ convexHull ℝ (A : Set R2d)) :
    dist x y ≤ Metric.diam (A : Set R2d) := by
  rw [← convexHull_diam]
  exact Metric.dist_le_diam_of_mem (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded hx hy
theorem partner_inner_neg (h : Hoop A k v) {i : ZMod k} {p : R2d} (hp : p ∈ A)
    (hd : dist (v i) p = Metric.diam (A : Set R2d)) {x : R2d} (hx : x ∈ convexHull ℝ (A : Set R2d)) (hne : x ≠ v i) :
    inner ℝ (x - v i) (v i - p) < 0 := by
  have h1 := h.dist_le_diam hx (subset_convexHull ℝ _ (Finset.mem_coe.2 hp))
  rw [← hd, dist_eq_norm, dist_eq_norm] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [show x - p = (x - v i) + (v i - p) by abel, norm_add_sq_real] at h2
  have h3 : 0 < ‖x - v i‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h4 : 0 < ‖x - v i‖ ^ 2 := by positivity
  linarith
theorem cornerPerimeter_eq [NeZero k] (h : Hoop A k v) : Erdos99Lean.cornerPerimeter (corners v) = k := by
  unfold Erdos99Lean.cornerPerimeter
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)), Finset.sum_const, h.card_corners, nsmul_eq_mul, mul_one]
  intro a ha
  obtain ⟨i, rfl⟩ := mem_corners.1 ha
  rw [h.polySucc_eq, h.norm_dir]
theorem card_le_pi_mul_diam (h : Hoop A k v) : (k : ℝ) ≤ π * Metric.diam (A : Set R2d) := by
  have := h.neZero
  rw [← h.cornerPerimeter_eq]
  refine (Erdos99Lean.cornerPerimeter_le_pi_mul_diam h.inConvexPosition h.three_le_card).trans ?_
  exact mul_le_mul_of_nonneg_left (Metric.diam_mono (Finset.coe_subset.2 h.corners_subset) A.finite_toSet.isBounded) pi_pos.le
end Hoop
end E99Hoop
end

section -- Erdos99Lean.L4Hull
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def cornersOf (A : Finset R2d) : Finset R2d :=
  A.filter (fun x => x ∈ Set.extremePoints ℝ (convexHull ℝ (A : Set R2d)))
theorem cornersOf_subset (A : Finset R2d) : cornersOf A ⊆ A := Finset.filter_subset _ _
theorem extremePoints_convexHull_eq_cornersOf (A : Finset R2d) :
    Set.extremePoints ℝ (convexHull ℝ (A : Set R2d)) = (cornersOf A : Set R2d) := by
  ext z
  constructor
  · intro hz
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨extremePoints_convexHull_subset hz, hz⟩)
  · intro hz
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
theorem convexHull_cornersOf (A : Finset R2d) :
    convexHull ℝ (cornersOf A : Set R2d) = convexHull ℝ (A : Set R2d) := by
  have hK := closure_convexHull_extremePoints (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ (A : Set R2d))
  rw [extremePoints_convexHull_eq_cornersOf] at hK
  rw [← hK, ((cornersOf A).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq]
theorem inConvexPosition_cornersOf (A : Finset R2d) : InConvexPosition (cornersOf A) := by
  intro x hx
  rw [convexHull_cornersOf]
  exact (Finset.mem_filter.1 hx).2
theorem cornersOf_nonempty {A : Finset R2d} (hA : A.Nonempty) : (cornersOf A).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hc := convexHull_cornersOf A
  rw [h, Finset.coe_empty, convexHull_empty] at hc
  obtain ⟨p, hp⟩ := hA
  have hpA := subset_convexHull ℝ (A : Set R2d) (Finset.mem_coe.2 hp)
  rw [← hc] at hpA
  exact hpA
theorem card_le_of_sep_Icc (T : Finset ℝ) : ∀ L : ℝ, 0 ≤ L →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ |x - y|) → (∀ x ∈ T, 0 ≤ x ∧ x ≤ L) → (T.card : ℝ) ≤ L + 1 := by
  induction T using Finset.induction_on_max with
  | empty =>
    intro L hL _ _
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  | insert a s ha ih =>
    intro L hL hsep hT
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem has]
    push_cast
    have haL : a ≤ L := (hT a (Finset.mem_insert_self a s)).2
    rcases s.eq_empty_or_nonempty with hs | hs
    · rw [hs, Finset.card_empty]
      push_cast
      linarith
    · have hle : ∀ x ∈ s, x ≤ a - 1 := by
        intro x hx
        have hxa : x < a := ha x hx
        have h1 := hsep x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (ne_of_lt hxa)
        rw [abs_of_neg (by linarith)] at h1
        linarith
      obtain ⟨x0, hx0⟩ := hs
      have h0 : 0 ≤ a - 1 := le_trans (hT x0 (Finset.mem_insert_of_mem hx0)).1 (hle x0 hx0)
      have hs' := ih (a - 1) h0
        (fun x hx y hy hxy => hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx => ⟨(hT x (Finset.mem_insert_of_mem hx)).1, hle x hx⟩)
      linarith
theorem card_le_of_subset_segment {A : Finset R2d} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    {a b : R2d} (hA : ∀ x ∈ A, x ∈ segment ℝ a b) : (A.card : ℝ) ≤ dist a b + 1 := by
  have hpar : ∀ x ∈ A, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = a + θ • (b - a) := by
    intro x hx
    have h := hA x hx
    rw [segment_eq_image'] at h
    obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := h
    exact ⟨θ, h0, h1, hθ.symm⟩
  choose! θ hθ0 hθ1 hθx using hpar
  have hdist : ∀ x ∈ A, ∀ y ∈ A, dist x y = |θ x * dist a b - θ y * dist a b| := by
    intro x hx y hy
    have e : x - y = (θ x - θ y) • (b - a) := by
      conv_lhs => rw [hθx x hx, hθx y hy]
      rw [sub_smul]
      abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm b a, ← sub_mul,
      abs_mul, abs_of_nonneg (dist_nonneg (x := a) (y := b))]
  set f : R2d → ℝ := fun x => θ x * dist a b with hf
  have hinj : Set.InjOn f (A : Set R2d) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    rw [hdist x hx y hy] at h1
    have h2 : θ x * dist a b - θ y * dist a b = 0 := by
      have := hxy
      simp only [hf] at this
      linarith
    rw [h2, abs_zero] at h1
    linarith
  have hcard : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
  have hT := card_le_of_sep_Icc (A.image f) (dist a b) dist_nonneg
    (by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      have hxy : x ≠ y := fun h => huv (by rw [h])
      have h1 := hsep x hx y hy hxy
      rw [hdist x hx y hy] at h1
      exact h1)
    (by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      have hd : 0 ≤ dist a b := dist_nonneg
      constructor
      · exact mul_nonneg (hθ0 x hx) hd
      · have := mul_le_mul_of_nonneg_right (hθ1 x hx) hd
        simp only [hf]
        linarith)
  rw [hcard] at hT
  exact hT
theorem card_mul_le_area_add {A : Finset R2d} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (h3 : 3 ≤ (cornersOf A).card) :
    (A.card : ℝ) * (Real.sqrt 3 / 2) ≤ planeArea (convexHull ℝ (A : Set R2d)) +
      (Real.sqrt 3)⁻¹ * (Real.pi * Metric.diam (A : Set R2d)) + Real.pi / 3 := by
  set X := cornersOf A with hXdef
  set ρ : ℝ := (Real.sqrt 3)⁻¹ with hρdef
  have hρ : 0 ≤ ρ := by positivity
  have hρ2 : ρ * ρ = 1 / 3 := by
    rw [hρdef, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hcell : ∀ y ∈ A, E99.DensityBound.voronoiCell A y ⊆ minkBall (convexHull ℝ (X : Set R2d)) ρ := by
    intro y hy z hz
    refine ⟨y, ?_, ?_⟩
    · rw [hXdef, convexHull_cornersOf]
      exact subset_convexHull ℝ _ (Finset.mem_coe.2 hy)
    · have h1 : dist z y ^ 2 < 1 / 3 := hz.1
      by_contra hc
      push Not at hc
      have h2 := mul_self_lt_mul_self hρ hc
      nlinarith
  have hV := card_mul_le_volume hsep (Finset.Subset.refl A) hcell
  have hM := volume_minkBall_le (inConvexPosition_cornersOf A) h3 hρ
  have hfin : MeasureTheory.volume (convexHull ℝ (X : Set R2d)) ≠ ⊤ :=
    ((X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top).ne
  have hper0 : 0 ≤ cornerPerimeter X := Finset.sum_nonneg fun a _ => norm_nonneg _
  have hs : 0 ≤ ρ * cornerPerimeter X + Real.pi * ρ ^ 2 := by positivity
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hs] at hM
  have hle := hV.trans hM
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hs)] at hle
  have harea : (MeasureTheory.volume (convexHull ℝ (X : Set R2d))).toReal =
      planeArea (convexHull ℝ (A : Set R2d)) := by
    rw [hXdef, convexHull_cornersOf]
    rfl
  have hbA : Bornology.IsBounded (A : Set R2d) := A.finite_toSet.isBounded
  have hdX : Metric.diam (X : Set R2d) ≤ Metric.diam (A : Set R2d) :=
    Metric.diam_mono (Finset.coe_subset.2 (cornersOf_subset A)) hbA
  have hP : cornerPerimeter X ≤ Real.pi * Metric.diam (A : Set R2d) :=
    (cornerPerimeter_le_pi_mul_diam (inConvexPosition_cornersOf A) h3).trans
      (mul_le_mul_of_nonneg_left hdX Real.pi_pos.le)
  have hρP : ρ * cornerPerimeter X ≤ ρ * (Real.pi * Metric.diam (A : Set R2d)) :=
    mul_le_mul_of_nonneg_left hP hρ
  have hpi : Real.pi * ρ ^ 2 = Real.pi / 3 := by
    rw [sq, hρ2]
    ring
  rw [harea, hpi] at hle
  linarith
theorem IsOptimal.l4AreaAt {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    L4AreaAt A := by
  unfold L4AreaAt
  set D := Metric.diam (A : Set R2d) with hDdef
  set s := Real.sqrt 3 with hsdef
  have hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun x hx y hy hxy => hA.2.1.1 x hx y hy hxy
  have hs0 : 0 < s := by positivity
  have hss : s * s = 3 := Real.mul_self_sqrt (by norm_num)
  have hs74 : s ≤ 7 / 4 := by nlinarith
  have hs2 : s < 2 := by linarith
  have hpi := Real.pi_gt_three
  have hD0 : 0 ≤ D := by linarith
  have hup := hA.diam_le_sharp
  have hD2 : D ^ 2 ≤ 2 * s * (n : ℝ) / Real.pi := by
    have h := pow_le_pow_left₀ hD0 hup 2
    rwa [Real.sq_sqrt (by positivity)] at h
  rw [le_div_iff₀ Real.pi_pos] at hD2
  have hn : (A.card : ℝ) = n := by rw [hA.1]
  have hcnt : Real.pi * D ^ 2 / 4 ≤ (A.card : ℝ) * (s / 2) := by
    rw [hn]
    nlinarith
  by_cases h3 : 3 ≤ (cornersOf A).card
  · have key := card_mul_le_area_add hsep h3
    have e1 : s⁻¹ * (Real.pi * D) = Real.pi * D / s := by
      rw [inv_mul_eq_div]
    have e3 : Real.pi / 3 ≤ Real.pi * D / s := by
      rw [le_div_iff₀ hs0]
      nlinarith
    have e2 : 2 * Real.pi / s * D = 2 * (Real.pi * D / s) := by ring
    rw [e1] at key
    rw [e2]
    linarith
  · exfalso
    have hAne : A.Nonempty := Finset.card_pos.1 (by have := two_le_card A hA.2.1; omega)
    have hXne := cornersOf_nonempty hAne
    have hpos := Finset.card_pos.2 hXne
    have hseg : ∃ a ∈ A, ∃ b ∈ A, ∀ x ∈ A, x ∈ segment ℝ a b := by
      rcases (show (cornersOf A).card = 1 ∨ (cornersOf A).card = 2 by omega) with h1 | h2
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
        have haA : a ∈ A := cornersOf_subset A (by rw [ha]; exact Finset.mem_singleton_self a)
        refine ⟨a, haA, a, haA, fun x hx => ?_⟩
        have hxc := subset_convexHull ℝ (A : Set R2d) (Finset.mem_coe.2 hx)
        rw [← convexHull_cornersOf, ha, Finset.coe_singleton, convexHull_singleton] at hxc
        rw [segment_same]
        exact hxc
      · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 h2
        have haA : a ∈ A := cornersOf_subset A (by rw [hab]; exact Finset.mem_insert_self a {b})
        have hbX : b ∈ cornersOf A := by
          rw [hab]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hbA : b ∈ A := cornersOf_subset A hbX
        refine ⟨a, haA, b, hbA, fun x hx => ?_⟩
        have hxc := subset_convexHull ℝ (A : Set R2d) (Finset.mem_coe.2 hx)
        rw [← convexHull_cornersOf, hab, Finset.coe_pair, convexHull_pair] at hxc
        exact hxc
    obtain ⟨a, ha, b, hb, hsub⟩ := hseg
    have hc := card_le_of_subset_segment hsep hsub
    have hab : dist a b ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ha hb
    have hcD : (A.card : ℝ) ≤ D + 1 := by linarith
    have h1 : (A.card : ℝ) * (s / 2) ≤ (D + 1) * (7 / 8) := by
      have hc0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      nlinarith
    nlinarith
theorem l4Area : L4Area := fun _ _ hA hD => hA.l4AreaAt hD
theorem IsOptimal.s0a_hull_bon (hBon : Bonnesen) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) :=
  hA.s0a_hull hBon l4Area hD
theorem IsOptimal.s0a_hull_pos_bon (hBon : Bonnesen) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 0 < Metric.diam (A : Set R2d)) :
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) :=
  hA.s0a_hull_pos hBon l4Area hD
theorem IsOptimal.rho_hull_le_rpow_bon (hBon : Bonnesen) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    hullRho A ≤ 10367 / 10000 * Metric.diam (A : Set R2d) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) :=
  hA.rho_hull_le_rpow hBon l4Area hD
end Erdos99Lean
end

section -- Erdos99Lean.Z4Geom
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem toC_symm_mem_segment {a b c : ℂ} (h : c ∈ segment ℝ a b) :
    Erdos99.toC.symm c ∈ segment ℝ (Erdos99.toC.symm a) (Erdos99.toC.symm b) := by
  rw [segment_eq_image'] at h ⊢
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, by rw [map_add, map_smul, map_sub]⟩
theorem toC_mem_segment {a b c : R2d} (h : c ∈ segment ℝ a b) :
    Erdos99.toC c ∈ segment ℝ (Erdos99.toC a) (Erdos99.toC b) := by
  rw [segment_eq_image'] at h ⊢
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht, by simp⟩
theorem norm_polar {ρ θ : ℝ} (hρ : 0 < ρ) : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
theorem mem_sector_of_ne {z y : ℂ} {r : ℝ} (hy : dist y z < r) (hne : y ≠ z) : y ∈ sector z r (-4) 4 := by
  have hpos : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hθ : Complex.arg (y - z) ∈ Set.Ioo (-4 : ℝ) 4 := by
    constructor
    · linarith [Complex.neg_pi_lt_arg (y - z), Real.pi_lt_four]
    · linarith [Complex.arg_le_pi (y - z), Real.pi_lt_four]
  have h := mem_sector (v := z) hpos (by rw [← dist_eq_norm]; exact hy) hθ
  rwa [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel] at h
theorem exists_bdryEdge_of_mem_frontier {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) (hdeg : ∀ v ∈ V, ∃ u, s(v, u) ∈ E) {z : ℂ}
    (hz : z ∈ frontier f) :
    ∃ e ∈ EstablishedExternalResults.bdryEdges E f, z ∈ EstablishedExternalResults.edgeSeg e := by
  by_contra hcon
  push Not at hcon
  set B := EstablishedExternalResults.bdryEdges E f with hB
  have hfB : f ∈ EstablishedExternalResults.faces V B := EstablishedExternalResults.mem_faces_bdryEdges hP hf
  have hfo : IsOpen f := EstablishedExternalResults.isOpen_face hf
  rw [hfo.frontier_eq] at hz
  obtain ⟨hzc, hzf⟩ := hz
  obtain ⟨x0, -, hfx0⟩ := EstablishedExternalResults.mem_faces_iff.1 hfB
  have hDo : IsOpen (EstablishedExternalResults.drawing V B)ᶜ :=
    (EstablishedExternalResults.isClosed_drawing V B).isOpen_compl
  have hzD : z ∈ EstablishedExternalResults.drawing V B := by
    by_contra hzD
    apply hzf
    rw [hfx0] at hzc ⊢
    exact EstablishedExternalResults.mem_face_of_mem_closure hDo hzc hzD
  have hzV : z ∈ V := by
    rcases hzD with h | h
    · exact h
    · simp only [Set.mem_iUnion] at h
      obtain ⟨e, he, hze⟩ := h
      exact absurd hze (hcon e he)
  set K : Set ℂ := ((V.erase z : Finset ℂ) : Set ℂ) ∪ ⋃ e ∈ B, EstablishedExternalResults.edgeSeg e with hK
  have hKc : IsClosed K :=
    (V.erase z).finite_toSet.isClosed.union
      (B.finite_toSet.isClosed_biUnion fun e _ => EstablishedExternalResults.isClosed_edgeSeg e)
  have hzK : z ∉ K := by
    rintro (h | h)
    · exact Finset.notMem_erase z V h
    · simp only [Set.mem_iUnion] at h
      obtain ⟨e, he, hze⟩ := h
      exact hcon e he hze
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl z hzK
  have hsec : sector z r (-4) 4 ⊆ (EstablishedExternalResults.drawing V B)ᶜ := by
    rintro y ⟨⟨ρ, θ⟩, ⟨⟨hρ0, hρr⟩, -⟩, rfl⟩ hyD
    set y := z + (ρ : ℂ) * Complex.exp (θ * Complex.I) with hy
    have hyz : dist y z = ρ := by
      rw [dist_eq_norm, hy, add_sub_cancel_left, norm_polar hρ0]
    have hyne : y ≠ z := by
      intro h
      rw [h, dist_self] at hyz
      linarith
    have hyK : y ∈ Kᶜ := hball (by rw [Metric.mem_ball, hyz]; exact hρr)
    apply hyK
    rcases hyD with h | h
    · exact Or.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyne, h⟩))
    · exact Or.inr h
  obtain ⟨y, hyf, hyz⟩ := Metric.mem_closure_iff.1 hzc r hr
  have hyne : y ≠ z := fun h => hzf (h ▸ hyf)
  have hysec : y ∈ sector z r (-4) 4 := mem_sector_of_ne (by rw [dist_comm]; exact hyz) hyne
  have hsecf : sector z r (-4) 4 ⊆ f := by
    have hyf' := hyf
    rw [hfx0] at hyf' ⊢
    rw [connectedComponentIn_eq hyf']
    exact (isPreconnected_sector z r (-4) 4).subset_connectedComponentIn hysec hsec
  obtain ⟨u, hu⟩ := hdeg z hzV
  have hzu : z ≠ u := fun h => hP.not_diag _ hu (Sym2.mk_isDiag_iff.2 h)
  set L := ‖u - z‖ with hL
  have hLpos : 0 < L := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzu))
  set t : ℝ := min (1 / 2) (r / (2 * L)) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htL : t * L < r := by
    have h1 : t ≤ r / (2 * L) := min_le_right _ _
    have h2 : t * L ≤ r / (2 * L) * L := mul_le_mul_of_nonneg_right h1 hLpos.le
    have h3 : r / (2 * L) * L = r / 2 := by field_simp
    linarith
  set y' : ℂ := z + t • (u - z) with hy'
  have hy'seg : y' ∈ openSegment ℝ z u := by
    rw [openSegment_eq_image']
    exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hy'sec : y' ∈ sector z r (-4) 4 := by
    apply mem_sector_of_ne
    · rw [hy', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      exact htL
    · intro h
      have h2 : t • (u - z) = 0 := by rw [hy'] at h; linear_combination h
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact ht0.ne' h3
      · exact hzu (sub_eq_zero.1 h3).symm
  have hB' : s(z, u) ∈ B := by
    rw [hB, EstablishedExternalResults.bdryEdges, Finset.mem_filter]
    refine ⟨hu, y', ?_, subset_closure (hsecf hy'sec)⟩
    rw [EstablishedExternalResults.edgeOpenSeg_mk]
    exact hy'seg
  exact hcon _ hB' (by rw [EstablishedExternalResults.edgeSeg_mk]; exact left_mem_segment ℝ z u)
theorem core_hasEdge (A : Finset R2d) :
    ∀ v ∈ Erdos99.cVerts (core A), ∃ u, s(v, u) ∈ Erdos99.cUnitEdges (core A) := by
  intro v hv
  have hv' : Erdos99.toC.symm v ∈ core A := Erdos99.mem_cVerts.1 hv
  obtain ⟨hvA, q, hqA, hq⟩ := (mem_core A _).1 hv'
  have hqc : q ∈ core A := (mem_core A q).2 ⟨hqA, _, hvA, by rw [dist_comm]; exact hq⟩
  refine ⟨Erdos99.toC q, (mk_mem_cUnitEdges' _ _ _).2 ⟨hv', by simpa using hqc, ?_⟩⟩
  rw [← Erdos99.dist_toC, LinearIsometryEquiv.apply_symm_apply] at hq
  exact hq
theorem volume_faceCollar_le {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) (hc : numComps V E = 1)
    (hunit : ∀ a b, s(a, b) ∈ E → dist a b = 1) {f : Set ℂ} (hf : f ∈ EstablishedExternalResults.faces V E)
    {w : ℝ} (hw : 0 ≤ w) :
    MeasureTheory.volume {p : R2d | ∃ e ∈ EstablishedExternalResults.bdryEdges E f,
        ∃ c ∈ EstablishedExternalResults.edgeSeg e, dist (Erdos99.toC p) c ≤ w} ≤
      ENNReal.ofReal (2 * w * (sideLen V E f : ℝ) + Real.pi * w ^ 2) := by
  set R := {p : R2d | ∃ e ∈ EstablishedExternalResults.bdryEdges E f,
        ∃ c ∈ EstablishedExternalResults.edgeSeg e, dist (Erdos99.toC p) c ≤ w} with hR
  by_cases hB : (EstablishedExternalResults.bdryEdges E f).Nonempty
  swap
  · have hR0 : R = ∅ := by
      ext p
      simp only [hR, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨e, he, -⟩
      exact hB ⟨e, he⟩
    rw [hR0, MeasureTheory.measure_empty]
    exact zero_le
  obtain ⟨e0, he0⟩ := hB
  have hE : E.Nonempty := ⟨e0, (Finset.mem_filter.1 he0).1⟩
  have hd0 : ∃ d0 ∈ darts V E, leftFace V E d0.1 d0.2 = f := by
    induction e0 using Sym2.ind with
    | h a b =>
      have he : s(a, b) ∈ E := (Finset.mem_filter.1 he0).1
      rcases (mem_bdryEdges_iff hP he hf).1 he0 with h | h
      · exact ⟨(a, b), (mem_darts hP).2 he, h⟩
      · exact ⟨(b, a), (mem_darts hP).2 (swap_mem_edges he), h⟩
  obtain ⟨d0, hd0, hd0f⟩ := hd0
  set σ := faceSucc V E with hσ
  set m := Function.minimalPeriod σ d0 with hm
  have hmL : m = sideLen V E f := by
    rw [hm, ← card_orbitIn_eq_minimalPeriod hP hd0, card_orbitIn_eq_sideLen hP hc hE hd0, hd0f]
  have hmpos : 0 < m := by
    obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hP) (faceSucc_injOn hP) hd0
    exact Function.minimalPeriod_pos_of_mem_periodicPts (Function.mk_mem_periodicPts hm0 hm0d)
  set p : ℕ → R2d := fun i => Erdos99.toC.symm ((σ^[i] d0).1) with hp
  have hiter : ∀ i, σ^[i] d0 ∈ darts V E := fun i => (faceSucc_mapsTo hP).iterate i hd0
  have hsucc : ∀ i, p (i + 1) = Erdos99.toC.symm ((σ^[i] d0).2) := by
    intro i
    simp only [hp]
    rw [Function.iterate_succ_apply', hσ, faceSucc_fst]
  have hlen : walkLength p m = m := by
    unfold walkLength
    have h1 : ∀ i ∈ Finset.range m, dist (p i) (p (i + 1)) = 1 := by
      intro i _
      rw [hsucc i]
      simp only [hp]
      rw [← Erdos99.dist_toC, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      exact hunit _ _ ((mem_darts hP).1 (hiter i))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsub : R ⊆ walkTube p m w := by
    rintro q ⟨e, he, c, hce, hqc⟩
    have heE : e ∈ E := (Finset.mem_filter.1 he).1
    obtain ⟨d, hdD, hdf, hseg⟩ : ∃ d ∈ darts V E, leftFace V E d.1 d.2 = f ∧ c ∈ segment ℝ d.1 d.2 := by
      induction e using Sym2.ind with
      | h a b =>
        rw [EstablishedExternalResults.edgeSeg_mk] at hce
        rcases (mem_bdryEdges_iff hP heE hf).1 he with h | h
        · exact ⟨(a, b), (mem_darts hP).2 heE, h, hce⟩
        · exact ⟨(b, a), (mem_darts hP).2 (swap_mem_edges heE), h, by rw [segment_symm]; exact hce⟩
    have hdo : d ∈ orbitIn σ (darts V E) d0 := by
      rw [hσ, orbitIn_eq_filter hP hc hE hd0, Finset.mem_filter, hd0f]
      exact ⟨hdD, hdf⟩
    obtain ⟨n, hn⟩ := (mem_orbitIn.1 hdo).2
    refine ⟨n % m, Nat.mod_lt _ hmpos, Erdos99.toC.symm c, ?_, ?_⟩
    · have hk : σ^[n % m] d0 = d := by rw [hm, Function.iterate_mod_minimalPeriod_eq]; exact hn
      rw [hsucc]
      simp only [hp]
      rw [hk]
      exact toC_symm_mem_segment hseg
    · rw [← Erdos99.dist_toC, LinearIsometryEquiv.apply_symm_apply]
      exact hqc
  calc MeasureTheory.volume R ≤ MeasureTheory.volume (walkTube p m w) := MeasureTheory.measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * w * walkLength p m + Real.pi * w ^ 2) := volume_walkTube_le p hw m
    _ = ENNReal.ofReal (2 * w * (sideLen V E f : ℝ) + Real.pi * w ^ 2) := by rw [hlen, hmL]
end Erdos99Lean
end

section -- E99Hoop.SecOne.RhombiArea
open scoped EuclideanGeometry
open scoped Classical
namespace E99Hoop.SecOne
open Erdos99Lean
noncomputable def rhombusArea (Q : Finset R2d) : ℝ :=
  (MeasureTheory.volume (convexHull ℝ (Q : Set R2d))).toReal
theorem convex_paraClosed (a u w : R2d) : Convex ℝ (Erdos99.paraClosed a u w) := by
  rintro _ ⟨s, t, h1, h2, h3, h4, rfl⟩ _ ⟨s', t', h1', h2', h3', h4', rfl⟩ α β hα hβ hαβ
  obtain ⟨c1, c2⟩ := convex_Icc (0 : ℝ) 1 ⟨h1, h2⟩ ⟨h1', h2'⟩ hα hβ hαβ
  obtain ⟨c3, c4⟩ := convex_Icc (0 : ℝ) 1 ⟨h3, h4⟩ ⟨h3', h4'⟩ hα hβ hαβ
  simp only [smul_eq_mul] at c1 c2 c3 c4
  refine ⟨α * s + β * s', α * t + β * t', c1, c2, c3, c4, ?_⟩
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  module
theorem vertices_subset_paraClosed (a u w : R2d) :
    ((({a, a + u, a + w, a + u + w} : Finset R2d)) : Set R2d) ⊆ Erdos99.paraClosed a u w := by
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by simp⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, by simp⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, by simp⟩
  · exact ⟨1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by simp⟩
theorem volume_hull_rep (a u w : R2d) :
    MeasureTheory.volume (convexHull ℝ ((({a, a + u, a + w, a + u + w} : Finset R2d)) : Set R2d)) =
      ENNReal.ofReal |Erdos99.cr u w| := by
  apply le_antisymm
  · have hsub : convexHull ℝ ((({a, a + u, a + w, a + u + w} : Finset R2d)) : Set R2d) ⊆
        closure (Erdos99.paraOpen a u w) :=
      (convexHull_min (vertices_subset_paraClosed a u w) (convex_paraClosed a u w)).trans
        (Erdos99.paraClosed_subset_closure a u w)
    have hcl : closure (Erdos99.paraOpen a u w) ⊆
        Erdos99.paraOpen a u w ∪ frontier (Erdos99.paraOpen a u w) := by
      rw [closure_eq_self_union_frontier]
    calc _ ≤ MeasureTheory.volume (Erdos99.paraOpen a u w ∪ frontier (Erdos99.paraOpen a u w)) :=
          MeasureTheory.measure_mono (hsub.trans hcl)
      _ ≤ MeasureTheory.volume (Erdos99.paraOpen a u w) +
          MeasureTheory.volume (frontier (Erdos99.paraOpen a u w)) := MeasureTheory.measure_union_le _ _
      _ = ENNReal.ofReal |Erdos99.cr u w| := by
          rw [(Erdos99.convex_paraOpen a u w).addHaar_frontier MeasureTheory.volume, add_zero,
            Erdos99.volume_paraOpen]
  · rw [← Erdos99.volume_paraOpen a u w]
    refine MeasureTheory.measure_mono ((Erdos99.paraOpen_subset_paraClosed a u w).trans
      ((Erdos99.paraClosed_subset_convexHull a u w).trans (convexHull_mono ?_)))
    intro v hv
    simpa using hv
theorem rhombusArea_eq (a u w : R2d) :
    rhombusArea {a, a + u, a + w, a + u + w} = |Erdos99.cr u w| := by
  unfold rhombusArea
  rw [volume_hull_rep, ENNReal.toReal_ofReal (abs_nonneg _)]
theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem abs_cr_sq {u w : R2d} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    |Erdos99.cr u w| ^ 2 + |inner ℝ u w| ^ 2 = 1 := by
  have h := Erdos99.cr_sq_add_inner_sq u w
  rw [hu, hw] at h
  rw [sq_abs, sq_abs]
  linarith
theorem abs_cr_bounds {u w : R2d} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hi : |inner ℝ u w| < 1 / 2) :
    Real.sqrt 3 / 2 < |Erdos99.cr u w| ∧ |Erdos99.cr u w| ≤ 1 := by
  have h := abs_cr_sq hu hw
  have h0 := abs_nonneg (inner ℝ u w)
  have h1 := abs_nonneg (Erdos99.cr u w)
  have h3 := sqrt3_sq
  have h4 := Real.sqrt_nonneg 3
  constructor <;> nlinarith
theorem core_sep {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    ∀ p ∈ core A, ∀ q ∈ core A, p ≠ q → 1 ≤ dist p q :=
  fun p hp q hq => hsep p (core_subset A hp) q (core_subset A hq)
theorem rhombusArea_bounds {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) {Q : Finset R2d} (hQ : Q ∈ Erdos99.rhombi (core A)) :
    Real.sqrt 3 / 2 < rhombusArea Q ∧ rhombusArea Q ≤ 1 := by
  obtain ⟨a, u, w, rfl, hu, hw, hi⟩ :=
    Erdos99.rhombus_rep (core_sep hsep) (not_hasUnitTriangle_of_subset htf (core_subset A)) hQ
  rw [rhombusArea_eq]
  exact abs_cr_bounds hu hw hi
theorem cell_disjoint_rhombus {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {x : R2d} (hx : x ∈ rattlers A) {a u w : R2d}
    (hV : ({a, a + u, a + w, a + u + w} : Finset R2d) ⊆ core A) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |inner ℝ u w| < 1 / 2) :
    Disjoint (E99.DensityBound.voronoiCell A x) (Erdos99.paraOpen a u w) := by
  have hxA : x ∈ A := (Finset.mem_sdiff.1 hx).1
  have hxC : x ∉ core A := (Finset.mem_sdiff.1 hx).2
  have hcr := Erdos99.cr_ne_zero_of_rep hu hw hi
  rw [Set.disjoint_left]
  intro y hy hyP
  have hyx : dist y x ^ 2 < 1 / 3 := hy.1
  have hxP : x ∉ Erdos99.paraOpen a u w := fun h =>
    hxC (hV (Erdos99.mem_of_mem_paraClosed hsep hu hw (hV.trans (core_subset A)) hxA
      (Erdos99.paraOpen_subset_paraClosed a u w h)))
  obtain ⟨z, hz, hzc, hzo⟩ := Erdos99.exists_mem_segment_diff hcr hyP hxP
  have hzx : dist x z ≤ dist y x := by
    have h1 := dist_add_dist_of_mem_segment hz
    have h2 := dist_nonneg (x := y) (y := z)
    rw [dist_comm x z]
    linarith
  have key : ∀ p ∈ core A, ∀ q ∈ core A, dist p q = 1 → z ∈ segment ℝ p q → False := by
    intro p hp q hq hpq hzs
    have h1 := hsep x hxA p (core_subset A hp) (fun h => hxC (h ▸ hp))
    have h2 := hsep x hxA q (core_subset A hq) (fun h => hxC (h ▸ hq))
    have h3 := dist_sq_segment_ge hpq.le h1 h2 hzs
    nlinarith [dist_nonneg (x := x) (y := z)]
  have m1 : a ∈ core A := hV (by simp)
  have m2 : a + u ∈ core A := hV (by simp)
  have m3 : a + w ∈ core A := hV (by simp)
  have m4 : a + u + w ∈ core A := hV (by simp)
  rcases Erdos99.mem_sides_of_mem_paraClosed hzc hzo with h | h | h | h
  · exact key _ m1 _ m2 (by simp [hu]) h
  · exact key _ m2 _ m4 (by simp [hw]) h
  · refine key _ m3 _ m4 ?_ h
    rw [show a + u + w = (a + w) + u by abel]
    simp [hu]
  · exact key _ m1 _ m3 (by simp [hw]) h
theorem packing_le {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hne : A.Nonempty) :
    ((rattlers A).card : ℝ) * (Real.sqrt 3 / 2) +
        ∑ Q ∈ Erdos99.rhombi (core A), rhombusArea Q ≤
      Real.pi * (Metric.diam (A : Set R2d) + 2 * (Real.sqrt 3)⁻¹) ^ 2 / 4 := by
  set D := Metric.diam (A : Set R2d) with hD
  set ρ : ℝ := (Real.sqrt 3)⁻¹ with hρdef
  have hρ : 0 ≤ ρ := by positivity
  have hρ2 : ρ ^ 2 = 1 / 3 := by rw [hρdef, inv_pow, sqrt3_sq]; norm_num
  have hrepQ := fun Q (hQ : Q ∈ Erdos99.rhombi (core A)) =>
    Erdos99.rhombus_rep (core_sep hsep) (not_hasUnitTriangle_of_subset htf (core_subset A)) hQ
  choose! a U W hrep hu hw hi using hrepQ
  have hsubX : ∀ Q ∈ Erdos99.rhombi (core A), Q ⊆ core A ∧ Q.card = 4 := fun Q hQ =>
    Finset.mem_powersetCard.1 (Finset.mem_filter.1 hQ).1
  set P : Finset R2d → Set R2d := fun Q => Erdos99.paraOpen (a Q) (U Q) (W Q) with hP
  have hPm : ∀ Q ∈ Erdos99.rhombi (core A), MeasurableSet (P Q) := fun Q hQ =>
    (Erdos99.isOpen_paraOpen (Erdos99.cr_ne_zero_of_rep (hu Q hQ) (hw Q hQ) (hi Q hQ))).measurableSet
  have hdisj : (↑(Erdos99.rhombi (core A)) : Set (Finset R2d)).PairwiseDisjoint P := by
    intro Q hQ Q' hQ' hne
    have h1 := hsubX Q hQ
    have h2 := hsubX Q' hQ'
    rw [hrep Q hQ] at h1 hne
    rw [hrep Q' hQ'] at h2 hne
    exact Erdos99.paraOpen_disjoint (core_sep hsep) h1.1 (hu Q hQ) (hw Q hQ) (hi Q hQ) h2.1 (hu Q' hQ')
      (hw Q' hQ') (hi Q' hQ') h2.2 hne
  set K : Set R2d := Metric.cthickening ρ (convexHull ℝ (A : Set R2d)) with hK
  have hcomp : IsCompact (convexHull ℝ (A : Set R2d)) := A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hKc : IsCompact K := hcomp.cthickening
  have hAK : (A : Set R2d) ⊆ K := (subset_convexHull ℝ _).trans (Metric.self_subset_cthickening _)
  have hKd : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ D + 2 * ρ := by
    intro p hp q hq
    rw [hK, hcomp.cthickening_eq_biUnion_closedBall hρ] at hp hq
    obtain ⟨p', hp', hpp⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨q', hq', hqq⟩ := Set.mem_iUnion₂.1 hq
    rw [Metric.mem_closedBall] at hpp hqq
    have h1 : dist p' q' ≤ D := by
      have := Metric.dist_le_diam_of_mem hcomp.isBounded hp' hq'
      rwa [convexHull_diam] at this
    have h2 := dist_triangle4 p p' q' q
    rw [dist_comm q' q] at h2
    linarith
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hKv := Erdos99.volume_le_of_isCompact hKc ((Finset.coe_nonempty.2 hne).mono hAK)
    (by positivity : 0 ≤ D + 2 * ρ) hKd
  set S1 : Set R2d := ⋃ x ∈ rattlers A, E99.DensityBound.voronoiCell A x with hS1
  set S2 : Set R2d := ⋃ Q ∈ Erdos99.rhombi (core A), P Q with hS2
  have hratt : rattlers A ⊆ A := Finset.sdiff_subset
  have h1K : S1 ⊆ K := by
    refine Set.iUnion₂_subset fun x hx z hz => ?_
    have h1 : dist z x ^ 2 < 1 / 3 := hz.1
    refine Metric.mem_cthickening_of_dist_le z x ρ _ (subset_convexHull ℝ _ (hratt hx)) ?_
    nlinarith [dist_nonneg (x := z) (y := x)]
  have h2K : S2 ⊆ K := by
    refine Set.iUnion₂_subset fun Q hQ => ?_
    refine Set.Subset.trans ?_ (Metric.self_subset_cthickening _)
    refine (Erdos99.paraOpen_subset_paraClosed _ _ _).trans
      ((Erdos99.paraClosed_subset_convexHull _ _ _).trans (convexHull_mono ?_))
    intro v hv
    have h1 := (hsubX Q hQ).1
    rw [hrep Q hQ] at h1
    exact core_subset A (h1 (by simpa using hv))
  have h12 : Disjoint S1 S2 := by
    rw [hS1, hS2, Set.disjoint_iUnion₂_left]
    intro x hx
    rw [Set.disjoint_iUnion₂_right]
    intro Q hQ
    have h1 := (hsubX Q hQ).1
    rw [hrep Q hQ] at h1
    exact cell_disjoint_rhombus hsep hx h1 (hu Q hQ) (hw Q hQ) (hi Q hQ)
  have hS2m : MeasurableSet S2 := Finset.measurableSet_biUnion _ hPm
  have hv1 : ENNReal.ofReal (((rattlers A).card : ℝ) * (Real.sqrt 3 / 2)) ≤ MeasureTheory.volume S1 :=
    card_mul_le_volume hsep hratt fun y hy =>
      Set.subset_biUnion_of_mem (u := fun x => E99.DensityBound.voronoiCell A x) hy
  have hv2 : MeasureTheory.volume S2 =
      ENNReal.ofReal (∑ Q ∈ Erdos99.rhombi (core A), rhombusArea Q) := by
    rw [hS2, MeasureTheory.measure_biUnion_finset hdisj hPm,
      ENNReal.ofReal_sum_of_nonneg (f := rhombusArea) (fun Q _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have h1 : rhombusArea Q = |Erdos99.cr (U Q) (W Q)| := by
      conv_lhs => rw [hrep Q hQ]
      exact rhombusArea_eq _ _ _
    rw [h1, hP]
    exact Erdos99.volume_paraOpen _ _ _
  have hs0 : 0 ≤ ∑ Q ∈ Erdos99.rhombi (core A), rhombusArea Q :=
    Finset.sum_nonneg fun Q _ => ENNReal.toReal_nonneg
  have htot : ENNReal.ofReal (((rattlers A).card : ℝ) * (Real.sqrt 3 / 2) +
      ∑ Q ∈ Erdos99.rhombi (core A), rhombusArea Q) ≤
      ENNReal.ofReal (Real.pi * (D + 2 * ρ) ^ 2 / 4) := by
    rw [ENNReal.ofReal_add (by positivity) hs0, ← hv2]
    calc _ ≤ MeasureTheory.volume S1 + MeasureTheory.volume S2 := by gcongr
      _ = MeasureTheory.volume (S1 ∪ S2) := (MeasureTheory.measure_union h12 hS2m).symm
      _ ≤ MeasureTheory.volume K := MeasureTheory.measure_mono (Set.union_subset h1K h2K)
      _ ≤ _ := hKv
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 htot
theorem pi_diam_sq_le {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A) :
    Real.pi * Metric.diam (A : Set R2d) ^ 2 / 4 ≤ (n : ℝ) * (Real.sqrt 3 / 2) := by
  have h := hA.diam_le_sharp
  have hpi := Real.pi_pos
  have h0 : (0 : ℝ) ≤ 2 * Real.sqrt 3 * n / Real.pi := by positivity
  have h1 : Metric.diam (A : Set R2d) ^ 2 ≤ 2 * Real.sqrt 3 * n / Real.pi := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ Metric.diam_nonneg h 2
  rw [le_div_iff₀ hpi] at h1
  linarith
theorem sum_area_sub_le {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    (hcount : (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1) :
    ∑ Q ∈ Erdos99.rhombi (core A), (rhombusArea Q - Real.sqrt 3 / 2) ≤
      10 * Metric.diam (A : Set R2d) := by
  have hO := hA.isMinimalOptimum.isOptimal
  have htf := hA.isMinimalOptimum.triangleFree
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := fun p hp q hq hpq => hO.2.1.1 p hp q hq hpq
  have hne : A.Nonempty := (core_nonempty A hO.2.1).mono (core_subset A)
  have hp := packing_le hsep htf hne
  have hl := pi_diam_sq_le hO
  have hq := hA.card_edgesT_le_pi_mul_diam
  have hD1 := one_le_diam A hO.2.1
  have hcard : ((rattlers A).card : ℝ) + ((core A).card : ℝ) = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (core_subset A)
    rw [hO.1] at h1
    exact_mod_cast h1
  have hc : ((core A).card : ℝ) ≤ ((Erdos99.rhombi (core A)).card : ℝ) + 2 * ((edgesT A).card : ℝ) + 1 := by
    exact_mod_cast hcount
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  set D := Metric.diam (A : Set R2d)
  set s := Real.sqrt 3 with hs
  have hs2 : s ^ 2 = 3 := sqrt3_sq
  have hs0 : 0 < s := by positivity
  have hsu : s ≤ 1.7321 := by nlinarith
  have hinv : s⁻¹ = s / 3 := by field_simp; linarith
  rw [hinv] at hp
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hexp : Real.pi * (D + 2 * (s / 3)) ^ 2 / 4 = Real.pi * D ^ 2 / 4 + Real.pi * s * D / 3 + Real.pi / 3 := by
    linear_combination (Real.pi / 9) * hs2
  rw [hexp] at hp
  have hps : Real.pi * s ≤ 5.457 := by nlinarith
  have hpsD : Real.pi * s * D ≤ 5.457 * D := mul_le_mul_of_nonneg_right hps (by linarith)
  have hv : ((core A).card : ℝ) * (s / 2) ≤
      (((Erdos99.rhombi (core A)).card : ℝ) + 2 * (Real.pi * D) + 1) * (s / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hn : (n : ℝ) * (s / 2) = ((rattlers A).card : ℝ) * (s / 2) + ((core A).card : ℝ) * (s / 2) := by
    rw [← hcard]; ring
  linarith
theorem exists_sum_area_sub_le
    (hcount : ∀ (n : ℕ) (A : Finset R2d), IsLexMinimalOptimum n A → 3 ≤ n →
      (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : Finset R2d), IsLexMinimalOptimum n A → 3 ≤ n →
      ∑ Q ∈ Erdos99.rhombi (core A), (rhombusArea Q - Real.sqrt 3 / 2) ≤ C * Metric.diam (A : Set R2d) :=
  ⟨10, by norm_num, fun n A hA hn => sum_area_sub_le hA (hcount n A hA hn)⟩
def IsFlat (η : ℝ) (Q : Finset R2d) : Prop :=
  ∃ a u w : R2d, Q = {a, a + u, a + w, a + u + w} ∧ ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ |inner ℝ u w| < 1 / 2 - η
theorem IsFlat.area_ge {η : ℝ} (hη : 0 < η) {Q : Finset R2d} (h : IsFlat η Q) :
    η / 4 ≤ rhombusArea Q - Real.sqrt 3 / 2 := by
  obtain ⟨a, u, w, rfl, hu, hw, hi⟩ := h
  rw [rhombusArea_eq]
  have h0 := abs_nonneg (inner ℝ u w)
  obtain ⟨h1, h2⟩ := abs_cr_bounds hu hw (by linarith)
  have h3 := abs_cr_sq hu hw
  have h4 := sqrt3_sq
  have h5 := Real.sqrt_nonneg 3
  have h6 : |inner ℝ u w| ^ 2 ≤ (1 / 2 - η) ^ 2 := pow_le_pow_left₀ h0 hi.le 2
  have h7 : η / 2 ≤ |Erdos99.cr u w| ^ 2 - (Real.sqrt 3 / 2) ^ 2 := by nlinarith
  have h8 : |Erdos99.cr u w| ^ 2 - (Real.sqrt 3 / 2) ^ 2 ≤ 2 * (|Erdos99.cr u w| - Real.sqrt 3 / 2) := by
    nlinarith
  linarith
theorem card_flat_le {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    (hcount : (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1)
    {η : ℝ} (hη : 0 < η) :
    (((Erdos99.rhombi (core A)).filter (IsFlat η)).card : ℝ) ≤ 40 / η * Metric.diam (A : Set R2d) := by
  have hO := hA.isMinimalOptimum.isOptimal
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := fun p hp q hq hpq => hO.2.1.1 p hp q hq hpq
  have h1 := sum_area_sub_le hA hcount
  have h2 : ∑ Q ∈ (Erdos99.rhombi (core A)).filter (IsFlat η), (η / 4) ≤
      ∑ Q ∈ (Erdos99.rhombi (core A)).filter (IsFlat η), (rhombusArea Q - Real.sqrt 3 / 2) :=
    Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.1 hQ).2.area_ge hη
  have h3 : ∑ Q ∈ (Erdos99.rhombi (core A)).filter (IsFlat η), (rhombusArea Q - Real.sqrt 3 / 2) ≤
      ∑ Q ∈ Erdos99.rhombi (core A), (rhombusArea Q - Real.sqrt 3 / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun Q hQ _ =>
      sub_nonneg.2 (rhombusArea_bounds hsep hA.isMinimalOptimum.triangleFree hQ).1.le
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  linarith
theorem square_instance :
    IsFlat (1 / 4) {(0 : R2d), 0 + !₂[1, 0], 0 + !₂[0, 1], 0 + !₂[1, 0] + !₂[0, 1]} ∧
      rhombusArea {(0 : R2d), 0 + !₂[1, 0], 0 + !₂[0, 1], 0 + !₂[1, 0] + !₂[0, 1]} = 1 := by
  constructor
  · refine ⟨0, !₂[1, 0], !₂[0, 1], rfl, ?_, ?_, ?_⟩
    · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · rw [Erdos99.inner_coord]
      norm_num
  · rw [rhombusArea_eq]
    simp [Erdos99.cr]
theorem sum_defect_le {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    (hcount : (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1) :
    ∑ Q ∈ Erdos99.rhombi (core A), Erdos99.rhombusDefect Q ≤ 10240 * Metric.diam (A : Set R2d) := by
  have hO := hA.isMinimalOptimum.isOptimal
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := fun p hp q hq hpq => hO.2.1.1 p hp q hq hpq
  have h1 := sum_area_sub_le hA hcount
  have h2 : ∑ Q ∈ Erdos99.rhombi (core A), Erdos99.rhombusDefect Q ≤
      ∑ Q ∈ Erdos99.rhombi (core A), 1024 * (rhombusArea Q - Real.sqrt 3 / 2) := by
    refine Finset.sum_le_sum fun Q hQ => ?_
    obtain ⟨a, u, w, rfl, hu, hw, hi⟩ := Erdos99.rhombus_rep (core_sep hsep)
      (not_hasUnitTriangle_of_subset hA.isMinimalOptimum.triangleFree (core_subset A)) hQ
    rw [rhombusArea_eq]
    exact Erdos99.rhombusDefect_le hu hw hi
  rw [← Finset.mul_sum] at h2
  linarith
theorem track_clustering_core {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    (hcount : (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1)
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    ∃ Disc ⊆ Erdos99.tracks (core A), ∃ Cs : Finset ℂ, (∀ c ∈ Cs, ‖c‖ = 1) ∧
      (Disc.card : ℝ) * (ε * L) ≤ 40960 * Metric.diam (A : Set R2d) ∧
      (Cs.card : ℝ) * L ≤ 2 * (Erdos99.tracks (core A)).card ∧
      ∀ T ∈ Erdos99.tracks (core A), T ∉ Disc → L ≤ Erdos99.trackLength (core A) T →
        ∃ c ∈ Cs, ‖Erdos99.tdir T - c‖ ≤ 2 * ε := by
  have hO := hA.isMinimalOptimum.isOptimal
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := fun p hp q hq hpq => hO.2.1.1 p hp q hq hpq
  obtain ⟨Disc, h1, Cs, h2, h3, h4, h5⟩ := Erdos99.track_clustering (core_sep hsep)
    (not_hasUnitTriangle_of_subset hA.isMinimalOptimum.triangleFree (core_subset A)) hε hL
    (sum_defect_le hA hcount)
  exact ⟨Disc, h1, Cs, h2, by linarith, h4, h5⟩
end E99Hoop.SecOne
end

section -- E99Hoop.Slim.W4.PosHS
namespace E99Hoop.Slim.W4.H
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part)
open E99Hoop.Slim.S02.Lev
set_option maxRecDepth 100000 in
theorem p419_andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := LPack.and_iff
variable {n : ℕ}
set_option maxRecDepth 100000 in
theorem xOKN_eq (R R1 R2 R3 I1 I2 I3 : ℕ) : xOKN (cmD n) R R1 R2 R3 I1 I2 I3 = xOKN (cmOf n) R R1 R2 R3 I1 I2 I3 := by
  have h : okN (cmD n) = okN (cmOf n) := by funext x; unfold okN; rw [cm_tp]
  unfold xOKN ok4N ok2N
  rw [h]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem xOKD_lt {R R1 R2 R3 I1 I2 I3 : ℕ} {c0 : ℤ} {a0 a1 a2 a3 b1 b2 b3 : ℕ → ℕ → ℤ}
    (hR : Ge n R (32312 * 64) (fun j y => 32312 * a0 j y + c0) (-(32312 * 8388608) + 1374389534720) (32312 * 8388608 + 3023656976384))
    (h1 : Ge n R1 4 a1 (-8388608) 8388608) (h2 : Ge n R2 16 a2 (-8388608) 8388608) (h3 : Ge n R3 1 a3 (-8388608) 8388608)
    (k1 : Ge n I1 4 b1 (-8388608) 8388608) (k2 : Ge n I2 16 b2 (-8388608) 8388608) (k3 : Ge n I3 1 b3 (-8388608) 8388608)
    (ok : xOKN (cmOf n) R R1 R2 R3 I1 I2 I3 = true) {j y : ℕ} (hj : j < n) (hy : y < 24) {x : ℕ} (hx : x < 24) :
    c0 + 32312 * a0 j y + (ctv x * a1 j y + ctv (2 * x) * a2 j y + ctv (3 * x) * a3 j y) - (snv x * b1 j y + snv (2 * x) * b2 j y + snv (3 * x) * b3 j y) < 2 ^ 41 := by
  simp only [xOKN, p419_andB_iff] at ok
  obtain ⟨o0, o6, o1, o2, o3, o4, o5⟩ := ok
  have f0 := ok2N_lt (hR.add (h2.mul 32312)) ((h1.mul 32312).add (h3.mul 32312)) (by norm_num) o0 j hj y hy
  have f6 := ok2N_lt (hR.sub (h2.mul 32312) (by norm_num)) ((k1.mul 32312).sub (k3.mul 32312) (by norm_num)) (by norm_num) o6 j hj y hy
  have f1 := ok4N_lt (hR.add (h2.mul 27983)) ((h1.mul 31211).add (h3.mul 22848)) (k2.mul 16156) ((k1.mul 8363).add (k3.mul 22848)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o1 j hj y hy
  have f2 := ok4N_lt (hR.add (h2.mul 16156)) (h1.mul 27983) (k2.mul 27983) ((k1.mul 16156).add (k3.mul 32312)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) o2 j hj y hy
  have f3 := ok4N_lt hR ((h1.mul 22848).sub (h3.mul 22848) (by norm_num)) (k2.mul 32312) ((k1.mul 22848).add (k3.mul 22848)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o3 j hj y hy
  have f4 := ok4N_lt (hR.sub (h2.mul 16156) (by norm_num)) ((h1.mul 16156).sub (h3.mul 32312) (by norm_num)) (k2.mul 27983) (k1.mul 27983) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) o4 j hj y hy
  have f5 := ok4N_lt (hR.sub (h2.mul 27983) (by norm_num)) ((h1.mul 8363).sub (h3.mul 22848) (by norm_num)) (k2.mul 16156) ((k1.mul 31211).sub (k3.mul 22848) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) o5 j hj y hy
  simp only [Nat.cast_ofNat] at f0 f6 f1 f2 f3 f4 f5
  interval_cases x <;> norm_num [ctv, snv] <;> linarith [f0.1, f0.2, f6.1, f6.2, f1.1.1, f1.1.2, f1.2.1, f1.2.2, f2.1.1, f2.1.2, f2.2.1, f2.2.2, f3.1.1, f3.1.2, f3.2.1, f3.2.2,
    f4.1.1, f4.1.2, f4.2.1, f4.2.2, f5.1.1, f5.1.2, f5.2.1, f5.2.2]
section Test
variable {gs : List (List PairCert.Wave)} {Z a θ : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ} {z : ℕ → ℕ → ℕ → ℤ × ℤ}
set_option maxRecDepth 100000 in
theorem rD_Ge (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) {im : Bool} {p st g : ℕ} (hg : 1 ≤ g) (hl : (gs.getD p []).length ≤ 8) (hs : st + (gs.getD p []).length ≤ 15)
    (hq : ∀ w ∈ gs.getD p [], w.q < 4)
    (hy : ∀ y < 24, sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) ≤ 262143) :
    Ge n (rD (cmD n) gs Z im p st g) g (fun j y => (rvN d (tNG im (gs.getD p []) st) j y + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608 := by
  have hT : (tNG im (gs.getD p []) st).length ≤ 16 := by rw [tNG_len]; omega
  have hm := tNG_mem im (gs.getD p []) st
  have hk : ∀ t ∈ tNG im (gs.getD p []) st, t.k < 30 := fun t ht => by have := (hm t ht).1; omega
  have hqt : ∀ t ∈ tNG im (gs.getD p []) st, t.q < 4 := fun t ht => by obtain ⟨w, hw, e⟩ := (hm t ht).2; rw [e]; exact hq w hw
  have hdb : ∀ k < 30, ∀ j < n, |d k j| ≤ 2 ^ 22 := fun k hk j hj => by
    have h1 := hu0 (32 * j + k) (by omega)
    have h2 := hu1 (32 * j + k) (by omega)
    rw [hd k hk j hj] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hr : ∀ j < n, ∀ y < 24, |rvN d (tNG im (gs.getD p []) st) j y| ≤ 2 ^ 40 := fun j hj y hy' => by
    have h1 := list_abs (M := 2 ^ 22) (fun t : Tn => d t.k j) (fun t : Tn => (fN t y).z) (tNG im (gs.getD p []) st) (fun t ht => hdb _ (hk t ht) j hj) (by norm_num)
    rw [tNG_abs] at h1
    have h2 : ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) : ℕ) : ℤ) ≤ 262143 := by exact_mod_cast hy y hy'
    calc _ ≤ _ := h1
      _ ≤ 2 ^ 22 * 262143 := by linarith
      _ ≤ 2 ^ 40 := by norm_num
  have e : rD (cmD n) gs Z im p st g = cutD (cmD n) g (rowN (cmD n) Z (tNG im (gs.getD p []) st)) := by rw [rD, nthL_eq]
  refine ⟨?_, fun j hj y hy' => ?_⟩
  · rw [e, cutD_val hn hg hr (rowD_val hn hZ hu0 hu1 hd hT hk hqt)]
  · have h1 := abs_le.1 (hr j hj y hy')
    norm_num at h1 ⊢
    omega
set_option maxRecDepth 100000 in
theorem cut_mulD (r c : ℤ) : r * c ≤ 2 ^ 17 * (((r + 2 ^ 16) / 2 ^ 17) * c) + 2 ^ 16 * |c| := by
  have h1 : -2 ^ 16 ≤ r - 2 ^ 17 * ((r + 2 ^ 16) / 2 ^ 17) ∧ r - 2 ^ 17 * ((r + 2 ^ 16) / 2 ^ 17) ≤ 2 ^ 16 := by norm_num; omega
  have h2 : (r - 2 ^ 17 * ((r + 2 ^ 16) / 2 ^ 17)) * c ≤ 2 ^ 16 * |c| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 h1) (abs_nonneg _))
  nlinarith
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem posD_sound (hn : 0 < n) (hg : rowsN gs = true) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22)
    (hz : ∀ p < 5, ∀ i < waveNum gs p, ∀ j < n, d (2 * (slot0 gs p + i)) j = (z p i j).1 ∧ d (2 * (slot0 gs p + i) + 1) j = (z p i j).2)
    (h : posD n gs Z a θ = true) :
    ∀ x y j : ℕ, x < 24 → y < 24 → j < n → Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j + 32312 * a ≤ θ := by
  intro x y j hx hy hj
  obtain ⟨g0, g1, g2, g3, hgs, h15, hrow⟩ := rowsN_iff hg
  have s0 : slot0 gs 0 = 0 := by simp [slot0]
  have s1 : slot0 gs 1 = g0.length := by simp [slot0, hgs]
  have s2 : slot0 gs 2 = g0.length + g1.length := by simp [slot0, hgs]
  have s3 : slot0 gs 3 = g0.length + g1.length + g2.length := by simp [slot0, hgs, add_assoc]
  have d0 : gs.getD 0 [] = g0 := by rw [hgs]; rfl
  have d1 : gs.getD 1 [] = g1 := by rw [hgs]; rfl
  have d2 : gs.getD 2 [] = g2 := by rw [hgs]; rfl
  have d3 : gs.getD 3 [] = g3 := by rw [hgs]; rfl
  have d4 : waveNum gs 4 = 0 := by rw [hgs]; rfl
  have t1 : lenL (nthL List.nil gs 0) = g0.length := by rw [lenL_len, nthL_eq, d0]
  have t2 : Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)) = g0.length + g1.length := by rw [t1, lenL_len, nthL_eq, d1]; rfl
  have t3 : Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)) = g0.length + g1.length + g2.length := by
    rw [t2, lenL_len, nthL_eq, d2]; rfl
  have h' : andB (andB (Nat.ble 1374389534720 (c0D a θ)) (Nat.ble (c0D a θ) 3023656976384))
      (xOKN (cmD n) (Nat.add (Nat.mul 32312 (rD (cmD n) gs Z false 0 0 64)) (Nat.mul (c0D a θ) (cmD n).on)) (rD (cmD n) gs Z false 1 g0.length 4)
        (rD (cmD n) gs Z false 2 (g0.length + g1.length) 16) (rD (cmD n) gs Z false 3 (g0.length + g1.length + g2.length) 1)
        (rD (cmD n) gs Z true 1 g0.length 4) (rD (cmD n) gs Z true 2 (g0.length + g1.length) 16) (rD (cmD n) gs Z true 3 (g0.length + g1.length + g2.length) 1)) = true := by
    rw [← t3, ← t2, ← t1]; exact h
  rw [xOKN_eq] at h'
  obtain ⟨hc, hx'⟩ := p419_andB_iff.1 h'
  obtain ⟨hc1, hc2⟩ := p419_andB_iff.1 hc
  have hc1 := Nat.le_of_ble_eq_true hc1
  have hc2 := Nat.le_of_ble_eq_true hc2
  have hK : (2 : ℤ) ^ 17 * (c0D a θ : ℕ) ≥ 288230386750259200 + 32312 * a - θ - 131071 := by
    have e : c0D a θ = (288230386750259200 + 32312 * a - θ) / 131072 := by
      show Nat.shiftRight (Nat.sub (Nat.add 288230386750259200 (Nat.mul 32312 a)) θ) 17 = _
      rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]; rfl
    rw [e] at hc1 ⊢
    push_cast
    omega
  obtain ⟨w0, q0, y0⟩ := hrow 0 (by norm_num)
  obtain ⟨w1, q1, y1⟩ := hrow 1 (by norm_num)
  obtain ⟨w2, q2, y2⟩ := hrow 2 (by norm_num)
  obtain ⟨w3, q3, y3⟩ := hrow 3 (by norm_num)
  have l0 : (gs.getD 0 []).length = g0.length := by rw [d0]
  have l1 : (gs.getD 1 []).length = g1.length := by rw [d1]
  have l2 : (gs.getD 2 []).length = g2.length := by rw [d2]
  have l3 : (gs.getD 3 []).length = g3.length := by rw [d3]
  have R0 := rD_Ge (Z := Z) (im := false) (p := 0) (st := 0) (g := 64) hn hZ hu0 hu1 hd (by norm_num) w0 (by omega) q0 y0
  have R1 := rD_Ge (Z := Z) (im := false) (p := 1) (st := g0.length) (g := 4) hn hZ hu0 hu1 hd (by norm_num) w1 (by omega) q1 y1
  have R2 := rD_Ge (Z := Z) (im := false) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hu0 hu1 hd (by norm_num) w2 (by omega) q2 y2
  have R3 := rD_Ge (Z := Z) (im := false) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hu0 hu1 hd (by norm_num) w3 (by omega) q3 y3
  have I1 := rD_Ge (Z := Z) (im := true) (p := 1) (st := g0.length) (g := 4) hn hZ hu0 hu1 hd (by norm_num) w1 (by omega) q1 y1
  have I2 := rD_Ge (Z := Z) (im := true) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hu0 hu1 hd (by norm_num) w2 (by omega) q2 y2
  have I3 := rD_Ge (Z := Z) (im := true) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hu0 hu1 hd (by norm_num) w3 (by omega) q3 y3
  have hon : Ge n (Nat.mul (c0D a θ) (cmD n).on) 0 (fun _ _ => (c0D a θ : ℤ)) (c0D a θ) (c0D a θ) := by
    refine ⟨?_, fun _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩
    have e : (cmD n).on = rep 42 24 * rep 1024 n := by
      show Nat.mul (repS 42 24) (repR n n) = _
      rw [repS_eq, repR_eq]; rfl
    rw [pn_const, Nat.mul_eq, Nat.cast_mul, e, Nat.cast_mul]; ring
  have hR := ((R0.mul 32312).add hon).mono (G' := 32312 * 64) (w' := fun j y => 32312 * ((rvN d (tNG false (gs.getD 0 []) 0) j y + 2 ^ 16) / 2 ^ 17) + (c0D a θ : ℤ))
    (lo' := -(32312 * 8388608) + 1374389534720) (hi' := 32312 * 8388608 + 3023656976384) (by norm_num)
    (by have : (1374389534720 : ℤ) ≤ (c0D a θ : ℕ) := by exact_mod_cast hc1
        norm_num; linarith)
    (by have : ((c0D a θ : ℕ) : ℤ) ≤ 3023656976384 := by exact_mod_cast hc2
        norm_num; linarith) (fun _ _ _ _ => by norm_num)
  have fin := xOKD_lt hR (R1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (R2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (R3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (I2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) hx' hj hy hx
  have z0 := hz 0 (by norm_num)
  have z1 := hz 1 (by norm_num)
  have z2 := hz 2 (by norm_num)
  have z3 := hz 3 (by norm_num)
  rw [s0] at z0; rw [s1] at z1; rw [s2] at z2; rw [s3] at z3
  have V : Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j =
      rvN d (tNG false (gs.getD 0 []) 0) j y * ctv 0 +
      (rvN d (tNG false (gs.getD 1 []) g0.length) j y * ctv x + rvN d (tNG true (gs.getD 1 []) g0.length) j y * -snv x) +
      (rvN d (tNG false (gs.getD 2 []) (g0.length + g1.length)) j y * ctv (2 * x) + rvN d (tNG true (gs.getD 2 []) (g0.length + g1.length)) j y * -snv (2 * x)) +
      (rvN d (tNG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y * ctv (3 * x) +
        rvN d (tNG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y * -snv (3 * x)) := by
    rw [rvN_re z0 hj, rvN_re z1 hj, rvN_im z1 hj, rvN_re z2 hj, rvN_im z2 hj, rvN_re z3 hj, rvN_im z3 hj]
    have s00 : snv 0 = 0 := by decide
    have y4 : Yint gs (ctN 32312 24) (snN 32312 24) z 4 y j = (0, 0) := by simp only [Yint, d4, Finset.range_zero, Finset.sum_empty]
    rw [Vint, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, y4]
    simp only [ctN_eq, snN_eq, zero_mul, one_mul, s00]
    ring
  have c0' := cut_mulD (rvN d (tNG false (gs.getD 0 []) 0) j y) (ctv 0)
  have c1 := cut_mulD (rvN d (tNG false (gs.getD 1 []) g0.length) j y) (ctv x)
  have c2 := cut_mulD (rvN d (tNG true (gs.getD 1 []) g0.length) j y) (-snv x)
  have c3 := cut_mulD (rvN d (tNG false (gs.getD 2 []) (g0.length + g1.length)) j y) (ctv (2 * x))
  have c4 := cut_mulD (rvN d (tNG true (gs.getD 2 []) (g0.length + g1.length)) j y) (-snv (2 * x))
  have c5 := cut_mulD (rvN d (tNG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y) (ctv (3 * x))
  have c6 := cut_mulD (rvN d (tNG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y) (-snv (3 * x))
  have hs := scal_sum x hx
  rw [abs_neg] at c2 c4 c6
  have ct0 : ctv 0 = 32312 := by decide
  rw [V]
  rw [ct0] at c0' hs ⊢
  generalize (rvN d (tNG false (gs.getD 0 []) 0) j y + 2 ^ 16) / 2 ^ 17 = A0 at *
  generalize (rvN d (tNG false (gs.getD 1 []) g0.length) j y + 2 ^ 16) / 2 ^ 17 = A1 at *
  generalize (rvN d (tNG true (gs.getD 1 []) g0.length) j y + 2 ^ 16) / 2 ^ 17 = B1 at *
  generalize (rvN d (tNG false (gs.getD 2 []) (g0.length + g1.length)) j y + 2 ^ 16) / 2 ^ 17 = A2 at *
  generalize (rvN d (tNG true (gs.getD 2 []) (g0.length + g1.length)) j y + 2 ^ 16) / 2 ^ 17 = B2 at *
  generalize (rvN d (tNG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y + 2 ^ 16) / 2 ^ 17 = A3 at *
  generalize (rvN d (tNG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y + 2 ^ 16) / 2 ^ 17 = B3 at *
  have c0'' : (32312 : ℤ) = |32312| := by norm_num
  rw [← c0''] at hs
  norm_num at c0' c1 c2 c3 c4 c5 c6 fin hK ⊢
  linarith [hs, c0', c1, c2, c3, c4, c5, c6, fin, hK]
end Test
end E99Hoop.Slim.W4.H
end

section -- E99Hoop.Slim.S02.KFast
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
noncomputable section
def layM (J : Nat) : Lay :=
  ⟨⟨64, 32, 3 * 2 ^ (J - 3), 36, 24, 21, 26, 1024, 30, 7, 11⟩, ⟨128, 32, 3 * 2 ^ (J - 3), 60, 10, 61, 40, 1024, 62, 7, 11⟩, ⟨64, 32, 12, 54, 62, 46, 64, 64, 36⟩,
    J, 16, 3 * 2 ^ (J - 4), 5, 9, 0, 1, 0⟩
theorem esideM_le (J tt : ℕ) (C : StepConst) (D1 eT : ℝ) : Lev.ESide (layM J).P C D1 eT (29 / 100) tt 15 ≤ Lev.ESide (layL J).P C D1 eT (29 / 100) tt 15 := by
  have h : 40 * ((15 : ℕ) : ℝ) / 2 ^ 36 + 4 * (29 / 100) * (1 / 2 ^ 21 + 2560 / 2 ^ 30) ≤ 40 * ((15 : ℕ) : ℝ) / 2 ^ 30 + 4 * (29 / 100) * (1 / 2 ^ 28 + 2560 / 2 ^ 30) := by norm_num
  rw [Lev.ESide, Lev.ESide, show (layM J).P.nn = (layL J).P.nn from rfl, show fine (layM J).P 1 = fine (layL J).P 1 from rfl]
  generalize 2 * (3 / 128 * (2 * π / ((layL J).P.nn : ℝ)) ^ 4 * C.d4 (1 / 2)) = X
  generalize 2 * D1 * fine (layL J).P 1 = Y
  generalize 8 * (29 / 100) * eT / (tt : ℝ) = Z
  simp only [layL, layM]
  linarith
theorem levRoomM_of {J : ℕ} {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst}
    (h : Lev.LevRoom (groupsC s24 T) (layL J).P C (233 / 100) (29 / 100) lpL 324) : Lev.LevRoom (groupsC s24 T) (layM J).P C (233 / 100) (29 / 100) lpL 324 where
  pack := ⟨h.pack.sx, h.pack.kR_lo, h.pack.kR_hi, h.pack.Dc_le, h.pack.m1_lo, h.pack.m1_hi, h.pack.dvd, h.pack.bw⟩
  trans := ⟨h.trans.H_pos, h.trans.H_even, h.trans.H_dvd, h.trans.ld, h.trans.tt_pos, h.trans.tt_hi, h.trans.room, h.trans.F_lo, h.trans.ext⟩
  tab := ⟨h.tab.F_even, h.tab.F_lo, h.tab.m2⟩
  θ_le := h.θ_le
  ch := h.ch
  ff_hi := h.ff_hi
  tt_lo := h.tt_lo
  err := by
    obtain ⟨eT, a, b, c, d⟩ := h.err
    refine ⟨eT, a, b, c, le_trans ?_ d⟩
    rw [len_groupsC, hT]
    linarith [esideM_le J lpL.tt C (233 / 100) eT]
  cut := h.cut
theorem levRoom_RM {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s24 W15b198.tableR) (layM J).P constR15N24 (233 / 100) (29 / 100) lpL 324 :=
  levRoomM_of (by decide +kernel) (levRoom_R hJ)
theorem levRoom_AM {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) : Lev.LevRoom (groupsC s24 W15b198.tableA) (layM J).P constA15N24 (233 / 100) (29 / 100) lpL 324 :=
  levRoomM_of (by decide +kernel) (levRoom_A hJ)
end
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.S08.LevEnd
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S08.LevEnd
open E99Hoop.Slim.S02.Lev (TabL LevRoom PanStmt2 panOK LP)
noncomputable section
theorem stepU_groups (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) (t : ℝ) (y : R2d) :
    stepU (S02.Kn.groupsC s T).flatten t y = stepU ((T.map IntWave.toCoef).map (chg s)) t y :=
  S02.KBnd.sum_gC s hT (fun w : WaveCoef => (w.W (e t) * w.E y).re) fun w => by
    rw [WaveCoef.W_conjNeg, WaveCoef.E_conjNeg, ← map_mul, Complex.conj_re]
theorem holds_groups (s : List ℤ) {T : List IntWave} (hT : GroupPerm T) (p : Pan) (N : ℕ) (h : p.Holds (S02.Kn.groupsC s T).flatten N) :
    p.Holds ((T.map IntWave.toCoef).map (chg s)) N := by
  have hG : Gs (S02.Kn.groupsC s T).flatten = Gs ((T.map IntWave.toCoef).map (chg s)) := by
    funext O R u v
    simp only [Gs, sideVal, stepU_groups s hT]
  have hL : fL (S02.Kn.groupsC s T).flatten = fL ((T.map IntWave.toCoef).map (chg s)) := by
    funext O α t x y
    simp only [fL, hG]
  unfold Pan.Holds LevelTests TestsAt testVal fI at h ⊢
  rwa [hL] at h
def HoldL (s : List ℤ) (N : ℕ) (T : List IntWave) (ps : List Pan) : Prop := ∀ p ∈ ps, p.Holds ((T.map IntWave.toCoef).map (chg s)) N
theorem HoldL.nil {s : List ℤ} {N : ℕ} {T : List IntWave} : HoldL s N T [] := fun _ h => absurd h List.not_mem_nil
theorem HoldL.append {s : List ℤ} {N : ℕ} {T : List IntWave} {a b : List Pan} (ha : HoldL s N T a) (hb : HoldL s N T b) : HoldL s N T (a ++ b) :=
  fun p hp => (List.mem_append.1 hp).elim (ha p) (hb p)
theorem HoldL.sub {s : List ℤ} {N : ℕ} {T : List IntWave} {a b : List Pan} (ha : HoldL s N T a) (hb : ∀ p ∈ b, p ∈ a) : HoldL s N T b :=
  fun p hp => ha p (hb p hp)
theorem holdL_of_panOK (pan2 : PanStmt2) {s : List ℤ} {T : List IntWave} (hp : GroupPerm T) {P : Par} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {l : LP}
    (hT : TabL (S02.Kn.groupsC s T) P G circ gs) (hR : LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) {N : ℕ} (hN : 2 * l.H = N) {ps : List Pan}
    (hn : ∀ p ∈ ps, p.n = P.n) (h : panOK P l G circ ps = true) : HoldL s N T ps := fun p hq => by
  subst hN
  exact holds_groups s hp p _ (pan2 _ P G circ C D1 gs l ps hT hR h p hq (hn p hq))
theorem holdL_R (pan2 : PanStmt2) {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) {G : Glob} {circ : Circ}
    (hT : TabL (S02.Kn.groupsC s24 W15b198.tableR) (S02.Kn.layL J).P G circ (29 / 100)) {ps : List Pan} (hn : ∀ p ∈ ps, p.n = (S02.Kn.layL J).P.n)
    (h : panOK (S02.Kn.layL J).P S02.Kn.lpL G circ ps = true) : HoldL s24 24 W15b198.tableR ps :=
  holdL_of_panOK pan2 S02.KBnd.perm_R hT (S02.Kn.levRoom_R hJ) rfl hn h
theorem holdL_A (pan2 : PanStmt2) {J : ℕ} (hJ : J = 4 ∨ J = 5 ∨ J = 6) {G : Glob} {circ : Circ}
    (hT : TabL (S02.Kn.groupsC s24 W15b198.tableA) (S02.Kn.layL J).P G circ (29 / 100)) {ps : List Pan} (hn : ∀ p ∈ ps, p.n = (S02.Kn.layL J).P.n)
    (h : panOK (S02.Kn.layL J).P S02.Kn.lpL G circ ps = true) : HoldL s24 24 W15b198.tableA ps :=
  holdL_of_panOK pan2 S02.KBnd.perm_A hT (S02.Kn.levRoom_A hJ) rfl hn h
structure CertK (T : List IntWave) (K : LConst) (cn₁ cn₂ : KConst) (l₁ l₂ sw₁ sw₂ : List PanE) (w : ℕ) (Tr : LvT) (R : List Rec) : Prop where
  h₁ : HoldL s24 24 T (l₁.map PanE.p)
  h₂ : HoldL s32 32 T (l₂.map PanE.p)
  hw₁ : HoldL s24 24 T (sw₁.map PanE.p)
  hw₂ : HoldL s32 32 T (sw₂.map PanE.p)
  e₁ : errsB cn₁ l₁ = true
  e₂ : errsB cn₂ l₂ = true
  f₁ : errsB cn₁ sw₁ = true
  f₂ : errsB cn₂ sw₂ = true
  recs : R = l₁.map PanE.toRec ++ (l₂.map PanE.toRec ++ ((sw₁.map PanE.toRec ++ sw₂.map PanE.toRec).map Rec.swap))
  tip : tipRB K w R = true
  cov : covB K w R Tr 0 1048576 0 1572864 0 1572864 = true
theorem HoldL.of_map {s : List ℤ} {N : ℕ} {T : List IntWave} {l : List PanE} (h : HoldL s N T (l.map PanE.p)) :
    ∀ e ∈ l, e.p.Holds ((T.map IntWave.toCoef).map (chg s)) N := fun e he => h e.p (List.mem_map.2 ⟨e, he, rfl⟩)
theorem grid24_R : GridOK (W15b198.tableR.map IntWave.toCoef) s24 24 constR15N24 kR15N24 := ⟨le_of_eq s24_length, kb_s24_pos, deg_R15, norm_R15, four_R15N24, kR15N24_is⟩
theorem grid32_R : GridOK (W15b198.tableR.map IntWave.toCoef) s32 32 constR15N32 kR15N32 := ⟨le_of_eq s32_length, kb_s32_pos, deg_R15, norm_R15, four_R15N32, kR15N32_is⟩
theorem grid24_A : GridOK (W15b198.tableA.map IntWave.toCoef) s24 24 constA15N24 kA15N24 := ⟨le_of_eq s24_length, kb_s24_pos, deg_A15, norm_A15, four_A15N24, kA15N24_is⟩
theorem grid32_A : GridOK (W15b198.tableA.map IntWave.toCoef) s32 32 constA15N32 kA15N32 := ⟨le_of_eq s32_length, kb_s32_pos, deg_A15, norm_A15, four_A15N32, kA15N32_is⟩
theorem sorted_R {l₁ l₂ sw₁ sw₂ : List PanE} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertK W15b198.tableR lR15 kR15N24 kR15N32 l₁ l₂ sw₁ sw₂ w Tr R) :
    SortedCert W15b198.phiR :=
  sortedCert_of_panels lR15_is stepBounds_R15 good_R15 claimSymm_R15 grid24_R grid32_R c.h₁.of_map c.h₂.of_map c.hw₁.of_map c.hw₂.of_map c.e₁ c.e₂ c.f₁ c.f₂ c.recs c.tip c.cov
theorem sorted_A {l₁ l₂ sw₁ sw₂ : List PanE} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertK W15b198.tableA lA15 kA15N24 kA15N32 l₁ l₂ sw₁ sw₂ w Tr R) :
    SortedCert W15b198.phiA :=
  sortedCert_of_panels lA15_is stepBounds_A15 good_A15 claimSymm_A15 grid24_A grid32_A c.h₁.of_map c.h₂.of_map c.hw₁.of_map c.hw₂.of_map c.e₁ c.e₂ c.f₁ c.f₂ c.recs c.tip c.cov
theorem existsWave_of_certK {l₁ l₂ sw₁ sw₂ : List PanE} {w : ℕ} {Tr : LvT} {R : List Rec} (cR : CertK W15b198.tableR lR15 kR15N24 kR15N32 l₁ l₂ sw₁ sw₂ w Tr R)
    {m₁ m₂ tw₁ tw₂ : List PanE} {v : ℕ} {Ts : LvT} {S : List Rec} (cA : CertK W15b198.tableA lA15 kA15N24 kA15N32 m₁ m₂ tw₁ tw₂ v Ts S) : ExistsWave 0.198 :=
  W15b198.existsWave_of_sortedCert (sorted_R cR) (sorted_A cA)
structure ChunkOK (T : List IntWave) (cn : KConst) (c : List (List PanE)) : Prop where
  holds : ∀ lev ∈ c, HoldL s24 24 T (lev.map PanE.p)
  errs : errsB cn c.flatten = true
theorem levs_cons {T : List IntWave} {lev : List PanE} {c : List (List PanE)} (h : HoldL s24 24 T (lev.map PanE.p)) (hc : ∀ x ∈ c, HoldL s24 24 T (x.map PanE.p)) :
    ∀ x ∈ lev :: c, HoldL s24 24 T (x.map PanE.p) := List.forall_mem_cons.2 ⟨h, hc⟩
theorem levs_nil {T : List IntWave} : ∀ x ∈ ([] : List (List PanE)), HoldL s24 24 T (x.map PanE.p) := fun _ h => absurd h List.not_mem_nil
def pick : List Bool → List PanE → List PanE
  | true :: m, x :: l => x :: pick m l
  | false :: m, _ :: l => pick m l
  | _, _ => []
theorem pick_mem : ∀ (m : List Bool) (l : List PanE), ∀ e ∈ pick m l, e ∈ l
  | true :: m, x :: l, e, h => by
    rcases List.mem_cons.1 (show e ∈ x :: pick m l from h) with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pick_mem m l e h)
  | false :: m, _ :: l, e, h => List.mem_cons_of_mem _ (pick_mem m l e h)
  | [], _, _, h => absurd h List.not_mem_nil
  | true :: _, [], _, h => absurd h List.not_mem_nil
  | false :: _, [], _, h => absurd h List.not_mem_nil
theorem errsB_of {cn : KConst} : ∀ l : List PanE, (∀ e ∈ l, panErrB cn e.p e.n1 e.n3 e.m' = true) → errsB cn l = true
  | [], _ => rfl
  | a :: l, h => andB_iff.2 ⟨h a List.mem_cons_self, errsB_of l fun e he => h e (List.mem_cons_of_mem _ he)⟩
def recsC (L : List (List (List PanE))) (M : List Bool) : List Rec :=
  L.flatten.flatten.map PanE.toRec ++ (pick M L.flatten.flatten).map fun e : PanE => e.toRec.swap
structure CertC (T : List IntWave) (K : LConst) (cn : KConst) (L : List (List (List PanE))) (M : List Bool) (w : ℕ) (Tr : LvT) (R : List Rec) : Prop where
  chunks : ∀ c ∈ L, ChunkOK T cn c
  recs : R = recsC L M
  tip : tipRB K w R = true
  cov : covB K w R Tr 0 1048576 0 1572864 0 1572864 = true
theorem CertC.toK {T : List IntWave} {K : LConst} {cn : KConst} {L : List (List (List PanE))} {M : List Bool} {w : ℕ} {Tr : LvT} {R : List Rec} (h : CertC T K cn L M w Tr R)
    (cn₂ : KConst) : CertK T K cn cn₂ L.flatten.flatten [] (pick M L.flatten.flatten) [] w Tr R := by
  have a : ∀ e ∈ L.flatten.flatten, e.p.Holds ((T.map IntWave.toCoef).map (chg s24)) 24 ∧ panErrB cn e.p e.n1 e.n3 e.m' = true := fun e he => by
    obtain ⟨lev, hl, he⟩ := List.mem_flatten.1 he
    obtain ⟨c, hc, hl⟩ := List.mem_flatten.1 hl
    exact ⟨((h.chunks c hc).holds lev hl).of_map e he, errsB_ok (h.chunks c hc).errs e (List.mem_flatten.2 ⟨lev, hl, he⟩)⟩
  have b := fun e he => a e (pick_mem M _ e he)
  refine ⟨fun p hp => ?_, HoldL.nil, fun p hp => ?_, HoldL.nil, errsB_of _ fun e he => (a e he).2, rfl, errsB_of _ fun e he => (b e he).2, rfl, ?_, h.tip, h.cov⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact (a e he).1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact (b e he).1
  · rw [h.recs, recsC, List.map_nil, List.append_nil, List.nil_append, List.map_map]
    rfl
theorem existsWave_of_chunks {L : List (List (List PanE))} {M : List Bool} {w : ℕ} {Tr : LvT} {R : List Rec} (cR : CertC W15b198.tableR lR15 kR15N24 L M w Tr R)
    {L' : List (List (List PanE))} {M' : List Bool} {w' : ℕ} {Tr' : LvT} {R' : List Rec} (cA : CertC W15b198.tableA lA15 kA15N24 L' M' w' Tr' R') : ExistsWave 0.198 :=
  existsWave_of_certK (cR.toK _) (cA.toK _)
end
end E99Hoop.Slim.S08.LevEnd
end

section -- E99Hoop.Slim.S02.KTip
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05
noncomputable section
def layG (J : Nat) : Lay :=
  ⟨⟨96, 32, 3 * 2 ^ (J - 3), 56, 36, 33, 44, 1024, 46, 9, 40⟩, ⟨192, 32, 3 * 2 ^ (J - 3), 96, 10, 89, 62, 1024, 90, 9, 40⟩, ⟨96, 32, 48, 88, 98, 75, 93, 96, 56⟩,
    J, 16, 3 * 2 ^ (J - 4), 8, 12, 1, 2, 0⟩
def layH (J : Nat) : Lay :=
  ⟨⟨102, 32, 3 * 2 ^ (J - 3), 61, 37, 34, 44, 1024, 49, 9, 40⟩, ⟨192, 32, 3 * 2 ^ (J - 3), 96, 10, 89, 67, 1024, 90, 9, 40⟩, ⟨96, 32, 48, 88, 98, 75, 93, 102, 61⟩,
    J, 16, 3 * 2 ^ (J - 4), 8, 12, 1, 2, 0⟩
def lpG9 : Lev.LP :=
  { H := 12, ld := 5, m1 := 19, bw := 34, kR := 18446744073709551616, Wm := 6400, tt := 30800160, e1 := 2304420116, er := 515396075520, ext := 40, m2 := 43 }
def lpH9s : Lev.LP :=
  { H := 16, ld := 5, m1 := 20, bw := 33, kR := 18446744073709551616, Wm := 6400, tt := 326828970, e1 := 2085197088, er := 1030792151040, ext := 40, m2 := 46 }
namespace Tip
theorem trigG : Lev.TrigN 30800160 24 (Lev.ctN 30800160 24) (Lev.snN 30800160 24) (24 / 10000) :=
  Lev.trigN_of (e := 3507603929594167003688843598519079231404556183) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
theorem trigH : Lev.TrigN 326828970 32 (Lev.ctN 326828970 32) (Lev.snN 326828970 32) (36 / 1000) :=
  Lev.trigN_of (e := 52614058943912505055332653977786188540277138907) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
theorem levRoom_of {s : List ℤ} {T : List IntWave} (hT : (groupsI T).flatten.length = 15) {C : StepConst} (hC : ChBounds (groupsC s T).flatten C (233 / 100)) {P : Par} {l : Lev.LP}
    (h : RoomF l P) (hff : P.ff ≤ 42) (htt : 1024 ≤ l.tt) {eT E : ℝ} (h0 : 0 ≤ eT) (h1 : eT < 1)
    (ht : Lev.TrigN l.tt (2 * l.H) (Lev.ctN l.tt (2 * l.H)) (Lev.snN l.tt (2 * l.H)) eT) (hE : Lev.ESide P C (233 / 100) eT (29 / 100) l.tt 15 ≤ E)
    (he : 2 ^ 60 * (5 / 3 * E) + 3 ≤ (l.e1 : ℝ)) (hr : (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (P.sx - l.m1)) ≤ l.er) :
    Lev.LevRoom (groupsC s T) P C (233 / 100) (29 / 100) l 324 where
  pack := by
    obtain ⟨⟨⟨a, b, c, d⟩, e, f, g, i⟩, -⟩ := h
    exact ⟨a, b, c, d, e, f, g, i⟩
  trans := by
    obtain ⟨-, ⟨⟨a, b, c, d⟩, e, f, g, i, j⟩, -⟩ := h
    exact ⟨a, b, c, d, e, f, g, i, j⟩
  tab := by
    obtain ⟨-, -, ⟨a, b, c⟩, -⟩ := h
    exact ⟨a, b, c⟩
  θ_le := h.2.2.2
  ch := hC
  ff_hi := hff
  tt_lo := htt
  err := by
    refine ⟨eT, h0, h1, ht, ?_⟩
    rw [lenF_groupsC, hT]
    exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by norm_num)) (by positivity)) 3) he
  cut := by
    rw [lenF_groupsC, hT]
    exact hr
theorem interp {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) : 2 * (3 / 128 * (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) ≤ 2 * (3 / 128 * ((1022657 / 10 ^ 9) ^ 4 * 13103)) := by
  have h5 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) q9 4
  have h6 := (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4)).trans (mul_le_mul_of_nonneg_right h5 (by norm_num))
  rw [mul_assoc (3 / 128 : ℝ)]
  linarith
theorem esideG (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) : Lev.ESide (layG J).P C (233 / 100) (24 / 10000) (29 / 100) 30800160 15 ≤ 11992595 / 10 ^ 16 := by
  have h4 := Real.pi_lt_d4
  norm_num at h4
  have h := interp hd
  have e : Lev.ESide (layG J).P C (233 / 100) (24 / 10000) (29 / 100) 30800160 15 =
      40 * 15 / 2 ^ 56 + 40 * (29 / 100) / 2 ^ 36 + 4 * (29 / 100) * (1 / 2 ^ 33 + 2560 / 2 ^ 46) + 3 / 4 * 15 / 2 ^ 44 + 8 * (29 / 100) * (24 / 10000) / 30800160 +
        2 * (3 / 128 * (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) + 2 * (233 / 100) * (π / 6 * (1 / 2 ^ 60)) := by
    have hn : (((layG J).P.nn : ℕ) : ℝ) = ((12 * 2 ^ 9 : ℕ) : ℝ) := rfl
    rw [Lev.ESide, hn, fine]
    simp only [layG, Nat.cast_one, Nat.cast_ofNat]
  rw [e]
  generalize 2 * (3 / 128 * (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) = X at h ⊢
  norm_num at h ⊢
  linarith
theorem esideH (J : ℕ) {C : StepConst} (hd : C.d4 (1 / 2) ≤ 13103) : Lev.ESide (layH J).P C (233 / 100) (36 / 1000) (29 / 100) 326828970 15 ≤ 10851721 / 10 ^ 16 := by
  have h4 := Real.pi_lt_d4
  norm_num at h4
  have h := interp hd
  have e : Lev.ESide (layH J).P C (233 / 100) (36 / 1000) (29 / 100) 326828970 15 =
      40 * 15 / 2 ^ 61 + 40 * (29 / 100) / 2 ^ 37 + 4 * (29 / 100) * (1 / 2 ^ 34 + 2560 / 2 ^ 49) + 3 / 4 * 15 / 2 ^ 44 + 8 * (29 / 100) * (36 / 1000) / 326828970 +
        2 * (3 / 128 * (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) + 2 * (233 / 100) * (π / 6 * (1 / 2 ^ 60)) := by
    have hn : (((layH J).P.nn : ℕ) : ℝ) = ((12 * 2 ^ 9 : ℕ) : ℝ) := rfl
    rw [Lev.ESide, hn, fine]
    simp only [layH, Nat.cast_one, Nat.cast_ofNat]
  rw [e]
  generalize 2 * (3 / 128 * (2 * π / ((12 * 2 ^ 9 : ℕ) : ℝ)) ^ 4 * C.d4 (1 / 2)) = X at h ⊢
  norm_num at h ⊢
  linarith
theorem roomG {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8 ∨ J = 9) : RoomF lpG9 (layG J).P := by rcases hJ with rfl | rfl | rfl | rfl <;> decide +kernel
theorem roomH {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8 ∨ J = 9) : RoomF lpH9s (layH J).P := by rcases hJ with rfl | rfl | rfl | rfl <;> decide +kernel
end Tip
theorem levRoom_RG {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8 ∨ J = 9) : Lev.LevRoom (groupsC s24 W15b198.tableR) (layG J).P constR15N24 (233 / 100) (29 / 100) lpG9 324 :=
  Tip.levRoom_of (by decide +kernel) ch_R (Tip.roomG hJ) (show 40 ≤ 42 by norm_num) (show 1024 ≤ 30800160 by norm_num) (by norm_num) (by norm_num) Tip.trigG (Tip.esideG J d4_FR)
    (by
      show (2 : ℝ) ^ 60 * (5 / 3 * (11992595 / 10 ^ 16)) + 3 ≤ ((2304420116 : ℕ) : ℝ)
      norm_num)
    (by
      show (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (44 - 19)) ≤ ((515396075520 : ℕ) : ℝ)
      norm_num)
theorem levRoom32_AH {J : ℕ} (hJ : J = 6 ∨ J = 7 ∨ J = 8 ∨ J = 9) : Lev.LevRoom (groupsC s32 W15b198.tableA) (layH J).P constA15N32 (233 / 100) (29 / 100) lpH9s 324 :=
  Tip.levRoom_of (by decide +kernel) ch32_A (Tip.roomH hJ) (show 40 ≤ 42 by norm_num) (show 1024 ≤ 326828970 by norm_num) (by norm_num) (by norm_num) Tip.trigH (Tip.esideH J d4_A32)
    (by
      show (2 : ℝ) ^ 60 * (5 / 3 * (10851721 / 10 ^ 16)) + 3 ≤ ((2085197088 : ℕ) : ℝ)
      norm_num)
    (by
      show (2 : ℝ) ^ 60 * (((15 : ℕ) : ℝ) / 2 ^ (44 - 20)) ≤ ((1030792151040 : ℕ) : ℝ)
      norm_num)
end
end E99Hoop.Slim.S02.Kn
end

section -- E99Hoop.Slim.W3.RayN
open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.W3.N
noncomputable section
def D : ℕ := 1208925819614629174706176
def Up (q : ℚ) (n : ℕ) : Prop := 0 ≤ q ∧ q * (D : ℚ) ≤ (n : ℚ)
theorem D0 : (0 : ℚ) < (D : ℚ) := by norm_num [D]
def mu (a b : ℕ) : ℕ := a * b / D + 1
def dv (n l : ℕ) : ℕ := n / l + 1
def fr (k l n : ℕ) : ℕ := k * n / l + 1
theorem div_up (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℚ) / (b : ℚ) ≤ ((a / b + 1 : ℕ) : ℚ) := by
  have h : a < (a / b + 1) * b := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  exact_mod_cast h.le
theorem Up.add {p q : ℚ} {a b : ℕ} (h : Up p a) (k : Up q b) : Up (p + q) (a + b) := by
  refine ⟨add_nonneg h.1 k.1, ?_⟩
  rw [add_mul, Nat.cast_add]
  exact add_le_add h.2 k.2
theorem Up.mul {p q : ℚ} {a b : ℕ} (h : Up p a) (k : Up q b) : Up (p * q) (mu a b) := by
  refine ⟨mul_nonneg h.1 k.1, ?_⟩
  have h1 : p * (D : ℚ) * (q * (D : ℚ)) ≤ (a : ℚ) * (b : ℚ) := mul_le_mul h.2 k.2 (mul_nonneg k.1 D0.le) (Nat.cast_nonneg _)
  have h2 := div_up (a * b) (b := D) (by norm_num [D])
  refine le_trans ?_ h2
  rw [le_div_iff₀ D0, Nat.cast_mul]
  linarith
theorem Up.lit {k : ℕ} [k.AtLeastTwo] {q : ℚ} {n : ℕ} (h : Up q n) : Up ((OfNat.ofNat k : ℚ) * q) (OfNat.ofNat k * n) := by
  have hk : (0 : ℚ) ≤ (OfNat.ofNat k : ℚ) := (Nat.ofNat_pos (n := k)).le
  refine ⟨mul_nonneg hk h.1, ?_⟩
  rw [mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left h.2 hk
theorem Up.frac (k l : ℕ) (hl : 0 < l) {c q : ℚ} {n : ℕ} (hc : c = (k : ℚ) / (l : ℚ)) (h : Up q n) : Up (c * q) (fr k l n) := by
  have hl' : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl
  rw [hc]
  refine ⟨mul_nonneg (by positivity) h.1, le_trans ?_ (div_up (k * n) hl)⟩
  have h3 := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℚ) k)
  rw [Nat.cast_mul, le_div_iff₀ hl']
  calc (k : ℚ) / (l : ℚ) * q * (D : ℚ) * (l : ℚ) = (k : ℚ) * (q * (D : ℚ)) * ((l : ℚ) / (l : ℚ)) := by ring
    _ = (k : ℚ) * (q * (D : ℚ)) := by rw [div_self hl'.ne', mul_one]
    _ ≤ _ := h3
theorem Up.dv (l : ℕ) (hl : 0 < l) {c q : ℚ} {n : ℕ} (hc : c = (l : ℚ)) (h : Up q n) : Up (q / c) (dv n l) := by
  have hl' : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl
  rw [hc]
  refine ⟨div_nonneg h.1 hl'.le, le_trans ?_ (div_up n hl)⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h.2 hl'.le
theorem Up.mul1 {q : ℚ} {n : ℕ} (h : Up q n) : Up (q * 1) n := by rwa [mul_one]
theorem Up.p2 {q : ℚ} {n : ℕ} (h : Up q n) : Up (q ^ 2) (mu n n) := by rw [pow_two]; exact h.mul h
theorem Up.p3 {q : ℚ} {n : ℕ} (h : Up q n) : Up (q ^ 3) (mu (mu n n) n) := by rw [pow_succ]; exact h.p2.mul h
theorem Up.p5 {q : ℚ} {n : ℕ} (h : Up q n) : Up (q ^ 5) (mu (mu (mu n n) n) (mu n n)) := by rw [show q ^ 5 = q ^ 3 * q ^ 2 by ring]; exact h.p3.mul h.p2
theorem Up.zero : Up 0 0 := ⟨le_rfl, by norm_num⟩
theorem Up.one : Up 1 D := ⟨zero_le_one, by rw [one_mul]⟩
def Hf : ℕ := 604462909807314587353088
theorem Up.half : Up (1 / 2) Hf := ⟨by norm_num, by norm_num [D, Hf]⟩
theorem Up.p4 {q : ℚ} {n : ℕ} (h : Up q n) : Up (q ^ 4) (mu (mu n n) (mu n n)) := by rw [show q ^ 4 = q ^ 2 * q ^ 2 by ring]; exact h.p2.mul h.p2
theorem Up.mono {q : ℚ} {m n : ℕ} (h : Up q m) (k : m ≤ n) : Up q n := ⟨h.1, h.2.trans (by exact_mod_cast k)⟩
theorem Up.inv {q : ℚ} {m : ℕ} (hm : 0 < m) (h : (m : ℚ) ≤ q * (D : ℚ)) : Up q⁻¹ (D * D / m + 1) := by
  have h0 : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hq : 0 < q := (mul_pos_iff_of_pos_right D0).1 (h0.trans_le h)
  refine ⟨(inv_pos.2 hq).le, le_trans ?_ (div_up (D * D) hm)⟩
  rw [le_div_iff₀ h0, Nat.cast_mul]
  calc q⁻¹ * (D : ℚ) * (m : ℚ) ≤ q⁻¹ * (D : ℚ) * (q * (D : ℚ)) := mul_le_mul_of_nonneg_left h (mul_nonneg (inv_pos.2 hq).le D0.le)
    _ = (q⁻¹ * q) * ((D : ℚ) * (D : ℚ)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hq.ne', one_mul]
theorem g_mono_x {x x' y : ℚ} (hy : 0 ≤ y) (h : y ≤ x) (hx : x ≤ x') (h0 : 0 < x) :
    x + 5 / 12 * y + (x ^ 2 + y ^ 2) / (x + 5 / 12 * y) ≤ x' + 5 / 12 * y + (x' ^ 2 + y ^ 2) / (x' + 5 / 12 * y) := by
  obtain ⟨d, rfl⟩ : ∃ d, x' = x + d := ⟨x' - x, by ring⟩
  have hd : 0 ≤ d := by linarith
  have r0 : 0 < x + 5 / 12 * y := by positivity
  have r1 : 0 < x + d + 5 / 12 * y := by positivity
  rw [← sub_nonneg]
  have e : x + d + 5 / 12 * y + ((x + d) ^ 2 + y ^ 2) / (x + d + 5 / 12 * y) - (x + 5 / 12 * y + (x ^ 2 + y ^ 2) / (x + 5 / 12 * y)) =
      d * ((x + 5 / 12 * y) * (x + d + 5 / 12 * y) + (2 * x + d) * (x + 5 / 12 * y) - (x ^ 2 + y ^ 2)) / ((x + 5 / 12 * y) * (x + d + 5 / 12 * y)) := by
    field_simp
    ring
  rw [e]
  have h1 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy h 2
  refine div_nonneg (mul_nonneg hd ?_) (by positivity)
  nlinarith [mul_nonneg h0.le hy, mul_nonneg h0.le hd, mul_nonneg hy hd, sq_nonneg y]
theorem g_mono_y {x y y' : ℚ} (hy : 0 ≤ y) (h : y ≤ y') (hx : y' ≤ x) (h0 : 0 < x) :
    x + 5 / 12 * y + (x ^ 2 + y ^ 2) / (x + 5 / 12 * y) ≤ x + 5 / 12 * y' + (x ^ 2 + y' ^ 2) / (x + 5 / 12 * y') := by
  obtain ⟨d, rfl⟩ : ∃ d, y' = y + d := ⟨y' - y, by ring⟩
  have hd : 0 ≤ d := by linarith
  have r0 : 0 < x + 5 / 12 * y := by positivity
  have r1 : 0 < x + 5 / 12 * (y + d) := by positivity
  rw [← sub_nonneg]
  have e : x + 5 / 12 * (y + d) + (x ^ 2 + (y + d) ^ 2) / (x + 5 / 12 * (y + d)) - (x + 5 / 12 * y + (x ^ 2 + y ^ 2) / (x + 5 / 12 * y)) =
      d * (5 / 12 * ((x + 5 / 12 * y) * (x + 5 / 12 * (y + d))) + (2 * y + d) * (x + 5 / 12 * y) - 5 / 12 * (x ^ 2 + y ^ 2)) /
        ((x + 5 / 12 * y) * (x + 5 / 12 * (y + d))) := by
    field_simp
    ring
  rw [e]
  refine div_nonneg (mul_nonneg hd ?_) (by positivity)
  have h1 : y * y ≤ y * x := mul_le_mul_of_nonneg_left (by linarith) hy
  nlinarith [mul_nonneg h0.le hy, mul_nonneg h0.le hd, mul_nonneg hy hd, mul_nonneg hy hy]
theorem sq_mono {x y x' y' : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ x') (k : y ≤ y') : sq x y ≤ sq x' y' := by
  obtain ⟨a, ha⟩ : ∃ a, a = max x y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = min x y := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a, a = max x' y' := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b, b = min x' y' := ⟨_, rfl⟩
  have e : x ^ 2 + y ^ 2 = a ^ 2 + b ^ 2 := by
    rw [ha, hb]
    rcases le_total x y with t | t
    · rw [max_eq_right t, min_eq_left t, add_comm]
    · rw [max_eq_left t, min_eq_right t]
  have e' : x' ^ 2 + y' ^ 2 = a' ^ 2 + b' ^ 2 := by
    rw [ha', hb']
    rcases le_total x' y' with t | t
    · rw [max_eq_right t, min_eq_left t, add_comm]
    · rw [max_eq_left t, min_eq_right t]
  have b0 : 0 ≤ b := hb ▸ le_min hx hy
  have ba : b ≤ a := by rw [ha, hb]; exact min_le_max
  have ba' : b' ≤ a' := by rw [ha', hb']; exact min_le_max
  have aa : a ≤ a' := by rw [ha, ha']; exact max_le_max h k
  have bb : b ≤ b' := by rw [hb, hb']; exact min_le_min h k
  simp only [sq]
  rw [← ha, ← hb, ← ha', ← hb', e, e']
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rcases (b0.trans ba).eq_or_lt with h0 | h0
  · have hb0 : b = 0 := le_antisymm (ba.trans h0.symm.le) b0
    rw [← h0, hb0]
    have a0 : 0 ≤ a' := h0.le.trans aa
    have b1 : 0 ≤ b' := b0.trans bb
    norm_num
    positivity
  · exact (g_mono_x b0 ba aa h0).trans (g_mono_y b0 bb ba' (h0.trans_le aa))
def sqN (x y : ℕ) : ℕ :=
  letN (12 * Nat.max x y + 5 * Nat.min x y) fun r => (r + 144 * (x * x + y * y) / r + 1) / 24 + 1
theorem Up.sq {p q : ℚ} {a b : ℕ} (h : Up p a) (k : Up q b) : Up (sq p q) (sqN a b) := by
  have hp : 0 ≤ (a : ℚ) / D := div_nonneg (Nat.cast_nonneg _) D0.le
  have hq : 0 ≤ (b : ℚ) / D := div_nonneg (Nat.cast_nonneg _) D0.le
  have h1 := sq_mono h.1 k.1 ((le_div_iff₀ D0).2 h.2) ((le_div_iff₀ D0).2 k.2)
  have h0 : 0 ≤ W3.sq p q := by
    have m1 : 0 ≤ max p q := h.1.trans (le_max_left _ _)
    have m2 : 0 ≤ min p q := le_min h.1 k.1
    have m3 := h.1
    have m4 := k.1
    simp only [W3.sq]
    positivity
  refine ⟨h0, (mul_le_mul_of_nonneg_right h1 D0.le).trans ?_⟩
  rw [sqN, letN_eq]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 12 * Nat.max a b + 5 * Nat.min a b := ⟨_, rfl⟩
  rw [← hr]
  replace hr : r = 12 * max a b + 5 * min a b := hr
  have er : max ((a : ℚ) / D) ((b : ℚ) / D) + 5 / 12 * min ((a : ℚ) / D) ((b : ℚ) / D) = (r : ℚ) / (12 * D) := by
    rw [max_div_div_right D0.le, min_div_div_right D0.le, hr]
    push_cast
    ring
  have e : W3.sq ((a : ℚ) / D) ((b : ℚ) / D) * D = ((r : ℚ) + ((144 * (a * a + b * b) : ℕ) : ℚ) / (r : ℚ)) / 24 := by
    simp only [W3.sq]
    rw [er]
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0]
      simp
    · have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
      have hD := D0.ne'
      push_cast
      field_simp
      ring
  rw [e]
  have h2 : ((144 * (a * a + b * b) : ℕ) : ℚ) / (r : ℚ) ≤ ((144 * (a * a + b * b) / r + 1 : ℕ) : ℚ) := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact Nat.cast_nonneg _
    · exact div_up _ h0
  refine le_trans ?_ (div_up (r + 144 * (a * a + b * b) / r + 1) (b := 24) (by norm_num))
  rw [Nat.cast_ofNat]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [add_assoc, Nat.cast_add]
  exact add_le_add le_rfl h2
structure SUp (x : SB ℚ) (n : SB ℕ) : Prop where
  U : Up x.U n.U
  H1 : Up x.H1 n.H1
  H2 : Up x.H2 n.H2
  H3 : Up x.H3 n.H3
  e2 : Up x.e2 n.e2
  e3 : Up x.e3 n.e3
def invS (g U : ℕ) : ℕ := dv (mu (g * D / 1000 + 1) (D * D / (D - mu U U) + 1) + (1000 * D / g + 1)) 2
def mkV (g u0 y1 y2 H3 z2 : ℕ) : SB ℕ :=
  letN H3 fun H3 => letN (y2 + H3) fun H2 => letN (y1 + H2) fun H1 => letN (u0 + H1) fun U =>
  letN (invS g U) fun i => letN (mu i i) fun i2 => letN (mu i2 i) fun i3 => letN (mu H1 H1) fun hh =>
  letN (mu H3 i + mu (mu (mu (3 * U) H1) H2) i3 + mu (mu (mu hh H1) (D + 2 * mu U U)) (mu i3 i2)) fun e3 => letN (z2 + e3) fun e2 => ⟨U, H1, H2, H3, e2, e3⟩
def letS {α : Type} (n : SB ℕ) (f : SB ℕ → α) : α :=
  letN n.U fun U => letN n.H1 fun H1 => letN n.H2 fun H2 => letN n.H3 fun H3 => letN n.e2 fun e2 => letN n.e3 fun e3 => f ⟨U, H1, H2, H3, e2, e3⟩
theorem letS_eq {α : Type} (n : SB ℕ) (f : SB ℕ → α) : letS n f = f n := by
  rw [letS, letN_eq, letN_eq, letN_eq, letN_eq, letN_eq, letN_eq]
theorem invS_up {g : ℕ} (hg : 0 < g) {u : ℚ} {U : ℕ} (h : Up u U) (h1 : mu U U < D) : Up (slow ((g : ℚ) / 1000) u)⁻¹ (invS g U) := by
  have h2 := h.p2
  have g0 : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg
  have hm : ((D - mu U U : ℕ) : ℚ) ≤ (1 - u ^ 2) * (D : ℚ) := by
    rw [Nat.cast_sub h1.le, sub_mul, one_mul]
    exact sub_le_sub_left h2.2 _
  have hq := Up.inv (Nat.sub_pos_of_lt h1) hm
  have q0 : 0 < 1 - u ^ 2 := by
    have : (0 : ℚ) < ((D - mu U U : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt h1
    exact (mul_pos_iff_of_pos_right D0).1 (this.trans_le hm)
  have hr : Up ((g : ℚ) / 1000) (g * D / 1000 + 1) := by
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_up (g * D) (b := 1000) (by norm_num))⟩
    push_cast
    ring
  have hi : Up ((g : ℚ) / 1000)⁻¹ (1000 * D / g + 1) := by
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_up (1000 * D) hg)⟩
    push_cast
    field_simp
  have e : (slow ((g : ℚ) / 1000) u)⁻¹ = ((g : ℚ) / 1000 * (1 - u ^ 2)⁻¹ + ((g : ℚ) / 1000)⁻¹) / 2 := by
    simp only [slow]
    have := q0.ne'
    field_simp
  rw [e]
  exact Up.dv 2 (by norm_num) (by norm_num) ((hr.mul hq).add hi)
theorem e3_up {i u h1 h2 h3 : ℚ} {I U H1 H2 H3 : ℕ} (hi : Up i⁻¹ I) (hu : Up u U) (a1 : Up h1 H1) (a2 : Up h2 H2) (a3 : Up h3 H3) :
    Up (e3F i u h1 h2 h3) (mu H3 I + mu (mu (mu (3 * U) H1) H2) (mu (mu I I) I) + mu (mu (mu (mu H1 H1) H1) (D + 2 * mu U U)) (mu (mu (mu I I) I) (mu I I))) := by
  have e : e3F i u h1 h2 h3 = h3 * i⁻¹ + 3 * u * h1 * h2 * i⁻¹ ^ 3 + h1 ^ 3 * (1 + 2 * u ^ 2) * i⁻¹ ^ 5 := by
    simp only [e3F, div_eq_mul_inv, inv_pow]
  rw [e]
  have t1 : Up (3 * u) (3 * U) := Up.lit (k := 3) hu
  have t2 : Up (2 * u ^ 2) (2 * mu U U) := Up.lit (k := 2) hu.p2
  have s1 := a3.mul hi
  have s2 := ((t1.mul a1).mul a2).mul hi.p3
  have s3 := (a1.p3.mul (Up.one.add t2)).mul hi.p5
  exact (s1.add s2).add s3
theorem mkV_up {g : ℕ} (hg : 0 < g) {u0 y1 y2 H3 z2 : ℚ} {n0 n1 n2 n3 m2 : ℕ} (a0 : Up u0 n0) (a1 : Up y1 n1) (a2 : Up y2 n2) (a3 : Up H3 n3) (b2 : Up z2 m2)
    (hU : mu (mkV g n0 n1 n2 n3 m2).U (mkV g n0 n1 n2 n3 m2).U < D) :
    SUp (mkSB (slow ((g : ℚ) / 1000) (u0 + (y1 + (y2 + H3)))) u0 y1 y2 H3 z2) (mkV g n0 n1 n2 n3 m2) := by
  have h2 := a2.add a3
  have h1 := a1.add h2
  have hu := a0.add h1
  simp only [mkV, letN_eq] at hU ⊢
  have hi := invS_up hg hu hU
  have h3 := e3_up hi hu h1 h2 a3
  exact ⟨hu, h1, h2, a3, b2.add h3, h3⟩
def sideV (W b g : ℕ) : SB ℕ :=
  letN (mu b b) fun bb => letN (mu bb b) fun b3 => letN (mu W W) fun ww =>
  mkV 866 Hf (fr 28868 100000 b) (mu b (dv (4 * g) 9 + dv b 18))
    (dv (mu (fr 5334 1000 ww) b + fr 634 1000 b3 + mu (b3 + fr 619 100 (mu ww W) + mu (fr 4206 1000 W) bb) b) 2) (mu (fr 5133 10000 b) g)
theorem sideV_up {W b g : ℚ} {nW nb ng : ℕ} (hW : Up W nW) (hb : Up b nb) (hg : Up g ng) (hU : mu (sideV nW nb ng).U (sideV nW nb ng).U < D) :
    SUp (sU W b g) (sideV nW nb ng) := by
  simp only [sideV, letN_eq] at hU ⊢
  have e : sU W b g = mkSB (slow (((866 : ℕ) : ℚ) / 1000) (1 / 2 + (28868 / 100000 * b + (b * (4 * g / 9 + b / 18) +
      (5334 / 1000 * W ^ 2 * b + 634 / 1000 * b ^ 3 + (b ^ 3 + 619 / 100 * W ^ 3 + 4206 / 1000 * W * b ^ 2) * b) / 2)))) (1 / 2) (28868 / 100000 * b)
      (b * (4 * g / 9 + b / 18)) ((5334 / 1000 * W ^ 2 * b + 634 / 1000 * b ^ 3 + (b ^ 3 + 619 / 100 * W ^ 3 + 4206 / 1000 * W * b ^ 2) * b) / 2)
      (5133 / 10000 * b * g) := by
    simp only [sU, sideU, mkSB, Nat.cast_ofNat]
  rw [e]
  have t1 : Up (28868 / 100000 * b) _ := Up.frac 28868 100000 (by norm_num) (by norm_num) hb
  have t2 : Up (4 * g / 9) _ := Up.dv 9 (by norm_num) (by norm_num) (Up.lit (k := 4) hg)
  have t3 : Up (b / 18) _ := Up.dv 18 (by norm_num) (by norm_num) hb
  have t4 : Up (5334 / 1000 * W ^ 2) _ := Up.frac 5334 1000 (by norm_num) (by norm_num) hW.p2
  have t5 : Up (634 / 1000 * b ^ 3) _ := Up.frac 634 1000 (by norm_num) (by norm_num) hb.p3
  have t6 : Up (619 / 100 * W ^ 3) _ := Up.frac 619 100 (by norm_num) (by norm_num) hW.p3
  have t7 : Up (4206 / 1000 * W) _ := Up.frac 4206 1000 (by norm_num) (by norm_num) hW
  have t8 : Up (5133 / 10000 * b) _ := Up.frac 5133 10000 (by norm_num) (by norm_num) hb
  have s2 := hb.mul (t2.add t3)
  have s3 := Up.dv 2 (by norm_num) (c := 2) (by norm_num) (((t4.mul hb).add t5).add (((hb.p3.add t6).add (t7.mul hb.p2)).mul hb))
  exact mkV_up (g := 866) (by norm_num) .half t1 s2 s3 (t8.mul hg) hU
theorem sideU_lt {W b g : ℚ} {n : SB ℕ} (h : SUp (sU W b g) n) (hU' : n.U + 1 ≤ D) : (sideU 1 W b g).U < 1 := by
  have hU : n.U < D := hU'
  have h1 : (sideU 1 W b g).U * (D : ℚ) ≤ (n.U : ℚ) := h.U.2
  have h2 : (n.U : ℚ) < 1 * (D : ℚ) := by rw [one_mul]; exact_mod_cast hU
  exact lt_of_mul_lt_mul_right (h1.trans_lt h2) D0.le
structure KUp (K : K3 ℚ) (k : K3 ℕ) : Prop where
  c30 : Up K.c30 k.c30
  c21 : Up K.c21 k.c21
  c12 : Up K.c12 k.c12
  c03 : Up K.c03 k.c03
  c20 : Up K.c20 k.c20
  c11 : Up K.c11 k.c11
  c02 : Up K.c02 k.c02
  c10 : Up K.c10 k.c10
  c01 : Up K.c01 k.c01
def prN (K : K3 ℕ) (T b a r e2 e3 C2 C3 : ℕ) : ℕ :=
  letN T fun T => letN b fun b => letN a fun a => letN r fun r => letN (mu T T) fun tt => letN (mu r r) fun rr => letN (mu b b) fun bb => letN (2 * C2 + e2 + bb) fun c =>
  mu (2 * K.c30) (mu tt T) + mu (mu (6 * K.c21) tt) r + mu (mu (6 * K.c12) T) rr + mu (mu (2 * K.c03) (a + b)) rr + mu (mu (6 * K.c20) T) e2 +
    mu (6 * K.c11) (mu e2 r + mu T c) + mu (mu (6 * K.c02) r) c + mu (2 * K.c10) e3 + mu (2 * K.c01) (2 * C3 + e3 + mu (3 * b) e2 + mu bb b)
theorem prN_up {K : K3 ℚ} {k : K3 ℕ} (hK : KUp K k) {T b a r e2 e3 C2 C3 : ℚ} {nT nb na nr n2 n3 m2 m3 : ℕ} (hT : Up T nT) (hb : Up b nb) (ha : Up a na) (hr : Up r nr)
    (h2 : Up e2 n2) (h3 : Up e3 n3) (c2 : Up C2 m2) (c3 : Up C3 m3) : Up (pr K T b a r e2 e3 C2 C3) (prN k nT nb na nr n2 n3 m2 m3) := by
  simp only [prN, letN_eq, pr]
  have c := (c2.lit (k := 2).add h2).add hb.p2
  exact (((((((((hK.c30.lit (k := 2)).mul hT.p3).add (((hK.c21.lit (k := 6)).mul hT.p2).mul hr)).add (((hK.c12.lit (k := 6)).mul hT).mul hr.p2)).add
    (((hK.c03.lit (k := 2)).mul (ha.add hb)).mul hr.p2)).add (((hK.c20.lit (k := 6)).mul hT).mul h2)).add ((hK.c11.lit (k := 6)).mul ((h2.mul hr).add (hT.mul c)))).add
    (((hK.c02.lit (k := 6)).mul hr).mul c)).add ((hK.c10.lit (k := 2)).mul h3)).add ((hK.c01.lit (k := 2)).mul ((((c3.lit (k := 2)).add h3).add ((hb.lit (k := 3)).mul h2)).add hb.p3))
def sidePN (K : K3 ℕ) (n o : SB ℕ) (q tp tm : ℕ) : ℕ :=
  letN (mu o.U q) fun uq => letN (mu q q) fun qq => letN (2 * sqN o.H1 uq) fun a => letN (tp + n.e2) fun p => letN (tm + n.e2) fun m =>
  letN (o.H2 + mu (2 * o.H1) q + mu o.U qq) fun C2 => letN (o.H3 + mu (3 * o.H2) q + mu (3 * o.H1) qq + mu o.U (mu qq q)) fun C3 =>
  dv (prN K p m a (sqN a m) n.e2 n.e3 C2 C3 + prN K m p a (sqN a p) n.e2 n.e3 C2 C3) 2
theorem sidePN_up {K : K3 ℚ} {k : K3 ℕ} (hK : KUp K k) {n o : SB ℚ} {n' o' : SB ℕ} (hn : SUp n n') (ho : SUp o o') {q tp tm : ℚ} {q' p' m' : ℕ} (hq : Up q q')
    (hp : Up tp p') (hm : Up tm m') : Up (sideP K n o q tp tm) (sidePN k n' o' q' p' m') := by
  simp only [sidePN, letN_eq, sideP]
  have a := (ho.H1.sq (ho.U.mul hq)).lit (k := 2)
  have p := hp.add hn.e2
  have m := hm.add hn.e2
  have c2 := (ho.H2.add (ho.H1.lit (k := 2).mul hq)).add (ho.U.mul hq.p2)
  have c3 := ((ho.H3.add (ho.H2.lit (k := 3).mul hq)).add (ho.H1.lit (k := 3).mul hq.p2)).add (ho.U.mul hq.p3)
  exact Up.dv 2 (by norm_num) (by norm_num) ((prN_up hK p m a (a.sq m) hn.e2 hn.e3 c2 c3).add (prN_up hK m p a (a.sq p) hn.e2 hn.e3 c2 c3))
def x3N (m n : SB ℕ) (q : ℕ) : ℕ :=
  letN (mu q q) fun qq =>
  2 * (mu m.H3 n.U + 3 * mu m.H2 n.H1 + 3 * mu m.H1 n.H2 + mu m.U n.H3 + 3 * mu (mu m.H2 n.U + 2 * mu m.H1 n.H1 + mu m.U n.H2) q +
    3 * mu (mu m.H1 n.U + mu m.U n.H1) qq + mu (mu m.U n.U) (mu qq q))
theorem x3N_up {m n : SB ℚ} {m' n' : SB ℕ} (hm : SUp m m') (hn : SUp n n') {q : ℚ} {q' : ℕ} (hq : Up q q') : Up (x3F m n q) (x3N m' n' q') := by
  simp only [x3N, letN_eq, x3F]
  have a1 := (((hm.H3.mul hn.U).add ((hm.H2.mul hn.H1).lit (k := 3))).add ((hm.H1.mul hn.H2).lit (k := 3))).add (hm.U.mul hn.H3)
  have a2 := (((hm.H2.mul hn.U).add ((hm.H1.mul hn.H1).lit (k := 2))).add (hm.U.mul hn.H2)).mul hq
  have a3 := ((hm.H1.mul hn.U).add (hm.U.mul hn.H1)).mul hq.p2
  have a4 := (hm.U.mul hn.U).mul hq.p3
  exact Up.lit (k := 2) (((a1.mul1.add (a2.lit (k := 3))).add (a3.lit (k := 3))).add a4)
def rayN (K : K3 ℕ) (n1 n2 n3 : SB ℕ) (q1 q2 q3 l3 t1p t1m t2p t2m : ℕ) : ℕ :=
  letN (l3 + n3.e2) fun z => prN K z z 0 z n3.e2 n3.e3 0 0 + sidePN K n1 n2 q1 t1p t1m + sidePN K n2 n1 q2 t2p t2m + x3N n1 n2 q3
theorem rayN_up {K : K3 ℚ} {k : K3 ℕ} (hK : KUp K k) {x : RN ℚ} {n1 n2 n3 : SB ℕ} {q1 q2 q3 l3 a b c d : ℕ} (h1 : SUp x.n1 n1) (h2 : SUp x.n2 n2) (h3 : SUp x.n3 n3)
    (k1 : Up x.q1 q1) (k2 : Up x.q2 q2) (k3 : Up x.q3 q3) (kl : Up x.l3 l3) (ha : Up x.t1p a) (hb : Up x.t1m b) (hc : Up x.t2p c) (hd : Up x.t2m d) :
    Up (rayP K x) (rayN k n1 n2 n3 q1 q2 q3 l3 a b c d) := by
  simp only [rayN, letN_eq, rayP]
  have z := kl.add h3.e2
  exact (((prN_up hK z z .zero z h3.e2 h3.e3 .zero .zero).add (sidePN_up hK h1 h2 k1 ha hb)).add (sidePN_up hK h2 h1 k2 hc hd)).add (x3N_up h1 h2 k3)
def th (k : ℕ) : ℕ := 3141593 * (k * D) / 6291456000000 + 1
def th3 (k : ℕ) : ℕ := 3141593 * (k * D) / 18874368000000 + 1
theorem th_up (k : ℕ) : Up (θq * (k : ℚ)) (th k) := by
  refine ⟨by rw [θq]; positivity, le_trans (le_of_eq ?_) (div_up (3141593 * (k * D)) (b := 6291456000000) (by norm_num))⟩
  rw [θq]
  push_cast
  ring
theorem th3_up {q : ℚ} {k : ℕ} (h0 : 0 ≤ q) (h : 3 * q ≤ (k : ℚ)) : Up (θq * q) (th3 k) := by
  have h1 : (0 : ℚ) ≤ θq := by rw [θq]; norm_num
  refine ⟨mul_nonneg h1 h0, le_trans ?_ (div_up (3141593 * (k * D)) (b := 18874368000000) (by norm_num))⟩
  have h2 := mul_le_mul_of_nonneg_right h D0.le
  rw [θq]
  push_cast at h2 ⊢
  linarith
def ds (a b : ℕ) : ℕ := (a - b) + (b - a)
theorem ds_eq (a b : ℕ) : ((ds a b : ℕ) : ℚ) = |(a : ℚ) - (b : ℚ)| := by
  rcases le_total a b with h | h
  · have h' : (a : ℚ) ≤ b := by exact_mod_cast h
    rw [ds, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have h' : (b : ℚ) ≤ a := by exact_mod_cast h
    rw [ds, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]
theorem max_up {x y : ℚ} {a b c d : ℕ} (h1 : 3 * x = (a : ℚ) - (b : ℚ)) (h2 : 3 * y = (c : ℚ) - (d : ℚ)) : Up (θq * max |x| |y|) (th3 (Nat.max (ds a b) (ds c d))) := by
  refine th3_up (le_max_of_le_left (abs_nonneg _)) ?_
  rw [show Nat.max (ds a b) (ds c d) = max (ds a b) (ds c d) from rfl, Nat.cast_max, ds_eq, ds_eq, ← h1, ← h2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 3),
    mul_max_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 3)]
def leafN (K : K3 ℕ) (S : Cov_.RT) (w₀ w₁ k x u₀ u₁ v₀ v₁ : ℕ) : Bool :=
  andB (andB (Nat.ble k 128) (Nat.ble (u₀ + v₀) (3 * w₁))) <|
  letN (th w₁) fun W => letN (3 * w₁) fun ww =>
  letS (sideV W (th u₁) (th (ww - u₀))) fun n1 => letS (sideV W (th v₁) (th (ww - v₀))) fun n2 => letS (sideV W (th (ww - (u₀ + v₀))) (th (u₁ + v₁))) fun n3 =>
  andB (andB (andB (Nat.ble (mu n1.U n1.U + 1) D) (Nat.ble (mu n2.U n2.U + 1) D)) (Nat.ble (mu n3.U n3.U + 1) D)) <|
  andB (andB (andB (Nat.ble (n1.U + 1) D) (Nat.ble (n2.U + 1) D)) (Nat.ble (n3.U + 1) D)) <|
  letN (rayN K n1 n2 n3 (th3 (Nat.max (ds (3 * u₀) ww) (ds (3 * u₁) ww))) (th3 (Nat.max (ds (3 * v₀) ww) (ds (3 * v₁) ww)))
    (th3 (Nat.max (ds (3 * (u₀ + v₀)) (6 * w₁)) (ds (3 * (u₁ + v₁)) (6 * w₁)))) (dv (th (ww - (u₀ + v₀))) 3)
    (th3 (Nat.max (ds ww (3 * v₁ + u₁)) (ds ww (3 * v₀ + u₀)))) (th3 (Nat.max (ds (ww + u₀) (3 * v₁)) (ds (ww + u₁) (3 * v₀))))
    (th3 (Nat.max (ds (3 * u₀) (ww + v₁)) (ds (3 * u₁) (ww + v₀)))) (th3 (Nat.max (ds (3 * u₀ + v₀) ww) (ds (3 * u₁ + v₁) ww)))) fun R =>
  letN ((w₁ - w₀) * D / w₁ + 1) fun s => letN (mu (dv (mu s s) 24) R * 1152921504606846976) fun L =>
  andB (Cov_.hasT S (1048576 - w₁) u₀ u₁ v₀ v₁ ((128 - k) * (128 - k) * L / (4096 * D) + 1))
    (twoT S (1048576 - w₀) (u₀ * w₀ / w₁) (cdN (u₁ * w₀) w₁) (v₀ * w₀ / w₁) (cdN (v₁ * w₀) w₁) (k * k * L * w₀ / (4096 * w₁ * D) + 1) x)
def unitTN (K : K3 ℕ) (S : Cov_.RT) (w₀ w₁ : ℕ) : BT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, u₀, _, v₀, v₁ => orB (Nat.ble (v₁ + 1) u₀) (Nat.ble (3 * w₁ + 1) (u₀ + 2 * v₀))
  | .l k x, u₀, u₁, v₀, v₁ => leafN K S w₀ w₁ k x u₀ u₁ v₀ v₁
  | .u x a b, u₀, u₁, v₀, v₁ => andB (unitTN K S w₀ w₁ a u₀ x v₀ v₁) (unitTN K S w₀ w₁ b x u₁ v₀ v₁)
  | .v x a b, u₀, u₁, v₀, v₁ => andB (unitTN K S w₀ w₁ a u₀ u₁ v₀ x) (unitTN K S w₀ w₁ b u₀ u₁ x v₁)
def unitN (K : K3 ℕ) (S : Cov_.RT) (w₀ w₁ : ℕ) (T : BT) : Bool :=
  andB (andB (Nat.ble 1 w₀) (Nat.ble (w₀ + 1) w₁)) (andB (Nat.ble (25 * (3141593 * w₁)) 6291456000000) (unitTN K S w₀ w₁ T 0 w₁ 0 (Ray_.hw w₁)))
theorem findR_mono {h a u₀ u₁ v₀ v₁ m m' : ℕ} (hm : m ≤ m') : ∀ t : Cov_.RT, Cov_.findR t h a u₀ u₁ v₀ v₁ m' = true → Cov_.findR t h a u₀ u₁ v₀ v₁ m = true
  | .nil, hf => hf
  | .node h' a' p₀ p₁ q₀ q₁ n l r, hf => by
    have e : ∀ m : ℕ, Cov_.findR (.node h' a' p₀ p₁ q₀ q₁ n l r) h a u₀ u₁ v₀ v₁ m =
        @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (Cov_.findR r h a u₀ u₁ v₀ v₁ m) (Cov_.findR l h a u₀ u₁ v₀ v₁ m) (Nat.ble h h'))
          (orB (andB (andB (Nat.beq a a') (Nat.ble m n)) (andB (andB (Nat.ble p₀ u₀) (Nat.ble u₁ p₁)) (andB (Nat.ble q₀ v₀) (Nat.ble v₁ q₁))))
            (Cov_.findR l h a u₀ u₁ v₀ v₁ m)) (Nat.beq h h') := fun _ => rfl
    rw [e] at hf ⊢
    cases h1 : Nat.beq h h'
    · rw [h1] at hf
      cases h2 : Nat.ble h h'
      · rw [h2] at hf
        exact findR_mono hm r hf
      · rw [h2] at hf
        exact findR_mono hm l hf
    · rw [h1] at hf
      refine orB_iff.2 ((orB_iff.1 hf).imp (fun hn => ?_) (findR_mono hm l))
      obtain ⟨k1, k2⟩ := andB_iff.1 hn
      obtain ⟨k3, k4⟩ := andB_iff.1 k1
      exact andB_iff.2 ⟨andB_iff.2 ⟨k3, ble_iff.2 (hm.trans (ble_iff.1 k4))⟩, k2⟩
theorem hasT_mono {S : Cov_.RT} {a u₀ u₁ v₀ v₁ m m' : ℕ} (hm : m ≤ m') (h : Cov_.hasT S a u₀ u₁ v₀ v₁ m' = true) : Cov_.hasT S a u₀ u₁ v₀ v₁ m = true := by
  simp only [Cov_.hasT, letN_eq] at h ⊢
  exact findR_mono hm S h
theorem twoT_mono {S : Cov_.RT} {a u₀ u₁ v₀ v₁ m m' x : ℕ} (hm : m ≤ m') (h : twoT S a u₀ u₁ v₀ v₁ m' x = true) : twoT S a u₀ u₁ v₀ v₁ m x = true := by
  simp only [twoT, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  exact h.imp (hasT_mono hm) fun h => ⟨hasT_mono hm h.1, hasT_mono hm h.2⟩
theorem upN_le {q : ℚ} (h0 : 0 ≤ q) {a b : ℕ} (hb : 0 < b) (h : q ≤ (a : ℚ) / (b : ℚ)) : upN q ≤ a / b + 1 := by
  rw [upN]
  refine Nat.succ_le_succ ((Nat.le_div_iff_mul_le hb).2 ?_)
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have h1 : ((q.num.toNat / q.den : ℕ) : ℚ) ≤ q := by
    refine Nat.cast_div_le.trans ?_
    have h2 : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 h0)
    rw [h2, Rat.num_div_den]
  have h3 : ((q.num.toNat / q.den : ℕ) : ℚ) * (b : ℚ) ≤ (a : ℚ) := (le_div_iff₀ hb').1 (h1.trans h)
  exact_mod_cast h3
theorem mar1 {q : ℚ} {n k : ℕ} (hk : k ≤ 128) (L : Up q n) : upN ((2 - (k : ℚ) / 64) ^ 2 * (q * 2 ^ 60)) ≤ (128 - k) * (128 - k) * (n * 1152921504606846976) / (4096 * D) + 1 := by
  have L2 : q ≤ (n : ℚ) / (D : ℚ) := (le_div_iff₀ D0).2 L.2
  have L0 := L.1
  refine upN_le (by positivity) (by norm_num [D]) ?_
  have e : (((128 - k) * (128 - k) * (n * 1152921504606846976) : ℕ) : ℚ) / ((4096 * D : ℕ) : ℚ) = (2 - (k : ℚ) / 64) ^ 2 * ((n : ℚ) / (D : ℚ) * 2 ^ 60) := by
    have := D0.ne'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_mul]
    field_simp
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L2 (by norm_num)) (sq_nonneg _)
theorem mar0 {q : ℚ} {n k w₀ w₁ : ℕ} (w1 : 0 < w₁) (L : Up q n) :
    upN (((k : ℚ) / 64) ^ 2 * (q * 2 ^ 60) * ((w₀ : ℚ) / (w₁ : ℚ))) ≤ k * k * (n * 1152921504606846976) * w₀ / (4096 * w₁ * D) + 1 := by
  have w1' : (0 : ℚ) < (w₁ : ℚ) := by exact_mod_cast w1
  have L2 : q ≤ (n : ℚ) / (D : ℚ) := (le_div_iff₀ D0).2 L.2
  have L0 := L.1
  refine upN_le (by positivity) (Nat.mul_pos (Nat.mul_pos (by norm_num) w1) (by norm_num [D])) ?_
  have e : ((k * k * (n * 1152921504606846976) * w₀ : ℕ) : ℚ) / ((4096 * w₁ * D : ℕ) : ℚ) =
      ((k : ℚ) / 64) ^ 2 * ((n : ℚ) / (D : ℚ) * 2 ^ 60) * ((w₀ : ℚ) / (w₁ : ℚ)) := by
    have := D0.ne'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    field_simp
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L2 (by norm_num)) (sq_nonneg _)) (by positivity)
theorem part_up {w₀ w₁ : ℕ} (h1 : w₀ < w₁) : Up (1 - (w₀ : ℚ) / (w₁ : ℚ)) ((w₁ - w₀) * D / w₁ + 1) := by
  have w1 : 0 < w₁ := (Nat.zero_le _).trans_lt h1
  have w1' : (0 : ℚ) < (w₁ : ℚ) := by exact_mod_cast w1
  have e : 1 - (w₀ : ℚ) / (w₁ : ℚ) = ((w₁ - w₀ : ℕ) : ℚ) / (w₁ : ℚ) := by rw [Nat.cast_sub h1.le, sub_div, div_self w1'.ne']
  rw [e]
  refine ⟨by positivity, le_trans (le_of_eq ?_) (div_up ((w₁ - w₀) * D) w1)⟩
  rw [Nat.cast_mul]
  ring
theorem leaf_marg {K : K3 ℚ} {S : Cov_.RT} {w₀ w₁ k x u₀ u₁ v₀ v₁ n : ℕ} (w1 : 0 < w₁) (hk : k ≤ 128)
    (L : Up ((1 - (w₀ : ℚ) / (w₁ : ℚ)) ^ 2 / 24 * rayP K (rnU θq (w₁ : ℚ) (u₀ : ℚ) (u₁ : ℚ) (v₀ : ℚ) (v₁ : ℚ))) n)
    (t1 : Cov_.hasT S (1048576 - w₁) u₀ u₁ v₀ v₁ ((128 - k) * (128 - k) * (n * 1152921504606846976) / (4096 * D) + 1) = true)
    (t0 : twoT S (1048576 - w₀) (u₀ * w₀ / w₁) (cdN (u₁ * w₀) w₁) (v₀ * w₀ / w₁) (cdN (v₁ * w₀) w₁) (k * k * (n * 1152921504606846976) * w₀ / (4096 * w₁ * D) + 1) x = true) :
    Cov_.hasT S (1048576 - w₁) u₀ u₁ v₀ v₁ (upN ((2 - (k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁)) = true ∧
      twoT S (1048576 - w₀) (u₀ * w₀ / w₁) (cdN (u₁ * w₀) w₁) (v₀ * w₀ / w₁) (cdN (v₁ * w₀) w₁)
        (upN (((k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁ * ((w₀ : ℚ) / (w₁ : ℚ)))) x = true :=
  ⟨hasT_mono (mar1 hk L) t1, twoT_mono (mar0 w1 L) t0⟩
theorem leaf_of_N {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {S : Cov_.RT} {w₀ w₁ k x u₀ u₁ v₀ v₁ : ℕ} (h1 : w₀ < w₁)
    (h : leafN k' S w₀ w₁ k x u₀ u₁ v₀ v₁ = true) : leafU K S w₀ w₁ k x u₀ u₁ v₀ v₁ = true := by
  simp only [leafN, letN_eq, letS_eq, andB_iff, ble_iff] at h
  obtain ⟨⟨hk, hs⟩, ⟨⟨m1, m2⟩, m3⟩, ⟨⟨l1, l2⟩, l3⟩, t1, t0⟩ := h
  have w1 : 0 < w₁ := (Nat.zero_le _).trans_lt h1
  have w1' : (0 : ℚ) < (w₁ : ℚ) := by exact_mod_cast w1
  have hu : u₀ ≤ 3 * w₁ := (Nat.le_add_right _ _).trans hs
  have hv : v₀ ≤ 3 * w₁ := (Nat.le_add_left _ _).trans hs
  have eu : (3 * (w₁ : ℚ) - (u₀ : ℚ)) = ((3 * w₁ - u₀ : ℕ) : ℚ) := by rw [Nat.cast_sub hu]; push_cast; rfl
  have ev : (3 * (w₁ : ℚ) - (v₀ : ℚ)) = ((3 * w₁ - v₀ : ℕ) : ℚ) := by rw [Nat.cast_sub hv]; push_cast; rfl
  have es : (3 * (w₁ : ℚ) - (u₀ : ℚ) - (v₀ : ℚ)) = ((3 * w₁ - (u₀ + v₀) : ℕ) : ℚ) := by rw [Nat.cast_sub hs]; push_cast; ring
  have ea : ((u₁ : ℚ) + (v₁ : ℚ)) = ((u₁ + v₁ : ℕ) : ℚ) := by push_cast; rfl
  have n1 := sideV_up (th_up w₁) (th_up u₁) (th_up (3 * w₁ - u₀)) m1
  have n2 := sideV_up (th_up w₁) (th_up v₁) (th_up (3 * w₁ - v₀)) m2
  have n3 := sideV_up (th_up w₁) (th_up (3 * w₁ - (u₀ + v₀))) (th_up (u₁ + v₁)) m3
  have R := rayN_up hK (x := rnU θq (w₁ : ℚ) (u₀ : ℚ) (u₁ : ℚ) (v₀ : ℚ) (v₁ : ℚ)) (n1 := sideV (th w₁) (th u₁) (th (3 * w₁ - u₀)))
    (n2 := sideV (th w₁) (th v₁) (th (3 * w₁ - v₀))) (n3 := sideV (th w₁) (th (3 * w₁ - (u₀ + v₀))) (th (u₁ + v₁)))
    (by simp only [rnU]; rw [eu]; exact n1) (by simp only [rnU]; rw [ev]; exact n2) (by simp only [rnU]; rw [es, ea]; exact n3)
    (max_up (a := 3 * u₀) (b := 3 * w₁) (c := 3 * u₁) (d := 3 * w₁) (by push_cast; ring) (by push_cast; ring))
    (max_up (a := 3 * v₀) (b := 3 * w₁) (c := 3 * v₁) (d := 3 * w₁) (by push_cast; ring) (by push_cast; ring))
    (max_up (a := 3 * (u₀ + v₀)) (b := 6 * w₁) (c := 3 * (u₁ + v₁)) (d := 6 * w₁) (by push_cast; ring) (by push_cast; ring))
    (l3 := dv (th (3 * w₁ - (u₀ + v₀))) 3) (by simp only [rnU]; rw [es]; exact Up.dv 3 (by norm_num) (by norm_num) (th_up _))
    (max_up (a := 3 * w₁) (b := 3 * v₁ + u₁) (c := 3 * w₁) (d := 3 * v₀ + u₀) (by push_cast; ring) (by push_cast; ring))
    (max_up (a := 3 * w₁ + u₀) (b := 3 * v₁) (c := 3 * w₁ + u₁) (d := 3 * v₀) (by push_cast; ring) (by push_cast; ring))
    (max_up (a := 3 * u₀) (b := 3 * w₁ + v₁) (c := 3 * u₁) (d := 3 * w₁ + v₀) (by push_cast; ring) (by push_cast; ring))
    (max_up (a := 3 * u₀ + v₀) (b := 3 * w₁) (c := 3 * u₁ + v₁) (d := 3 * w₁) (by push_cast; ring) (by push_cast; ring))
  have s := part_up h1
  have L := (Up.dv 24 (by norm_num) (c := 24) (by norm_num) s.p2).mul R
  obtain ⟨r1, r0⟩ := leaf_marg w1 hk L t1 t0
  have g1 : (sideU 1 (θq * (w₁ : ℚ)) (θq * (u₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ)))).U < 1 := by
    rw [eu]
    exact sideU_lt n1 l1
  have g2 : (sideU 1 (θq * (w₁ : ℚ)) (θq * (v₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (v₀ : ℚ)))).U < 1 := by
    rw [ev]
    exact sideU_lt n2 l2
  have g3 : (sideU 1 (θq * (w₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ) - (v₀ : ℚ))) (θq * ((u₁ : ℚ) + (v₁ : ℚ)))).U < 1 := by
    rw [es, ea]
    exact sideU_lt n3 l3
  rw [leafU, halfU, decide_eq_true g1, decide_eq_true g2, decide_eq_true g3, r1, r0]
  rfl
theorem unitT_of_N {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {S : Cov_.RT} {w₀ w₁ : ℕ} (h1 : w₀ < w₁) :
    ∀ (T : BT) (u₀ u₁ v₀ v₁ : ℕ), unitTN k' S w₀ w₁ T u₀ u₁ v₀ v₁ = true → unitT K S w₀ w₁ T u₀ u₁ v₀ v₁ = true
  | .o, u₀, u₁, v₀, v₁, h => by
    simp only [unitTN, orB_iff, ble_iff] at h
    simp only [unitT, Bool.or_eq_true, decide_eq_true_eq]
    exact h
  | .l k x, u₀, u₁, v₀, v₁, h => leaf_of_N hK h1 h
  | .u x a b, u₀, u₁, v₀, v₁, h => by
    simp only [unitTN, andB_iff] at h
    simp only [unitT, Bool.and_eq_true]
    exact ⟨unitT_of_N hK h1 a _ _ _ _ h.1, unitT_of_N hK h1 b _ _ _ _ h.2⟩
  | .v x a b, u₀, u₁, v₀, v₁, h => by
    simp only [unitTN, andB_iff] at h
    simp only [unitT, Bool.and_eq_true]
    exact ⟨unitT_of_N hK h1 a _ _ _ _ h.1, unitT_of_N hK h1 b _ _ _ _ h.2⟩
theorem unitB_of_N {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {S : Cov_.RT} {w₀ w₁ : ℕ} {T : BT} (h : unitN k' S w₀ w₁ T = true) : unitB K S w₀ w₁ T = true := by
  simp only [unitN, andB_iff, ble_iff] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  simp only [unitB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨h0, h1⟩, ?_⟩, unitT_of_N hK h1 T _ _ _ _ h3⟩
  have h4 : 25 * (3141593 * (w₁ : ℚ)) ≤ 6291456000000 := by exact_mod_cast h2
  rw [θq]
  linarith
def kRN : K3 ℕ := ⟨1511 * D / 10 + 1, 6413 * D / 100 + 1, 323 * D / 10 + 1, 4433 * D / 100 + 1, 1164 * D / 100 + 1, 4947 * D / 1000 + 1, 6737 * D / 1000 + 1,
  884 * D / 1000 + 1, 1205 * D / 1000 + 1⟩
theorem kRN_up : KUp kRq kRN := by
  constructor <;> refine ⟨by norm_num [kRq], ?_⟩ <;> simp only [kRq, kRN, D] <;> norm_num
def kAN : K3 ℕ := ⟨1243 * D / 10 + 1, 6571 * D / 100 + 1, 3799 * D / 100 + 1, 5481 * D / 100 + 1, 9668 * D / 1000 + 1, 5136 * D / 1000 + 1, 7852 * D / 1000 + 1,
  793 * D / 1000 + 1, 1307 * D / 1000 + 1⟩
theorem kAN_up : KUp kAq kAN := by
  constructor <;> refine ⟨by norm_num [kAq], ?_⟩ <;> simp only [kAq, kAN, D] <;> norm_num
end
end E99Hoop.Slim.W3.N
end
