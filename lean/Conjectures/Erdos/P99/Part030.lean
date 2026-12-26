import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part007
import Conjectures.Erdos.P99.Part013
import Conjectures.Erdos.P99.Part024
import Conjectures.Erdos.P99.Part028
import Conjectures.Erdos.P99.Part029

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

section -- Erdos99Lean.Bridge
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem numUnitPairs_eq_factory (A : Finset R2d) :
    numUnitPairs A = E99.ContactMinimal.unitPairs A := by
  unfold numUnitPairs unitPairs E99.ContactMinimal.unitPairs
  refine congrArg Finset.card ?_
  ext z
  simp only [Finset.mem_filter]
theorem numDiamPairs_eq_factory (A : Finset R2d) :
    numDiamPairs A = E99.ContactMinimal.diamPairs A := by
  unfold numDiamPairs diamPairs E99.ContactMinimal.diamPairs
  refine congrArg Finset.card ?_
  ext z
  simp only [Finset.mem_filter]
theorem isOptimal_and_triangleFree_iff_factory (n : ℕ) (A : Finset R2d) :
    IsOptimal n A ∧ TriangleFree A ↔ E99.ContactMinimal.TriangleFreeMinimizer n A := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩
theorem isMinimalOptimum_iff_factory (n : ℕ) (A : Finset R2d) :
    IsMinimalOptimum n A ↔
      E99.ContactMinimal.TriangleFreeMinimizer n A ∧
        ∀ B : Finset R2d, E99.ContactMinimal.TriangleFreeMinimizer n B →
          E99.ContactMinimal.unitPairs A ≤ E99.ContactMinimal.unitPairs B := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(isOptimal_and_triangleFree_iff_factory n A).1 ⟨h1, h2⟩, fun B hB => ?_⟩
    obtain ⟨hB1, hB2⟩ := (isOptimal_and_triangleFree_iff_factory n B).2 hB
    rw [← numUnitPairs_eq_factory, ← numUnitPairs_eq_factory]
    exact h3 B hB1 hB2
  · rintro ⟨h1, h2⟩
    obtain ⟨hA1, hA2⟩ := (isOptimal_and_triangleFree_iff_factory n A).2 h1
    refine ⟨hA1, hA2, fun B hB1 hB2 => ?_⟩
    rw [numUnitPairs_eq_factory, numUnitPairs_eq_factory]
    exact h2 B ((isOptimal_and_triangleFree_iff_factory n B).1 ⟨hB1, hB2⟩)
theorem isLexMinimalOptimum_iff_isContactMinimal (n : ℕ) (A : Finset R2d) :
    IsLexMinimalOptimum n A ↔ E99.ContactMinimal.IsContactMinimal n A := by
  constructor
  · rintro ⟨hmin, hlex⟩
    obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 hmin
    refine ⟨hT, fun B hB => ⟨hU B hB, fun hBA => ?_⟩⟩
    have hBmin : IsMinimalOptimum n B :=
      (isMinimalOptimum_iff_factory n B).2 ⟨hB, fun B' hB' => by rw [hBA]; exact hU B' hB'⟩
    rw [← numDiamPairs_eq_factory, ← numDiamPairs_eq_factory]
    exact hlex B hBmin
  · rintro ⟨hT, hall⟩
    have hmin : IsMinimalOptimum n A :=
      (isMinimalOptimum_iff_factory n A).2 ⟨hT, fun B hB => (hall B hB).1⟩
    refine ⟨hmin, fun B hB => ?_⟩
    obtain ⟨hBT, hBU⟩ := (isMinimalOptimum_iff_factory n B).1 hB
    rw [numDiamPairs_eq_factory, numDiamPairs_eq_factory]
    exact (hall B hBT).2 (le_antisymm (hBU A hT) (hall B hBT).1)
theorem core_eq_skeleton (A : Finset R2d) : core A = E99.Skeleton.skeleton A := by
  ext p
  rw [mem_core, E99.Skeleton.mem_skeleton]
theorem rattlers_eq_freePoints (A : Finset R2d) : rattlers A = E99.Skeleton.freePoints A := by
  ext p
  rw [mem_rattlers, E99.Skeleton.mem_freePoints]
def IsNormalForm (A : Finset R2d) : Prop :=
  ∀ v : R2d → R2d,
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q)) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set R2d) → v p = v q) →
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q
def IsStandingH (n : ℕ) (A : Finset R2d) : Prop :=
  IsOptimal n A ∧ IsNormalForm A ∧ TriangleFree A
theorem IsMinimalOptimum.isNormalForm {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) :
    IsNormalForm A := by
  obtain ⟨hT, hU⟩ := (isMinimalOptimum_iff_factory n A).1 h
  intro v hunit hdiam
  exact E99.ContactMinimal.perturbation_of_unit_min hT hU v hunit
    (fun p hp q hq hpq => Or.inl (hdiam p hp q hq hpq))
theorem IsLexMinimalOptimum.isNormalForm {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) : IsNormalForm A :=
  h.1.isNormalForm
theorem IsMinimalOptimum.isStandingH {n : ℕ} {A : Finset R2d} (h : IsMinimalOptimum n A) :
    IsStandingH n A :=
  ⟨h.1, h.isNormalForm, h.2.1⟩
theorem one_lt_diam_of_triangleFree (n : ℕ) (A : Finset R2d) (h1 : IsOptimal n A)
    (h2 : TriangleFree A) (hn : 3 ≤ n) : 1 < Metric.diam (A : Set R2d) :=
  E99.Skeleton.one_lt_diam ((isOptimal_and_triangleFree_iff_factory n A).1 ⟨h1, h2⟩) hn
noncomputable def unitDegree (A : Finset R2d) (p : R2d) : ℕ :=
  (A.filter (fun q => dist p q = 1)).card
theorem not_in_closed_half_plane {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (p : R2d) (hp : p ∈ core A) (hpd : p ∉ diamPoints A) (w : R2d) (hw : w ≠ 0) :
    ∃ q ∈ A, dist p q = 1 ∧ 0 < inner ℝ (q - p) w := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  obtain ⟨hpA, hpu⟩ := (mem_core A p).1 hp
  exact E99.ContactMinimal.unit_neighbours_not_in_half_plane hc hpA
    (fun q hq hpq => hpd ((mem_diamPoints A p).2 ⟨hpA, q, hq, hpq⟩)) hpu w hw
theorem exists_three_unit_neighbours {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (p : R2d) (hp : p ∈ core A) (hpd : p ∉ diamPoints A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist p a = 1 ∧ dist p b = 1 ∧ dist p c = 1 := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  obtain ⟨hpA, hpu⟩ := (mem_core A p).1 hp
  exact E99.ContactMinimal.three_unit_neighbours hc hpA
    (fun q hq hpq => hpd ((mem_diamPoints A p).2 ⟨hpA, q, hq, hpq⟩)) hpu
theorem three_le_unitDegree {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (p : R2d) (hp : p ∈ core A) (hpd : p ∉ diamPoints A) : 3 ≤ unitDegree A p := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hpa, hpb, hpc⟩ :=
    exists_three_unit_neighbours h p hp hpd
  unfold unitDegree
  exact Finset.two_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hpa⟩,
    b, Finset.mem_filter.mpr ⟨hb, hpb⟩, c, Finset.mem_filter.mpr ⟨hc, hpc⟩, hab, hac, hbc⟩
theorem unitGraph_core_connected {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    (Erdos99.contactGraph (core A)).Connected := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  rw [core_eq_skeleton]
  exact E99.Skeleton.skeleton_connected hc
theorem core_unit_chain {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (p q : R2d)
    (hp : p ∈ core A) (hq : q ∈ core A) :
    Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q := by
  have hconn := unitGraph_core_connected h
  have key : ∀ x y : core A, (Erdos99.contactGraph (core A)).Reachable x y →
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1)
        x.1 y.1 := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons x y z hadj _ ih =>
      have hd : dist (x : R2d) y = 1 := hadj
      exact Relation.ReflTransGen.head ⟨x.2, y.2, hd⟩ ih
  exact key ⟨p, hp⟩ ⟨q, hq⟩ (hconn.preconnected _ _)
theorem mem_diamPoints_iff_extremePoint {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (p : R2d) (hp : p ∈ core A) :
    p ∈ diamPoints A ↔ p ∈ Set.extremePoints ℝ (convexHull ℝ (core A : Set R2d)) := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  have h1 := E99.Skeleton.mem_hullVertices_skeleton_iff hc (x := p)
  rw [E99.Skeleton.mem_hullVertices, ← core_eq_skeleton] at h1
  rw [mem_diamPoints]
  constructor
  · intro hd
    exact (h1.2 hd).2
  · intro he
    exact h1.1 ⟨hp, he⟩
theorem diamPoints_eq_hullVertices_core {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    diamPoints A = Erdos99.hullVertices (core A) := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  ext p
  rw [core_eq_skeleton, E99.Skeleton.mem_hullVertices_skeleton_iff hc, mem_diamPoints]
theorem diamPoints_subset_core_factory (n : ℕ) (A : Finset R2d) (h : IsLexMinimalOptimum n A) :
    diamPoints A ⊆ core A := by
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 h
  intro p hp
  obtain ⟨hpA, q, hq, hpq⟩ := (mem_diamPoints A p).1 hp
  rw [core_eq_skeleton]
  exact (E99.Skeleton.mem_skeleton_of_dist_eq_diam hc hpA hq hpq).1
end Erdos99Lean
end

section -- SkeletonChain.PointwiseStress
namespace E99.PointwiseStress
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.StrictStress E99.Skeleton
lemma abs_inner_le_of_dist_eq {p q zp zq vp vq : R2d} {t M N : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hlen : dist (p + zp) (q + zq) = dist p q)
    (hp : ‖zp - t • vp‖ ≤ M * t ^ 2) (hq : ‖zq - t • vq‖ ≤ M * t ^ 2)
    (hvp : ‖vp‖ ≤ N) (hvq : ‖vq‖ ≤ N) :
    |⟪p - q, vp - vq⟫_ℝ| ≤ (2 * |M| * dist p q + 2 * (|M| + N) ^ 2) * t := by
  have hd : dist p q = ‖p - q‖ := dist_eq_norm p q
  have hζ : zp - zq = t • (vp - vq) + ((zp - t • vp) - (zq - t • vq)) := by
    rw [smul_sub]
    abel
  have hsq : ‖(p - q) + (zp - zq)‖ ^ 2 = ‖p - q‖ ^ 2 := by
    have h2 : (p - q) + (zp - zq) = (p + zp) - (q + zq) := by abel
    rw [h2, ← dist_eq_norm, ← dist_eq_norm, hlen]
  rw [norm_add_sq_real] at hsq
  have hin : ⟪p - q, zp - zq⟫_ℝ =
      t * ⟪p - q, vp - vq⟫_ℝ + ⟪p - q, (zp - t • vp) - (zq - t • vq)⟫_ℝ := by
    have h := congrArg (fun u : R2d => ⟪p - q, u⟫_ℝ) hζ
    simp only [inner_add_right, real_inner_smul_right] at h
    exact h
  have key : 2 * (t * ⟪p - q, vp - vq⟫_ℝ) =
      -(2 * ⟪p - q, (zp - t • vp) - (zq - t • vq)⟫_ℝ) - ‖zp - zq‖ ^ 2 := by
    rw [hin] at hsq
    linarith
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hM : M * t ^ 2 ≤ |M| * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)
  have hr : ‖(zp - t • vp) - (zq - t • vq)‖ ≤ 2 * (|M| * t ^ 2) := by
    have h := norm_sub_le (zp - t • vp) (zq - t • vq)
    linarith
  have hdr : |⟪p - q, (zp - t • vp) - (zq - t • vq)⟫_ℝ| ≤ ‖p - q‖ * (2 * (|M| * t ^ 2)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have hz : ∀ {z v : R2d}, ‖z - t • v‖ ≤ M * t ^ 2 → ‖v‖ ≤ N → ‖z‖ ≤ t * (|M| + N) := by
    intro z v hzv hv
    have h1 : ‖z‖ ≤ ‖z - t • v‖ + ‖t • v‖ := by
      have h := norm_add_le (z - t • v) (t • v)
      rw [sub_add_cancel] at h
      exact h
    have h2 : ‖t • v‖ = t * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
    have h3 : |M| * t ^ 2 ≤ |M| * t := mul_le_mul_of_nonneg_left ht2 (abs_nonneg M)
    have h4 : t * ‖v‖ ≤ t * N := mul_le_mul_of_nonneg_left hv ht0.le
    rw [h2] at h1
    linarith
  have hζn : ‖zp - zq‖ ≤ 2 * (t * (|M| + N)) := by
    have h := norm_sub_le zp zq
    linarith [hz hp hvp, hz hq hvq]
  have hζ2 : ‖zp - zq‖ ^ 2 ≤ (2 * (t * (|M| + N))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hζn 2
  have hζ0 : 0 ≤ ‖zp - zq‖ ^ 2 := sq_nonneg _
  have hC : t * ((2 * |M| * dist p q + 2 * (|M| + N) ^ 2) * t) =
      ‖p - q‖ * (2 * (|M| * t ^ 2)) + (2 * (t * (|M| + N))) ^ 2 / 2 := by
    rw [hd]
    ring
  obtain ⟨hdr1, hdr2⟩ := abs_le.mp hdr
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ ht0
    rw [mul_neg, hC]
    linarith
  · refine le_of_mul_le_mul_left ?_ ht0
    rw [hC]
    linarith
theorem isFlex_of_admissible {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    (hext : SecondOrderExtension A) {v : R2d → R2d}
    (hU : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ ⟪x - y, v x - v y⟫_ℝ)
    (hT : ∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set R2d) → ⟪x - y, v x - v y⟫_ℝ ≤ 0) :
    IsFlex A v := by
  obtain ⟨M, δ₁, hδ₁, hz⟩ := hext v hU hT
  obtain ⟨δ, hδ⟩ := exists_isGap hA.1.2.1.1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ x ∈ A, ‖v x‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Finset.sum_nonneg fun x _ => norm_nonneg _
  have hvN : ∀ x ∈ A, ‖v x‖ ≤ N := by
    intro x hx
    rw [hN]
    exact Finset.single_le_sum (f := fun x => ‖v x‖) (fun y _ => norm_nonneg _) hx
  have hD : 0 < diam (A : Set R2d) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  have hc : 0 < |M| + N + 1 := by linarith [abs_nonneg M]
  have hδ₂ : 0 < min δ₁ (min 1 (δ / (4 * (|M| + N + 1)))) :=
    lt_min hδ₁ (lt_min one_pos (div_pos hδ.1 (mul_pos four_pos hc)))
  have hbound : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set R2d) →
      ∀ t : ℝ, 0 < t → t < min δ₁ (min 1 (δ / (4 * (|M| + N + 1)))) →
        |⟪p - q, v p - v q⟫_ℝ| ≤ (2 * |M| * dist p q + 2 * (|M| + N) ^ 2) * t := by
    intro p hp q hq hpq t ht0 ht
    have ht1 : t < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : t < 1 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : t < δ / (4 * (|M| + N + 1)) :=
      lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨z, hzv, hzU, hzT⟩ := hz t ⟨ht0, ht1⟩
    have hsmall : ∀ x ∈ A, ‖z x‖ < δ / 4 := by
      intro x hx
      have h1 : ‖z x‖ ≤ ‖z x - t • v x‖ + ‖t • v x‖ := by
        have h := norm_add_le (z x - t • v x) (t • v x)
        rw [sub_add_cancel] at h
        exact h
      have h2 : ‖t • v x‖ = t * ‖v x‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have h4 : M * t ^ 2 ≤ |M| * t := by
        have h5 : t ^ 2 ≤ t := by nlinarith
        exact (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)).trans
          (mul_le_mul_of_nonneg_left h5 (abs_nonneg M))
      have h6 : t * ‖v x‖ ≤ t * N := mul_le_mul_of_nonneg_left (hvN x hx) ht0.le
      have h7 : t * (4 * (|M| + N + 1)) < δ := (lt_div_iff₀ (mul_pos four_pos hc)).mp ht3
      have h8 := hzv x hx
      rw [h2] at h1
      linarith
    have hf : ∀ x ∈ A, dist (x + z x) x < δ / 4 := by
      intro x hx
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hsmall x hx
    have hlock := (locking hA hδ (fun x => x + z x) hf).mp
      ⟨fun x hx y hy hne => by
          by_cases h1 : dist x y = 1
          · exact hzU x hx y hy h1
          · exact (hδ.one_lt_dist (f := fun x => x + z x) hf hx hy hne h1).le,
        fun x hx y hy => by
          by_cases hne : x = y
          · rw [hne, dist_self]
            exact hD.le
          · by_cases h1 : dist x y = diam (A : Set R2d)
            · exact hzT x hx y hy h1
            · exact (hδ.dist_lt_diam (f := fun x => x + z x) hf hx hy hne h1).le⟩
    have hlen : dist (p + z p) (q + z q) = dist p q := by
      rcases hpq with h1 | h1
      · rw [h1]
        exact hlock.1 p hp q hq h1
      · rw [h1]
        exact hlock.2 p hp q hq h1
    exact abs_inner_le_of_dist_eq ht0 ht2 hlen (hzv p hp) (hzv q hq) (hvN p hp) (hvN q hq)
  have hzero : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set R2d) →
      ⟪p - q, v p - v q⟫_ℝ = 0 := by
    intro p hp q hq hpq
    exact abs_eq_zero.mp (le_antisymm (le_zero_of_forall_small hδ₂ (hbound p hp q hq hpq))
      (abs_nonneg _))
  exact ⟨fun p hp q hq h => hzero p hp q hq (Or.inl h),
    fun p hp q hq h => hzero p hp q hq (Or.inr h)⟩
noncomputable def cutWeight (D : ℝ) (μ : R2d × R2d → ℝ) (x y : R2d) : ℝ :=
  if dist x y = D then |μ (x, y)| else 0
lemma cutWeight_of_eq {D : ℝ} {μ : R2d × R2d → ℝ} {x y : R2d} (h : dist x y = D) :
    cutWeight D μ x y = |μ (x, y)| := if_pos h
lemma cutWeight_of_ne {D : ℝ} {μ : R2d × R2d → ℝ} {x y : R2d} (h : dist x y ≠ D) :
    cutWeight D μ x y = 0 := if_neg h
lemma cutWeight_nonneg (D : ℝ) (μ : R2d × R2d → ℝ) (x y : R2d) : 0 ≤ cutWeight D μ x y := by
  by_cases h : dist x y = D
  · rw [cutWeight_of_eq h]
    exact abs_nonneg _
  · exact (cutWeight_of_ne h).ge
noncomputable def symWeight (D : ℝ) (μ : R2d × R2d → ℝ) (x y : R2d) : ℝ :=
  cutWeight D μ x y + cutWeight D μ y x
lemma symWeight_nonneg (D : ℝ) (μ : R2d × R2d → ℝ) (x y : R2d) : 0 ≤ symWeight D μ x y := add_nonneg (cutWeight_nonneg D μ x y) (cutWeight_nonneg D μ y x)
lemma symWeight_comm (D : ℝ) (μ : R2d × R2d → ℝ) (x y : R2d) :
    symWeight D μ x y = symWeight D μ y x := add_comm _ _
lemma symWeight_of_ne {D : ℝ} {μ : R2d × R2d → ℝ} {x y : R2d} (h : dist x y ≠ D) :
    symWeight D μ x y = 0 := by
  have h' : dist y x ≠ D := by
    rw [dist_comm]
    exact h
  unfold symWeight
  rw [cutWeight_of_ne h, cutWeight_of_ne h', add_zero]
lemma symWeight_pos {D : ℝ} {μ : R2d × R2d → ℝ} {x y : R2d} (h : dist x y = D)
    (hpos : 0 < μ (x, y)) : 0 < symWeight D μ x y := by
  unfold symWeight
  rw [cutWeight_of_eq h]
  exact add_pos_of_pos_of_nonneg (abs_pos.mpr hpos.ne') (cutWeight_nonneg D μ y x)
lemma sum_pairs_inner (A : Finset R2d) (c : R2d → R2d → ℝ) (v : R2d → R2d) :
    ∑ x ∈ A, ∑ y ∈ A, c x y * ⟪x - y, v x - v y⟫_ℝ =
      ∑ x ∈ A, ⟪∑ y ∈ A, (c x y + c y x) • (x - y), v x⟫_ℝ := by
  have h1 : ∀ x ∈ A, ⟪∑ y ∈ A, (c x y + c y x) • (x - y), v x⟫_ℝ =
      ∑ y ∈ A, c x y * ⟪x - y, v x⟫_ℝ + ∑ y ∈ A, c y x * ⟪x - y, v x⟫_ℝ := by
    intro x _
    rw [sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_smul_left, add_mul]
  have h2 : ∑ x ∈ A, ∑ y ∈ A, c x y * ⟪x - y, v y⟫_ℝ =
      -∑ x ∈ A, ∑ y ∈ A, c y x * ⟪x - y, v x⟫_ℝ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← neg_sub x y, inner_neg_left, mul_neg]
  have h3 : ∑ x ∈ A, ∑ y ∈ A, c x y * ⟪x - y, v x - v y⟫_ℝ =
      ∑ x ∈ A, ∑ y ∈ A, c x y * ⟪x - y, v x⟫_ℝ -
        ∑ x ∈ A, ∑ y ∈ A, c x y * ⟪x - y, v y⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [inner_sub_right, mul_sub]
  rw [h3, h2, sub_neg_eq_add, Finset.sum_congr rfl h1, Finset.sum_add_distrib]
lemma sum_filter_eq_sum_force (A : Finset R2d) (D : ℝ) (μ : R2d × R2d → ℝ)
    (hμ : ∀ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = D), 0 < μ z) (v : R2d → R2d) :
    ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = D), μ z * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ =
      ∑ x ∈ A, ⟪∑ y ∈ A, symWeight D μ x y • (x - y), v x⟫_ℝ := by
  have h1 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = D),
        μ z * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ =
      ∑ x ∈ A, ∑ y ∈ A, cutWeight D μ x y * ⟪x - y, v x - v y⟫_ℝ := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    by_cases h : dist x y = D
    · have hpos := hμ (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩)
      rw [cutWeight_of_eq h, abs_of_pos hpos]
      exact if_pos h
    · rw [cutWeight_of_ne h, zero_mul]
      exact if_neg h
  rw [h1]
  exact sum_pairs_inner A (cutWeight D μ) v
noncomputable def row : (R2d × R2d) ⊕ (R2d × R2d) → (R2d → R2d) →ₗ[ℝ] ℝ :=
  Sum.elim (fun z => edgeFun z.1 z.2) (fun z => -edgeFun z.1 z.2)
lemma row_inl (z : R2d × R2d) (v : R2d → R2d) :
    row (Sum.inl z) v = ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ := rfl
lemma row_inr (z : R2d × R2d) (v : R2d → R2d) :
    row (Sum.inr z) v = -⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ := rfl
theorem hasPointwiseStress {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    (hext : SecondOrderExtension A) : HasPointwiseStress A := by
  have hmemU : ∀ z : R2d × R2d, z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1) ↔
      z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = 1 := by
    intro z
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  have hmemT : ∀ z : R2d × R2d,
      z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set R2d)) ↔
        z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = diam (A : Set R2d) := by
    intro z
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  obtain ⟨μ₀, hμ₀, hsum⟩ := stiemke_pointwise
    (((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).disjSum
      ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set R2d)))) row (by
      intro v hv
      have hflex : IsFlex A v := isFlex_of_admissible hA hext
        (fun x hx y hy hxy =>
          hv (Sum.inl (x, y)) (Finset.inl_mem_disjSum.mpr ((hmemU _).mpr ⟨hx, hy, hxy⟩)))
        (fun x hx y hy hxy => by
          have h0 := hv (Sum.inr (x, y))
            (Finset.inr_mem_disjSum.mpr ((hmemT _).mpr ⟨hx, hy, hxy⟩))
          rw [row_inr] at h0
          exact neg_nonneg.mp h0)
      intro e he
      rcases Finset.mem_disjSum.mp he with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := (hmemU z).mp hz
        rw [row_inl]
        exact hflex.1 z.1 h1 z.2 h2 h3
      · obtain ⟨h1, h2, h3⟩ := (hmemT z).mp hz
        rw [row_inr, hflex.2 z.1 h1 z.2 h2 h3, neg_zero])
  have hforce : ∀ v : R2d → R2d,
      ∑ x ∈ A, ⟪∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y), v x⟫_ℝ =
        ∑ x ∈ A, ⟪∑ y ∈ A,
          symWeight (diam (A : Set R2d)) (fun z => μ₀ (Sum.inr z)) x y • (x - y), v x⟫_ℝ := by
    intro v
    have h1 := hsum v
    rw [Finset.sum_disjSum] at h1
    have hU : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ₀ (Sum.inl z) * row (Sum.inl z) v =
        ∑ x ∈ A, ⟪∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y), v x⟫_ℝ :=
      sum_filter_eq_sum_force A 1 (fun z => μ₀ (Sum.inl z))
        (fun z hz => hμ₀ _ (Finset.inl_mem_disjSum.mpr hz)) v
    have hT : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set R2d)),
          μ₀ (Sum.inr z) * row (Sum.inr z) v =
        -∑ x ∈ A, ⟪∑ y ∈ A,
          symWeight (diam (A : Set R2d)) (fun z => μ₀ (Sum.inr z)) x y • (x - y), v x⟫_ℝ := by
      rw [← sum_filter_eq_sum_force A (diam (A : Set R2d)) (fun z => μ₀ (Sum.inr z))
        (fun z hz => hμ₀ _ (Finset.inr_mem_disjSum.mpr hz)) v, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [row_inr, mul_neg]
    rw [hU, hT] at h1
    exact add_neg_eq_zero.mp h1
  have heq : ∀ x ∈ A, ∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y) =
      ∑ y ∈ A, symWeight (diam (A : Set R2d)) (fun z => μ₀ (Sum.inr z)) x y • (x - y) := by
    obtain ⟨F, hF⟩ : ∃ F : R2d → R2d, ∀ x, F x =
        ∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y) -
          ∑ y ∈ A, symWeight (diam (A : Set R2d)) (fun z => μ₀ (Sum.inr z)) x y • (x - y) :=
      ⟨_, fun _ => rfl⟩
    have h0 : ∑ x ∈ A, ⟪F x, F x⟫_ℝ = 0 := by
      have h1 : ∀ x ∈ A, ⟪F x, F x⟫_ℝ =
          ⟪∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y), F x⟫_ℝ -
            ⟪∑ y ∈ A, symWeight (diam (A : Set R2d)) (fun z => μ₀ (Sum.inr z)) x y • (x - y),
              F x⟫_ℝ := by
        intro x _
        rw [← inner_sub_left, ← hF x]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hforce F, sub_self]
    intro x hx
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => real_inner_self_nonneg)).mp h0 x hx
    have h3 : F x = 0 := inner_self_eq_zero.mp h2
    rw [hF x] at h3
    exact sub_eq_zero.mp h3
  exact ⟨symWeight 1 (fun z => μ₀ (Sum.inl z)),
    symWeight (diam (A : Set R2d)) (fun z => μ₀ (Sum.inr z)),
    fun x y => symWeight_nonneg _ _ x y, fun x y => symWeight_nonneg _ _ x y,
    fun x y => symWeight_comm _ _ x y, fun x y => symWeight_comm _ _ x y,
    fun x y h => symWeight_of_ne h, fun x y h => symWeight_of_ne h,
    fun x hx y hy h => symWeight_pos h
      (hμ₀ _ (Finset.inl_mem_disjSum.mpr ((hmemU _).mpr ⟨hx, hy, h⟩))),
    fun x hx y hy h => symWeight_pos h
      (hμ₀ _ (Finset.inr_mem_disjSum.mpr ((hmemT _).mpr ⟨hx, hy, h⟩))),
    heq⟩
theorem skeleton_rowCount_of_sign {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    (hsign : StressSign A) (hext : SecondOrderExtension A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 :=
  skeleton_rowCount_of_stress hA (hasPointwiseStress hA hext) hsign hext
theorem skeleton_ehyp_of_sign {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hsign : StressSign A) (hext : SecondOrderExtension A) :
    Erdos99.EHyp (skeleton A) :=
  skeleton_ehyp_of_stress hA hn hdensity (hasPointwiseStress hA hext) hsign hext
end E99.PointwiseStress
end

section -- SkeletonChain.SkeletonGlue
namespace E99.SkeletonGlue
open Set Metric EuclideanGeometry
open scoped InnerProductSpace
open E99.ContactMinimal E99.Skeleton
def HasUnitPositiveStress (A : Finset R2d) : Prop :=
  ∃ lam mu : R2d → R2d → ℝ,
    (∀ x y, 0 ≤ lam x y) ∧ (∀ x y, 0 ≤ mu x y) ∧
    (∀ x y, lam x y = lam y x) ∧ (∀ x y, mu x y = mu y x) ∧
    (∀ x y, dist x y ≠ 1 → lam x y = 0) ∧
    (∀ x y, dist x y ≠ diam (A : Set R2d) → mu x y = 0) ∧
    (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 < lam x y) ∧
    ∀ x ∈ A, ∑ y ∈ A, lam x y • (x - y) = ∑ y ∈ A, mu x y • (x - y)
theorem hasUnitPositiveStress_of_hasPointwiseStress {A : Finset R2d}
    (h : HasPointwiseStress A) : HasUnitPositiveStress A := by
  obtain ⟨lam, mu, hlam0, hmu0, hlams, hmus, hlam1, hmuD, hlampos, -, heq⟩ := h
  exact ⟨lam, mu, hlam0, hmu0, hlams, hmus, hlam1, hmuD, hlampos, heq⟩
theorem diam_eq (A : Finset R2d) : E99.SecondOrder.diam A = diam (A : Set R2d) := rfl
theorem stressSign_of_separated {A : Finset R2d}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hcol : ¬ Collinear ℝ (A : Set R2d)) :
    StressSign A := fun lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq z =>
  E99.SecondOrder.stress_sign (X := A) hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq z
theorem secondOrderExtension_of_separated {A : Finset R2d}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hcol : ¬ Collinear ℝ (A : Set R2d)) :
    SecondOrderExtension A := fun v hU hT =>
  E99.SecondOrder.secondOrder_extension (X := A) hsep hcol v hU hT
theorem separated {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun x hx y hy hxy => hA.1.2.1.1 x hx y hy hxy
theorem not_collinear {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    ¬ Collinear ℝ (A : Set R2d) := fun h =>
  skeleton_not_collinear hA hn (h.subset (Finset.coe_subset.2 (skeleton_subset A)))
theorem stressSign {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    StressSign A := stressSign_of_separated (separated hA) (not_collinear hA hn)
theorem secondOrderExtension {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    SecondOrderExtension A :=
  secondOrderExtension_of_separated (separated hA) (not_collinear hA hn)
theorem skeleton_rowCount_of_unitPositiveStress {n : ℕ} {A : Finset R2d}
    (hA : IsContactMinimal n A) (hn : 3 ≤ n) (hstress : HasUnitPositiveStress A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 := by
  obtain ⟨lam, mu, hlam0, hmu0, hlams, hmus, hlam1, hmuD, hlampos, heq⟩ := hstress
  exact skeleton_rowCount_of_stress_aux hA (stressSign hA hn) (secondOrderExtension hA hn)
    lam mu hlam0 hmu0 hlams hmus hlam1 hmuD hlampos heq
theorem skeleton_rowCount_of_pointwiseStress {n : ℕ} {A : Finset R2d}
    (hA : IsContactMinimal n A) (hn : 3 ≤ n) (hstress : HasPointwiseStress A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 :=
  skeleton_rowCount_of_unitPositiveStress hA hn
    (hasUnitPositiveStress_of_hasPointwiseStress hstress)
theorem skeleton_ehyp_of_unitPositiveStress {n : ℕ} {A : Finset R2d}
    (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hstress : HasUnitPositiveStress A) : Erdos99.EHyp (skeleton A) :=
  skeleton_ehyp hA hn hdensity (skeleton_rowCount_of_unitPositiveStress hA hn hstress)
theorem skeleton_ehyp_of_pointwiseStress {n : ℕ} {A : Finset R2d} (hA : IsContactMinimal n A)
    (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hstress : HasPointwiseStress A) : Erdos99.EHyp (skeleton A) :=
  skeleton_ehyp hA hn hdensity (skeleton_rowCount_of_pointwiseStress hA hn hstress)
end E99.SkeletonGlue
end

section -- E99Hoop.Dens.Flat
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
namespace PointData
variable {G : Set Pl} {m : Measure Pl} [IsFiniteMeasure m] {A : Set Pl} {g : Pl → Pl} {x c : Pl}
omit [IsFiniteMeasure m] in
lemma inner_le_of_dir (h : PointData G m A g x c) {v : Pl} (hv : inner ℝ v (‖c‖⁻¹ • c) ≤ 0) : inner ℝ v c ≤ 0 := by
  rw [real_inner_smul_right] at hv
  exact nonpos_of_mul_nonpos_right hv (inv_pos.2 h.norm_pos)
lemma measurable_level (x ν : Pl) : Measurable fun z : Pl => inner ℝ (z - x) ν :=
  ((continuous_id.sub continuous_const).inner continuous_const).measurable
lemma half_off (h : PointData G m A g x c) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {η : ℝ} (hη : 0 < η) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    volume.real ({z | z ∈ ball x r ∧ inner ℝ (z - x) (‖c‖⁻¹ • c) < -(κ * r)} \ A) ≤ η * r ^ 2 ∧
    volume.real ({z | z ∈ ball x r ∧ κ * r < inner ℝ (z - x) (‖c‖⁻¹ • c)} ∩ A) ≤ η * r ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨c₃, hc₃, hfat⟩ := h.fat
  obtain ⟨K₁, hK₁, hup⟩ := h.upper
  set ν := ‖c‖⁻¹ • c with hν
  set ε := η * (c₃ * κ ^ 2) / (8 * Real.pi * K₁) with hε
  filter_upwards [self_mem_nhdsWithin, h.ev_subset, hup, ev_scale hfat hκ, h.osc_le (ε := ε) (by positivity)] with r hr hG h1 h2 h3
  have hr : 0 < r := hr
  have hκr : κ * r ≤ r := mul_le_of_le_one_left hr.le hκ1
  have hκr0 : 0 < κ * r := by positivity
  set D := ∫ z in closedBall x r, ‖g z - c‖ ∂m with hD
  have hD0 : 0 ≤ D := setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => norm_nonneg _
  have hDle : D ≤ ε * (K₁ * r) := h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hWb : Bornology.IsBounded (ball x r) := isBounded_ball
  have key : ∀ S T : Set Pl, MeasurableSet S → MeasurableSet T → S ⊆ ball x r → T ⊆ ball x r → S ⊆ A → (∀ z ∈ T, z ∉ A) →
      (∀ a ∈ S, ∀ z ∈ T, inner ℝ (z - x) ν ≤ inner ℝ (a - x) ν) →
      volume.real S * volume.real T ≤ 2 * r * D * (Real.pi * (2 * r) ^ 2) := by
    intro S T hS hT hSW hTW hSA hTA hle
    have hlong : ∀ v a, a ∈ S → a + v ∈ T → ‖v‖ ≤ 2 * r := by
      intro v a ha hav
      have e1 := mem_ball.1 (hSW ha)
      have e2 := mem_ball.1 (hTW hav)
      have e3 := dist_triangle_right (a + v) a x
      rw [dist_eq_norm, add_sub_cancel_left] at e3
      linarith
    refine double_count hS hT ((measure_mono hSW).trans_lt measure_ball_lt_top).ne (by linarith) hlong fun v hv => ?_
    by_cases hne : ∃ a, a ∈ S ∧ a + v ∈ T
    · obtain ⟨a, ha, hav⟩ := hne
      have e1 : inner ℝ v ν ≤ 0 := by
        have e2 := hle a ha _ hav
        rw [show a + v - x = (a - x) + v by abel, inner_add_left] at e2
        linarith
      have e3 := translate_le h.meas h.int h.flux isOpen_ball (convex_ball x r) hWb (ball_subset_closedBall.trans hG)
        (h.inner_le_of_dir e1)
      have e4 : volume.real {a | a ∈ S ∧ a + v ∈ T} ≤ volume.real {z | (z ∈ ball x r ∧ z + v ∈ ball x r) ∧ z ∈ A ∧ z + v ∉ A} :=
        measureReal_mono (fun b hb => ⟨⟨hSW hb.1, hTW hb.2⟩, hSA hb.1, hTA _ hb.2⟩)
          ((measure_mono fun b (hb : b ∈ {z | (z ∈ ball x r ∧ z + v ∈ ball x r) ∧ z ∈ A ∧ z + v ∉ A}) => hb.1.1).trans_lt (measure_ball_lt_top (x := x) (r := r))).ne
      calc _ ≤ _ := e4
        _ ≤ _ := e3
        _ ≤ 2 * r * D := mul_le_mul hv (h.osc_mono ball_subset_closedBall)
            (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ => norm_nonneg _) (by linarith)
    · have : {a | a ∈ S ∧ a + v ∈ T} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun ha => hne ⟨a, ha⟩
      rw [this, measureReal_empty]
      positivity
  have hfin : ∀ F V : ℝ, 0 ≤ F → c₃ * (κ * r) ^ 2 ≤ V → V * F ≤ 2 * r * D * (Real.pi * (2 * r) ^ 2) → F ≤ η * r ^ 2 := by
    intro F V hF hV hVF
    have e1 : c₃ * (κ * r) ^ 2 * F ≤ c₃ * (κ * r) ^ 2 * (η * r ^ 2) := by
      calc _ ≤ V * F := mul_le_mul_of_nonneg_right hV hF
        _ ≤ 2 * r * D * (Real.pi * (2 * r) ^ 2) := hVF
        _ ≤ 2 * r * (ε * (K₁ * r)) * (Real.pi * (2 * r) ^ 2) := by gcongr
        _ = _ := by rw [hε]; field_simp; ring
    exact le_of_mul_le_mul_left e1 (by positivity)
  have hlev := measurable_level x ν
  have habs : ∀ z ∈ ball x (κ * r), |inner ℝ (z - x) ν| ≤ κ * r := by
    intro z hz
    have e1 := abs_real_inner_le_norm (z - x) ν
    rw [hν, h.norm_dir, mul_one, ← dist_eq_norm] at e1
    exact e1.trans (mem_ball.1 hz).le
  have hF1 : MeasurableSet {z | z ∈ ball x r ∧ inner ℝ (z - x) ν < -(κ * r)} :=
    isOpen_ball.measurableSet.inter (measurableSet_lt hlev measurable_const)
  have hF2 : MeasurableSet {z | z ∈ ball x r ∧ κ * r < inner ℝ (z - x) ν} :=
    isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const hlev)
  constructor
  · refine hfin _ _ measureReal_nonneg h2.1 (key _ _ (isOpen_ball.measurableSet.inter h.meas) (hF1.diff h.meas) ?_ ?_ ?_ ?_ ?_)
    · exact inter_subset_left.trans (ball_subset_ball hκr)
    · exact fun z hz => hz.1.1
    · exact inter_subset_right
    · exact fun z hz => hz.2
    · intro a ha z hz
      have e1 := (abs_le.1 (habs a ha.1)).1
      exact hz.1.2.le.trans e1
  · refine hfin _ _ measureReal_nonneg h2.2 ?_
    rw [mul_comm]
    refine key _ _ (hF2.inter h.meas) (isOpen_ball.measurableSet.diff h.meas) ?_ ?_ ?_ ?_ ?_
    · exact fun z hz => hz.1.1
    · exact sdiff_subset.trans (ball_subset_ball hκr)
    · exact inter_subset_right
    · exact fun z hz => hz.2
    · intro a ha z hz
      have e1 := (abs_le.1 (habs z hz.1)).2
      exact e1.trans ha.1.2.le
lemma halves (h : PointData G m A g x c) {η : ℝ} (hη : 0 < η) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    volume.real ({z | z ∈ ball x r ∧ inner ℝ (z - x) (‖c‖⁻¹ • c) < 0} \ A) ≤ η * r ^ 2 ∧
    volume.real ({z | z ∈ ball x r ∧ 0 ≤ inner ℝ (z - x) (‖c‖⁻¹ • c)} ∩ A) ≤ η * r ^ 2 := by
  obtain ⟨τ, hτ⟩ := exists_frame h.norm_dir
  have hκ : 0 < min 1 (η / 8) := lt_min one_pos (by positivity)
  filter_upwards [self_mem_nhdsWithin, h.half_off hκ (min_le_left _ _) (η := η / 2) (by positivity)] with r hr h1
  have hr : 0 < r := hr
  set κ := min 1 (η / 8) with hκd
  have hstrip := hτ.strip_le x hr.le (k := κ * r) (by positivity)
  have hs : 4 * r * (κ * r) ≤ η / 2 * r ^ 2 := by
    have : κ ≤ η / 8 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg r)]
  have hbfin : ∀ S : Set Pl, S ⊆ ball x r → volume S ≠ ⊤ := fun S hS => ((measure_mono hS).trans_lt measure_ball_lt_top).ne
  constructor
  · have hsub : {z | z ∈ ball x r ∧ inner ℝ (z - x) (‖c‖⁻¹ • c) < 0} \ A ⊆
        ({z | z ∈ ball x r ∧ inner ℝ (z - x) (‖c‖⁻¹ • c) < -(κ * r)} \ A) ∪
          {z | z ∈ ball x r ∧ |inner ℝ (z - x) (‖c‖⁻¹ • c)| ≤ κ * r} := by
      rintro z ⟨⟨hz1, hz2⟩, hz3⟩
      by_cases h2 : inner ℝ (z - x) (‖c‖⁻¹ • c) < -(κ * r)
      · exact Or.inl ⟨⟨hz1, h2⟩, hz3⟩
      · push Not at h2
        exact Or.inr ⟨hz1, abs_le.2 ⟨h2, hz2.le.trans (by positivity)⟩⟩
    have h3 := (measureReal_mono hsub (hbfin _ (union_subset (fun z hz => hz.1.1) fun z hz => hz.1))).trans (measureReal_union_le _ _)
    linarith [h1.1]
  · have hsub : {z | z ∈ ball x r ∧ 0 ≤ inner ℝ (z - x) (‖c‖⁻¹ • c)} ∩ A ⊆
        ({z | z ∈ ball x r ∧ κ * r < inner ℝ (z - x) (‖c‖⁻¹ • c)} ∩ A) ∪
          {z | z ∈ ball x r ∧ |inner ℝ (z - x) (‖c‖⁻¹ • c)| ≤ κ * r} := by
      rintro z ⟨⟨hz1, hz2⟩, hz3⟩
      by_cases h2 : κ * r < inner ℝ (z - x) (‖c‖⁻¹ • c)
      · exact Or.inl ⟨⟨hz1, h2⟩, hz3⟩
      · push Not at h2
        have : 0 ≤ κ * r := by positivity
        exact Or.inr ⟨hz1, abs_le.2 ⟨by linarith, h2⟩⟩
    have h3 := (measureReal_mono hsub (hbfin _ (union_subset (fun z hz => hz.1.1) fun z hz => hz.1))).trans (measureReal_union_le _ _)
    linarith [h1.2]
lemma blow (h : PointData G m A g x c) {τ : Pl} (hτ : IsFrame τ (‖c‖⁻¹ • c)) {ψ : Pl → ℝ} (hψ : IsTest (ball 0 2) ψ)
    (h1 : ∀ z, |ψ z| ≤ 1) {η : ℝ} (hη : 0 < η) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |‖c‖ * (∫ z, scal ψ x r z ∂m) - r * ∫ t : ℝ, ψ (t • τ)| ≤ η * r := by
  obtain ⟨L, hL1, hL⟩ := exists_fderiv_bound hψ
  obtain ⟨K₁, hK₁, hup⟩ := h.upper
  have hL0 : 0 < L := by linarith
  filter_upwards [self_mem_nhdsWithin, ev_scale h.ev_subset two_pos, ev_scale hup two_pos,
    ev_scale (h.osc_le (ε := η / (4 * K₁)) (by positivity)) two_pos,
    ev_scale (h.halves (η := η / (16 * L)) (by positivity)) two_pos] with r hr hG h2 h3 h4
  have hr : 0 < r := hr
  set ν := ‖c‖⁻¹ • c with hν
  have ht := scal_test hψ x hr
  have e1 := h.flux_scal hψ h1 hr hG
  have e2 : ∫ z in closedBall x (2 * r), ‖g z - c‖ ∂m ≤ η / 2 * r := by
    calc _ ≤ η / (4 * K₁) * (K₁ * (2 * r)) := h3.trans (by gcongr)
      _ = _ := by field_simp; ring
  set H : Set Pl := {z | inner ℝ (z - x) ν < 0} with hH
  have hHm : MeasurableSet H := measurableSet_lt (measurable_level x ν) measurable_const
  have e3 : ∫ z in H, fderiv ℝ (scal ψ x r) z ν = r * ∫ t : ℝ, ψ (t • τ) := by
    rw [hτ.flux_half ht x]
    have e4 : ∀ t : ℝ, scal ψ x r (x + t • τ) = (fun s : ℝ => ψ (s • τ)) (r⁻¹ * t) := fun t => by
      simp only [scal]
      rw [add_sub_cancel_left, smul_smul]
    simp_rw [e4]
    rw [Measure.integral_comp_inv_mul_left (fun s : ℝ => ψ (s • τ)) r, abs_of_pos hr, smul_eq_mul]
  have hi := ht.integrable_fderiv_apply ν
  have e5 := integral_inter_add_sdiff (s := A) hHm hi.integrableOn
  have e6 := integral_inter_add_sdiff (s := H) h.meas hi.integrableOn
  rw [inter_comm] at e6
  have f1 := setIntegral_scal_le hψ hL x hr h.norm_dir (A \ H)
  have f2 := setIntegral_scal_le hψ hL x hr h.norm_dir (H \ A)
  have hbfin : ∀ S : Set Pl, S ⊆ ball x (2 * r) → volume S ≠ ⊤ := fun S hS => ((measure_mono hS).trans_lt measure_ball_lt_top).ne
  have g1 : volume.real (ball x (2 * r) ∩ (A \ H)) ≤ η / (16 * L) * (2 * r) ^ 2 := by
    refine (measureReal_mono ?_ (hbfin _ fun z (hz : z ∈ {z | z ∈ ball x (2 * r) ∧ 0 ≤ inner ℝ (z - x) ν} ∩ A) => hz.1.1)).trans h4.2
    rintro z ⟨hz1, hz2, hz3⟩
    exact ⟨⟨hz1, not_lt.1 hz3⟩, hz2⟩
  have g2 : volume.real (ball x (2 * r) ∩ (H \ A)) ≤ η / (16 * L) * (2 * r) ^ 2 := by
    refine (measureReal_mono ?_ (hbfin _ fun z (hz : z ∈ {z | z ∈ ball x (2 * r) ∧ inner ℝ (z - x) ν < 0} \ A) => hz.1.1)).trans h4.1
    rintro z ⟨hz1, hz2, hz3⟩
    exact ⟨⟨hz1, hz2⟩, hz3⟩
  have hLr : 0 ≤ L / r := by positivity
  have g3 : L / r * (η / (16 * L) * (2 * r) ^ 2) = η / 4 * r := by field_simp; ring
  have g1' := (f1.trans (mul_le_mul_of_nonneg_left g1 hLr)).trans g3.le
  have g2' := (f2.trans (mul_le_mul_of_nonneg_left g2 hLr)).trans g3.le
  rw [e3] at e6
  rw [← hν] at e1 g1' g2'
  rw [abs_le] at e1 g1' g2' ⊢
  constructor <;> linarith [e1.1, e1.2, g1'.1, g1'.2, g2'.1, g2'.2]
theorem flatAt (h : PointData G m A g x c) : FlatAt m x c := by
  have hc := h.norm_pos
  obtain ⟨τ, hτ⟩ := exists_frame h.norm_dir
  have hline : ∀ ψ : Pl → ℝ, Continuous ψ → HasCompactSupport ψ → Integrable fun t : ℝ => ψ (t • τ) := by
    intro ψ hψ hψc
    refine (hψ.comp (continuous_id.smul continuous_const)).integrable_of_hasCompactSupport ?_
    obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
    refine image_eq_zero_of_notMem_tsupport (f := ψ) fun hmem => ht ?_
    have := hR hmem
    rw [mem_closedBall, dist_zero_right] at this
    change ‖t • τ‖ ≤ R at this
    rw [norm_smul, hτ.norm_left, mul_one] at this
    exact abs_le.1 this
  have hnt : ∀ t : ℝ, ‖t • τ‖ = |t| := fun t => by rw [norm_smul, hτ.norm_left, mul_one, Real.norm_eq_abs]
  have hmass : ∀ r, 0 < r → ∀ ψ : Pl → ℝ, IsTest (ball 0 2) ψ → ∀ S T : Set Pl, MeasurableSet S → MeasurableSet T →
      (∀ z, S.indicator (fun _ => (1 : ℝ)) z ≤ scal ψ x r z) → (∀ z, scal ψ x r z ≤ T.indicator (fun _ => (1 : ℝ)) z) →
      m.real S ≤ ∫ z, scal ψ x r z ∂m ∧ ∫ z, scal ψ x r z ∂m ≤ m.real T := by
    intro r hr ψ hψ S T hS hT h1 h2
    have e : ∀ B : Set Pl, MeasurableSet B → ∫ z, B.indicator (fun _ => (1 : ℝ)) z ∂m = m.real B := fun B hB => by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    have hi := (scal_test hψ x hr).integrable m
    rw [← e S hS, ← e T hT]
    exact ⟨integral_mono ((integrable_const (1 : ℝ)).indicator hS) hi h1, integral_mono hi ((integrable_const (1 : ℝ)).indicator hT) h2⟩
  have hsc : ∀ r, 0 < r → ∀ z : Pl, ‖r⁻¹ • (z - x)‖ = dist z x / r := fun r hr z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, dist_eq_norm]
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := min (1 / 2) (‖c‖ * ε / 4) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ2 : δ ≤ ‖c‖ * ε / 4 := min_le_right _ _
    obtain ⟨ψ, hψ, p0, p1, pK⟩ := exists_test_one (isCompact_closedBall (0 : Pl) 1) (isOpen_ball (x := (0 : Pl)) (ε := 1 + δ))
      (closedBall_subset_ball (by linarith))
    obtain ⟨χ, hχ, q0, q1, qK⟩ := exists_test_one (isCompact_closedBall (0 : Pl) (1 - δ)) (isOpen_ball (x := (0 : Pl)) (ε := 1))
      (closedBall_subset_ball (by linarith))
    have hψ2 : IsTest (ball 0 2) ψ := hψ.mono (ball_subset_ball (by linarith))
    have hχ2 : IsTest (ball 0 2) χ := hχ.mono (ball_subset_ball (by norm_num))
    have hIψ : ∫ t : ℝ, ψ (t • τ) ≤ 2 * (1 + δ) := by
      calc ∫ t : ℝ, ψ (t • τ) ≤ ∫ t : ℝ, (Icc (-(1 + δ)) (1 + δ)).indicator (fun _ => (1 : ℝ)) t := by
            refine integral_mono (hline ψ hψ.cont hψ.compact)
              ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))) fun t => ?_
            by_cases ht : t ∈ Icc (-(1 + δ)) (1 + δ)
            · simp only [indicator_of_mem ht]
              exact p1 _
            · simp only [indicator_of_notMem ht]
              refine (hψ.eq_zero fun hmem => ht ?_).le
              rw [mem_ball, dist_zero_right, hnt] at hmem
              exact abs_le.1 hmem.le
        _ = 2 * (1 + δ) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            ring
    have hIχ : 2 * (1 - δ) ≤ ∫ t : ℝ, χ (t • τ) := by
      calc 2 * (1 - δ) = ∫ t : ℝ, (Icc (-(1 - δ)) (1 - δ)).indicator (fun _ => (1 : ℝ)) t := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            ring
        _ ≤ ∫ t : ℝ, χ (t • τ) := by
            refine integral_mono ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)))
              (hline χ hχ.cont hχ.compact) fun t => ?_
            by_cases ht : t ∈ Icc (-(1 - δ)) (1 - δ)
            · simp only [indicator_of_mem ht]
              refine (qK _ ?_).ge
              rw [mem_closedBall, dist_zero_right, hnt]
              exact abs_le.2 ht
            · simp only [indicator_of_notMem ht]
              exact q0 _
    filter_upwards [self_mem_nhdsWithin, h.blow hτ hψ2 (fun z => by rw [abs_of_nonneg (p0 z)]; exact p1 z) (η := δ) hδ0,
      h.blow hτ hχ2 (fun z => by rw [abs_of_nonneg (q0 z)]; exact q1 z) (η := δ) hδ0] with r hr b1 b2
    have hr : 0 < r := hr
    have m1 := (hmass r hr ψ hψ2 (closedBall x r) univ isClosed_closedBall.measurableSet MeasurableSet.univ (fun z => by
      by_cases hz : z ∈ closedBall x r
      · rw [indicator_of_mem hz]
        refine (pK _ ?_).ge
        rw [mem_closedBall, dist_zero_right, hsc r hr, div_le_one hr]
        exact hz
      · rw [indicator_of_notMem hz]
        exact p0 _) (fun z => by rw [indicator_of_mem (mem_univ z)]; exact p1 _)).1
    have m2 := (hmass r hr χ hχ2 ∅ (closedBall x r) MeasurableSet.empty isClosed_closedBall.measurableSet
      (fun z => by rw [indicator_of_notMem (notMem_empty z)]; exact q0 _) (fun z => by
      by_cases hz : z ∈ closedBall x r
      · rw [indicator_of_mem hz]
        exact q1 _
      · rw [indicator_of_notMem hz]
        refine (hχ.eq_zero fun hmem => hz ?_).le
        rw [mem_ball, dist_zero_right, hsc r hr, div_lt_one hr] at hmem
        exact hmem.le)).2
    have n1 := mul_le_mul_of_nonneg_left m1 hc.le
    have n2 := mul_le_mul_of_nonneg_left m2 hc.le
    have n3 := mul_le_mul_of_nonneg_left hIψ hr.le
    have n4 := mul_le_mul_of_nonneg_left hIχ hr.le
    rw [abs_le] at b1 b2
    set M := m.real (closedBall x r) with hM
    have u1 : ‖c‖ * M ≤ (2 + 3 * δ) * r := by linarith [b1.2]
    have u2 : (2 - 3 * δ) * r ≤ ‖c‖ * M := by linarith [b2.1]
    have e1 : M / (2 * r) - 1 / ‖c‖ = (‖c‖ * M - 2 * r) / (2 * r * ‖c‖) := by field_simp
    rw [Real.dist_eq, e1, abs_div, abs_of_pos (show 0 < 2 * r * ‖c‖ by positivity), div_lt_iff₀ (by positivity)]
    have u3 : |‖c‖ * M - 2 * r| ≤ 3 * δ * r := abs_le.2 ⟨by linarith, by linarith⟩
    refine lt_of_le_of_lt u3 ?_
    have u4 := mul_le_mul_of_nonneg_right hδ2 hr.le
    have u5 : 0 < ‖c‖ * ε * r := by positivity
    linarith
  · intro k hk
    set ν := ‖c‖⁻¹ • c with hν
    have hcont : Continuous fun z : Pl => |inner ℝ z ν| := (continuous_id.inner continuous_const).abs
    have hKc : IsCompact (closedBall (0 : Pl) 1 ∩ {z | k ≤ |inner ℝ z ν|}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hcont)
    have hUo : IsOpen (ball (0 : Pl) 2 ∩ {z | 0 < |inner ℝ z ν|}) := isOpen_ball.inter (isOpen_lt continuous_const hcont)
    obtain ⟨ψ, hψ, p0, p1, pK⟩ := exists_test_one hKc hUo fun z hz => ⟨closedBall_subset_ball (by norm_num) hz.1, hk.trans_le hz.2⟩
    have hψ2 : IsTest (ball 0 2) ψ := hψ.mono inter_subset_left
    have hI : ∫ t : ℝ, ψ (t • τ) = 0 := by
      have : ∀ t : ℝ, ψ (t • τ) = 0 := fun t => hψ.eq_zero fun hmem => by
        have h3 : 0 < |inner ℝ (t • τ) ν| := hmem.2
        rw [real_inner_smul_left, hτ.orth, mul_zero, abs_zero] at h3
        exact lt_irrefl _ h3
      simp [this]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      h.blow hτ hψ2 (fun z => by rw [abs_of_nonneg (p0 z)]; exact p1 z) (η := ‖c‖ * ε / 2) (by positivity)] with r hr b1
    have hr : 0 < r := hr
    have hSm1 : MeasurableSet {z : Pl | k * r ≤ |inner ℝ (z - x) ν|} :=
      (isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const).abs).measurableSet
    have hSm : MeasurableSet {z | z ∈ closedBall x r ∧ k * r ≤ |inner ℝ (z - x) ν|} :=
      isClosed_closedBall.measurableSet.inter hSm1
    have m1 := (hmass r hr ψ hψ2 _ univ hSm MeasurableSet.univ (fun z => by
      by_cases hz : z ∈ {z | z ∈ closedBall x r ∧ k * r ≤ |inner ℝ (z - x) ν|}
      · rw [indicator_of_mem hz]
        refine (pK _ ⟨?_, ?_⟩).ge
        · rw [mem_closedBall, dist_zero_right, hsc r hr, div_le_one hr]
          exact hz.1
        · change k ≤ |inner ℝ (r⁻¹ • (z - x)) ν|
          rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_eq_div, le_div_iff₀ hr]
          exact hz.2
      · rw [indicator_of_notMem hz]
        exact p0 _) (fun z => by rw [indicator_of_mem (mem_univ z)]; exact p1 _)).1
    rw [hI, mul_zero, sub_zero, abs_le] at b1
    have n1 := mul_le_mul_of_nonneg_left m1 hc.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hr]
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt (n1.trans b1.2) ?_) hc.le
    have : 0 < ‖c‖ * ε * r := by positivity
    linarith
end PointData
end E99Hoop.Dens
end

section -- E99Hoop.Delaunay.Middle
open scoped EuclideanGeometry
open Real Set
namespace E99Hoop
noncomputable section
def GenDir (Y : Finset R2d) (d : R2d) : Prop := ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → cross d (q - p) ≠ 0
theorem GenDir.neg {Y : Finset R2d} {d : R2d} (h : GenDir Y d) : GenDir Y (-d) := by
  intro p hp q hq hne h0
  apply h p hp q hq hne
  simp only [cross, PiLp.neg_apply, PiLp.sub_apply] at h0 ⊢
  linarith
theorem exists_genDir (Y : Finset R2d) {U : Set R2d} (hU : IsOpen U) (hne : U.Nonempty) : ∃ d ∈ U, GenDir Y d := by
  classical
  have h2 : Dense (⋂ t ∈ {t : R2d × R2d | t ∈ Y ×ˢ Y ∧ t.1 ≠ t.2}, {z | ori 0 (t.2 - t.1) z ≠ 0}) := by
    refine dense_biInter_of_isOpen (fun t _ => ?_) ?_ (fun t ht => dense_ori_ne (sub_ne_zero.2 ht.2.symm).symm)
    · exact isOpen_ne_fun (continuous_ori _ _) continuous_const
    · exact ((Y ×ˢ Y).countable_toSet).mono fun t ht => Finset.mem_coe.2 ht.1
  obtain ⟨d, hdU, hd⟩ := dense_iff_inter_open.1 h2 U hU hne
  simp only [mem_iInter] at hd
  refine ⟨d, hdU, fun p hp q hq hpq h0 => ?_⟩
  refine hd (p, q) ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩ ?_
  rw [cross_swap] at h0
  simpa [ori] using h0
def Enters (T : Finset R2d) (v d : R2d) : Prop := ∃ p q, TriOf T v p q ∧ 0 < cross (p - v) d ∧ 0 < cross d (q - v)
theorem Enters.mem {T : Finset R2d} {v d : R2d} (h : Enters T v d) : v ∈ T := by
  obtain ⟨p, q, h, -⟩ := h
  exact h.ha
theorem cross_neg_left (d v : R2d) : cross (-d) v = -cross d v := by
  simp only [cross, PiLp.neg_apply]
  ring
theorem cross_neg_right (d v : R2d) : cross d (-v) = -cross d v := by
  simp only [cross, PiLp.neg_apply]
  ring
theorem Enters.exists_interior {T : Finset R2d} {v d : R2d} (h : Enters T v d) :
    ∃ η > 0, ∀ t : ℝ, 0 < t → t ≤ η → v + t • d ∈ interior (convexHull ℝ (T : Set R2d)) := by
  obtain ⟨p, q, hT, h1, h2⟩ := h
  have h3 : 0 < ori p q v := by rw [ori_rotate]; exact hT.2
  obtain ⟨η, hη, hmv⟩ := exists_move (isOpen_ori_pos p q) (z := v) h3 d
  refine ⟨η, hη, fun t ht0 ht => hT.mem_int.2 ⟨?_, hmv t (by rwa [abs_of_pos ht0]), ?_⟩⟩
  · rw [ori_add_smul, ori_left, zero_add]
    exact mul_pos ht0 h1
  · rw [ori_add_smul, ori_right, zero_add]
    refine mul_pos ht0 ?_
    have : cross (v - q) d = cross d (q - v) := by
      simp only [cross, PiLp.sub_apply]
      ring
    rw [this]
    exact h2
theorem enters_iff {T : Finset R2d} {a b c d : R2d} (h : TriOf T a b c) :
    Enters T a d ↔ cross d (b - a) < 0 ∧ cross d (a - c) < 0 := by
  have e1 : cross (b - a) d = -cross d (b - a) := cross_swap _ _
  have e2 : cross d (c - a) = -cross d (a - c) := by
    simp only [cross, PiLp.sub_apply]
    ring
  constructor
  · rintro ⟨p, q, hT, h1, h2⟩
    have hp := h.mem_iff.1 hT.hb
    have hq := h.mem_iff.1 hT.hc
    obtain ⟨n1, n2, n3⟩ := ne_of_ori_pos hT.2
    have hpq : p = b ∧ q = c := by
      have h3 := hT.2
      have h4 := h.2
      rcases hp with e | e | e
      · exact absurd e.symm n1
      · rcases hq with e' | e' | e'
        · exact absurd e' n3
        · exact absurd (e.trans e'.symm) n2
        · exact ⟨e, e'⟩
      · rcases hq with e' | e' | e'
        · exact absurd e' n3
        · exfalso
          rw [e, e', ori_swap, ori_rotate'] at h3
          linarith
        · exact absurd (e.trans e'.symm) n2
    obtain ⟨rfl, rfl⟩ := hpq
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨b, c, h, by rw [e1]; linarith, by rw [e2]; linarith⟩
theorem exists_enters {Y T : Finset R2d} {a b c d : R2d} (h : TriOf T a b c) (hT : T ⊆ Y) (hd : GenDir Y d) :
    ∃ v, (Enters T v d ∧ (∀ w, Enters T w d → w = v) ∧ ∀ w, ¬ Enters T w (-d)) ∨
      (Enters T v (-d) ∧ (∀ w, Enters T w (-d) → w = v) ∧ ∀ w, ¬ Enters T w d) := by
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  have hA := hd a (hT h.ha) b (hT h.hb) hab
  have hB := hd b (hT h.hb) c (hT h.hc) hbc
  have hC := hd c (hT h.hc) a (hT h.ha) hca
  have hsum : cross d (b - a) + cross d (c - b) + cross d (a - c) = 0 := by
    simp only [cross, PiLp.sub_apply]
    ring
  have ea := enters_iff (d := d) h
  have eb := enters_iff (d := d) h.rotate
  have ec := enters_iff (d := d) h.rotate.rotate
  have ea' := enters_iff (d := -d) h
  have eb' := enters_iff (d := -d) h.rotate
  have ec' := enters_iff (d := -d) h.rotate.rotate
  simp only [cross_neg_left, neg_lt_zero] at ea' eb' ec'
  have hw : ∀ w e, Enters T w e → w = a ∨ w = b ∨ w = c := fun w e he => h.mem_iff.1 he.mem
  generalize cross d (b - a) = A at *
  generalize cross d (c - b) = B at *
  generalize cross d (a - c) = C at *
  have uniq : ∀ (e : R2d) (v : R2d), (Enters T a e → a = v) → (Enters T b e → b = v) → (Enters T c e → c = v) →
      ∀ w, Enters T w e → w = v := by
    intro e v h1 h2 h3 w hwe
    rcases hw w e hwe with rfl | rfl | rfl
    · exact h1 hwe
    · exact h2 hwe
    · exact h3 hwe
  have none : ∀ e : R2d, ¬ Enters T a e → ¬ Enters T b e → ¬ Enters T c e → ∀ w, ¬ Enters T w e := by
    intro e h1 h2 h3 w hwe
    rcases hw w e hwe with rfl | rfl | rfl
    · exact h1 hwe
    · exact h2 hwe
    · exact h3 hwe
  rcases lt_or_gt_of_ne hA with A0 | A0 <;> rcases lt_or_gt_of_ne hB with B0 | B0 <;> rcases lt_or_gt_of_ne hC with C0 | C0
  · linarith
  · refine ⟨b, Or.inl ⟨eb.2 ⟨B0, A0⟩, uniq _ _ (fun k => ?_) (fun _ => rfl) (fun k => ?_), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(ea.1 k).2]
    · linarith [(ec.1 k).1]
    · linarith [(ea'.1 k).1]
    · linarith [(eb'.1 k).1]
    · linarith [(ec'.1 k).2]
  · refine ⟨a, Or.inl ⟨ea.2 ⟨A0, C0⟩, uniq _ _ (fun _ => rfl) (fun k => ?_) (fun k => ?_), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(eb.1 k).1]
    · linarith [(ec.1 k).2]
    · linarith [(ea'.1 k).1]
    · linarith [(eb'.1 k).2]
    · linarith [(ec'.1 k).1]
  · refine ⟨c, Or.inr ⟨ec'.2 ⟨C0, B0⟩, uniq _ _ (fun k => ?_) (fun k => ?_) (fun _ => rfl), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(ea'.1 k).1]
    · linarith [(eb'.1 k).2]
    · linarith [(ea.1 k).2]
    · linarith [(eb.1 k).1]
    · linarith [(ec.1 k).1]
  · refine ⟨c, Or.inl ⟨ec.2 ⟨C0, B0⟩, uniq _ _ (fun k => ?_) (fun k => ?_) (fun _ => rfl), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(ea.1 k).1]
    · linarith [(eb.1 k).2]
    · linarith [(ea'.1 k).2]
    · linarith [(eb'.1 k).1]
    · linarith [(ec'.1 k).1]
  · refine ⟨a, Or.inr ⟨ea'.2 ⟨A0, C0⟩, uniq _ _ (fun _ => rfl) (fun k => ?_) (fun k => ?_), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(eb'.1 k).1]
    · linarith [(ec'.1 k).2]
    · linarith [(ea.1 k).1]
    · linarith [(eb.1 k).2]
    · linarith [(ec.1 k).1]
  · refine ⟨b, Or.inr ⟨eb'.2 ⟨B0, A0⟩, uniq _ _ (fun k => ?_) (fun _ => rfl) (fun k => ?_), none _ (fun k => ?_) (fun k => ?_) (fun k => ?_)⟩⟩
    · linarith [(ea'.1 k).2]
    · linarith [(ec'.1 k).1]
    · linarith [(ea.1 k).1]
    · linarith [(eb.1 k).1]
    · linarith [(ec.1 k).2]
  · linarith
namespace IsDelaunay
variable {Y : Finset R2d} {𝒯 𝒮 : Finset (Finset R2d)} {d : R2d}
theorem enters_unique (h : IsDelaunay Y 𝒯) {S T : Finset R2d} (hS : S ∈ 𝒯) (hT : T ∈ 𝒯) {v d : R2d} (h1 : Enters S v d)
    (h2 : Enters T v d) : S = T := by
  obtain ⟨η, hη, k1⟩ := h1.exists_interior
  obtain ⟨θ, hθ, k2⟩ := h2.exists_interior
  exact h.eq_of_inter hS hT ⟨v + min η θ • d, k1 _ (lt_min hη hθ) (min_le_left _ _), k2 _ (lt_min hη hθ) (min_le_right _ _)⟩
open Classical in
def ent (Y : Finset R2d) (𝒮 : Finset (Finset R2d)) (d : R2d) : Finset R2d := Y.filter fun v => ∃ T ∈ 𝒮, Enters T v d
theorem mem_ent {v : R2d} : v ∈ ent Y 𝒮 d ↔ v ∈ Y ∧ ∃ T ∈ 𝒮, Enters T v d := by
  classical
  exact Finset.mem_filter
theorem card_eq_sum (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hd : GenDir Y d) :
    𝒮.card = (ent Y 𝒮 d).card + (ent Y 𝒮 (-d)).card := by
  classical
  have key : ∀ e : R2d, (∀ T ∈ 𝒮, ∀ v w, Enters T v e → Enters T w e → v = w) →
      (𝒮.filter fun T => ∃ v, Enters T v e).card = (ent Y 𝒮 e).card := by
    intro e hu
    choose! f hf using fun (T : Finset R2d) (hT : ∃ v, Enters T v e) => hT
    refine Finset.card_bij (fun T _ => f T) ?_ ?_ ?_
    · intro T hT
      obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
      exact mem_ent.2 ⟨(h.dtri (h𝒮 hT1)).sub (hf T hT2).mem, T, hT1, hf T hT2⟩
    · intro S hS T hT hST
      obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
      obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
      have h1 := hf S hS2
      have h2 := hf T hT2
      rw [hST] at h1
      exact h.enters_unique (h𝒮 hS1) (h𝒮 hT1) h1 h2
    · intro v hv
      obtain ⟨-, T, hT, hTv⟩ := mem_ent.1 hv
      exact ⟨T, Finset.mem_filter.2 ⟨hT, v, hTv⟩, hu T hT _ _ (hf T ⟨v, hTv⟩) hTv⟩
  have hex : ∀ T ∈ 𝒮, ∃ v, (Enters T v d ∧ (∀ w, Enters T w d → w = v) ∧ ∀ w, ¬ Enters T w (-d)) ∨
      (Enters T v (-d) ∧ (∀ w, Enters T w (-d) → w = v) ∧ ∀ w, ¬ Enters T w d) := by
    intro T hT
    obtain ⟨a, b, c, h1⟩ := h.exists_triOf (h𝒮 hT)
    exact exists_enters h1 (h.dtri (h𝒮 hT)).sub hd
  rw [← key d, ← key (-d), ← Finset.card_filter_add_card_filter_not (s := 𝒮) (fun T => ∃ v, Enters T v d)]
  · congr 2
    apply Finset.filter_congr
    intro T hT
    obtain ⟨v, ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩⟩ := hex T hT
    · exact ⟨fun h' => absurd ⟨v, h1⟩ h', fun ⟨w, hw⟩ => absurd hw (h3 w)⟩
    · exact ⟨fun _ => ⟨v, h1⟩, fun _ ⟨w, hw⟩ => h3 w hw⟩
  · intro T hT v w hv hw
    obtain ⟨u, ⟨-, -, h3⟩ | ⟨-, h2, -⟩⟩ := hex T hT
    · exact absurd hv (h3 v)
    · rw [h2 v hv, h2 w hw]
  · intro T hT v w hv hw
    obtain ⟨u, ⟨-, h2, -⟩ | ⟨-, -, h3⟩⟩ := hex T hT
    · rw [h2 v hv, h2 w hw]
    · exact absurd hv (h3 v)
theorem card_le_local (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hd : GenDir Y d) {V W₁ W₂ : Finset R2d}
    (h1 : ∀ T ∈ 𝒮, ∀ v, Enters T v d → v ∈ V ∨ v ∈ W₁) (h2 : ∀ T ∈ 𝒮, ∀ v, Enters T v (-d) → v ∈ V ∨ v ∈ W₂) :
    𝒮.card ≤ 2 * V.card + W₁.card + W₂.card := by
  classical
  rw [h.card_eq_sum h𝒮 hd]
  have k1 : (ent Y 𝒮 d).card ≤ V.card + W₁.card := by
    refine (Finset.card_le_card (t := V ∪ W₁) fun v hv => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨-, T, hT, hTv⟩ := mem_ent.1 hv
    exact Finset.mem_union.2 (h1 T hT v hTv)
  have k2 : (ent Y 𝒮 (-d)).card ≤ V.card + W₂.card := by
    refine (Finset.card_le_card (t := V ∪ W₂) fun v hv => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨-, T, hT, hTv⟩ := mem_ent.1 hv
    exact Finset.mem_union.2 (h2 T hT v hTv)
  omega
theorem local_le_card (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hd : GenDir Y d) {V₁ V₂ : Finset R2d}
    (h1 : ∀ v ∈ V₁, ∃ T ∈ 𝒮, Enters T v d) (h2 : ∀ v ∈ V₂, ∃ T ∈ 𝒮, Enters T v (-d)) : V₁.card + V₂.card ≤ 𝒮.card := by
  rw [h.card_eq_sum h𝒮 hd]
  refine add_le_add (Finset.card_le_card fun v hv => ?_) (Finset.card_le_card fun v hv => ?_)
  · obtain ⟨T, hT, hTv⟩ := h1 v hv
    exact mem_ent.2 ⟨(h.dtri (h𝒮 hT)).sub hTv.mem, T, hT, hTv⟩
  · obtain ⟨T, hT, hTv⟩ := h2 v hv
    exact mem_ent.2 ⟨(h.dtri (h𝒮 hT)).sub hTv.mem, T, hT, hTv⟩
theorem exists_enters_iff (h : IsDelaunay Y 𝒯) (hd : GenDir Y d) {v : R2d} (hv : v ∈ Y) :
    (∃ T ∈ 𝒯, Enters T v d) ↔ ∃ t : ℝ, 0 < t ∧ v + t • d ∈ convexHull ℝ (Y : Set R2d) := by
  classical
  constructor
  · rintro ⟨T, hT, hTv⟩
    obtain ⟨η, hη, k⟩ := hTv.exists_interior
    exact ⟨η, hη, convexHull_mono (by exact_mod_cast (h.dtri hT).sub) (interior_subset (k η hη le_rfl))⟩
  · rintro ⟨t₀, ht₀, hmem⟩
    have hWc : IsClosed (⋃ T ∈ 𝒯.filter (fun T => v ∉ T), convexHull ℝ (T : Set R2d)) :=
      (𝒯.filter _).finite_toSet.isClosed_biUnion fun T _ => T.finite_toSet.isClosed_convexHull ℝ
    have hvW : v ∈ (⋃ T ∈ 𝒯.filter (fun T => v ∉ T), convexHull ℝ (T : Set R2d))ᶜ := by
      intro hx
      obtain ⟨T, hT, hvT⟩ := mem_iUnion₂.1 hx
      obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
      exact hT2 ((h.dtri hT1).corner_of_mem hv hvT)
    obtain ⟨η, hη, hmv⟩ := exists_move hWc.isOpen_compl hvW d
    set t := min η t₀ with ht
    have t0 : 0 < t := lt_min hη ht₀
    have hw := hmv t (by rw [abs_of_pos t0]; exact min_le_left _ _)
    have hwY : v + t • d ∈ convexHull ℝ (Y : Set R2d) := by
      have e : v + t • d = (1 - t / t₀) • v + (t / t₀) • (v + t₀ • d) := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ ht₀.ne']
        module
      rw [e]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.2 hv)) hmem
        (sub_nonneg.2 ((div_le_one ht₀).2 (min_le_right _ _))) (by positivity) (by ring)
    rw [← h.cover] at hwY
    obtain ⟨T, hT, hwT⟩ := mem_iUnion₂.1 hwY
    have hvT : v ∈ T := by
      by_contra hvT
      exact hw (mem_iUnion₂.2 ⟨T, Finset.mem_filter.2 ⟨hT, hvT⟩, hwT⟩)
    obtain ⟨a, b, c, hT0⟩ := h.exists_triOf hT
    obtain ⟨p, q, hT1⟩ := exists_triOf_first hT0 hvT
    obtain ⟨n1, -, n3⟩ := ne_of_ori_pos hT1.2
    obtain ⟨k1, -, k3⟩ := hT1.mem_hull.1 hwT
    rw [ori_add_smul, ori_left, zero_add] at k1
    rw [ori_add_smul, ori_right, zero_add] at k3
    have g1 := hd v hv p ((h.dtri hT).sub hT1.hb) n1
    have g3 := hd v hv q ((h.dtri hT).sub hT1.hc) n3.symm
    have e1 : cross (p - v) d = -cross d (p - v) := cross_swap _ _
    have e3 : cross (v - q) d = cross d (q - v) := by
      simp only [cross, PiLp.sub_apply]
      ring
    refine ⟨T, hT, p, q, hT1, ?_, ?_⟩
    · refine (nonneg_of_mul_nonneg_right k1 t0).lt_of_ne ?_
      rw [e1]
      exact (neg_ne_zero.2 g1).symm
    · rw [← e3]
      refine (nonneg_of_mul_nonneg_right k3 t0).lt_of_ne ?_
      rw [e3]
      exact g3.symm
end IsDelaunay
end
end E99Hoop
end

section -- E99Hoop.Lattice.Law
open Real
namespace E99Hoop.Lat
noncomputable section
structure Sy (g : ℝ → ℂ) (B L : ℝ) : Prop where
  bd : ∀ δ, ‖g δ‖ ≤ B
  lip : ∀ δ δ', ‖g δ - g δ'‖ ≤ L * |δ - δ'|
  van : ∀ δ, chi δ = 0 → g δ = 0
theorem Sy.B0 {g : ℝ → ℂ} {B L : ℝ} (h : Sy g B L) : 0 ≤ B := (norm_nonneg _).trans (h.bd 0)
theorem Sy.L0 {g : ℝ → ℂ} {B L : ℝ} (h : Sy g B L) : 0 ≤ L := by
  have := (norm_nonneg _).trans (h.lip 1 0)
  simpa using this
def LipZ (Z : ℝ) : Prop := 0 ≤ Z ∧ ∀ (δ δ' : ℝ) (k : Fin 3), ‖zt δ k - zt δ' k‖ ≤ Z * |δ - δ'|
theorem Sy.mulLip {g f : ℝ → ℂ} {B L A F : ℝ} (h : Sy g B L) (hA : ∀ δ, ‖f δ‖ ≤ A) (hF : ∀ δ δ', ‖f δ - f δ'‖ ≤ F * |δ - δ'|) :
    Sy (fun δ => f δ * g δ) (A * B) (A * L + F * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine ⟨fun δ => ?_, fun δ δ' => ?_, fun δ hδ => by rw [h.van δ hδ, mul_zero]⟩
  · rw [norm_mul]
    exact mul_le_mul (hA δ) (h.bd δ) (norm_nonneg _) hA0
  · have e : f δ * g δ - f δ' * g δ' = f δ * (g δ - g δ') + (f δ - f δ') * g δ' := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (hA δ) (h.lip δ δ') (norm_nonneg _) hA0
    have h2 := mul_le_mul (hF δ δ') (h.bd δ') (norm_nonneg _) ((norm_nonneg _).trans (hF δ δ'))
    linarith
theorem Sy.mulZt {Z : ℝ} (hZ : LipZ Z) {g : ℝ → ℂ} {B L : ℝ} (h : Sy g B L) (k : Fin 3) : Sy (fun δ => zt δ k * g δ) B (L + Z * B) := by
  have := h.mulLip (f := fun δ => zt δ k) (A := 1) (F := Z) (fun δ => (norm_zt δ k).le) (fun δ δ' => hZ.2 δ δ' k)
  rwa [one_mul, one_mul] at this
theorem pow_zt_lip {Z : ℝ} (hZ : LipZ Z) (k : Fin 3) (t : ℕ) (δ δ' : ℝ) : ‖zt δ k ^ t - zt δ' k ^ t‖ ≤ t * Z * |δ - δ'| := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : zt δ k ^ (t + 1) - zt δ' k ^ (t + 1) = (zt δ k ^ t - zt δ' k ^ t) * zt δ k + zt δ' k ^ t * (zt δ k - zt δ' k) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_zt, norm_zt, one_pow, mul_one, one_mul]
    have := hZ.2 δ δ' k
    push_cast
    linarith
theorem geo_norm_le {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) (k : Fin 3) : ‖geo m δ k‖ ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [geo, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have h1 : ‖∑ t ∈ Finset.range m, zt δ k ^ t‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_zt]
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * m := by gcongr
    _ = 1 := by field_simp
theorem geo_lip {Z : ℝ} (hZ : LipZ Z) {m : ℕ} (hm : 1 ≤ m) (k : Fin 3) (δ δ' : ℝ) : ‖geo m δ k - geo m δ' k‖ ≤ m * Z * |δ - δ'| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hZ0 := hZ.1
  rw [geo, geo, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have h1 : ‖∑ t ∈ Finset.range m, (zt δ k ^ t - zt δ' k ^ t)‖ ≤ m * (m * Z * |δ - δ'|) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ t ∈ Finset.range m, ‖zt δ k ^ t - zt δ' k ^ t‖ ≤ m * Z * |δ - δ'| := by
      intro t ht
      have ht' : (t : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 ht).le
      refine (pow_zt_lip hZ k t δ δ').trans ?_
      gcongr
    refine (Finset.sum_le_sum this).trans ?_
    simp
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * (m * (m * Z * |δ - δ'|)) := by gcongr
    _ = _ := by field_simp
theorem Sy.mulGeo {Z : ℝ} (hZ : LipZ Z) {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℂ} {L : ℝ} (h : Sy g 1 L) (k : Fin 3) :
    Sy (fun δ => geo m δ k * g δ) 1 (L + m * Z) := by
  have := h.mulLip (f := fun δ => geo m δ k) (A := 1) (F := m * Z) (fun δ => geo_norm_le hm δ k) (geo_lip hZ hm k)
  rwa [one_mul, one_mul, mul_one] at this
def V (δ : G → ℝ) (u : Fin 3 → G → ℂ) (i : Fin 3) (g : ℝ → ℂ) : G → ℂ := fun n => g (δ n) * u i n
variable {D : ℝ} {δ : G → ℝ} {u : Fin 3 → G → ℂ} {μ : G → ℝ}
theorem V_step (hW : WaveData D δ u μ) {g : ℝ → ℂ} {B L : ℝ} (hg : Sy g B L) (i j : Fin 3) {n : G} (hn : n ∈ HX D) (hn' : n + E j ∈ HX D) :
    ‖V δ u i g (n + E j) - V δ u i (fun d => zt d (i - j) * g d) n‖ ≤ (L + B) * μ n := by
  have hμ := hW.nonneg n
  have hB := hg.B0
  have hL := hg.L0
  simp only [V]
  rcases hW.step n hn j hn' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hg.van _ h1, hg.van _ h2]
    simp
    positivity
  · have e : g (δ (n + E j)) * u i (n + E j) - zt (δ n) (i - j) * g (δ n) * u i n =
        (g (δ (n + E j)) - g (δ n)) * u i (n + E j) + g (δ n) * (u i (n + E j) - zt (δ n) (i - j) * u i n) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hW.unit, mul_one, add_mul]
    refine add_le_add ((hg.lip _ _).trans (mul_le_mul_of_nonneg_left h1 hL)) ?_
    exact mul_le_mul (hg.bd _) (h2 i) (norm_nonneg _) hB
theorem V_steps (hW : WaveData D δ u μ) {Z : ℝ} (hZ : LipZ Z) (i j : Fin 3) (n : G) (t : ℕ) (hn : ∀ s ≤ t, n + s • E j ∈ HX D) :
    ∀ {g : ℝ → ℂ} {B L : ℝ}, Sy g B L →
      ‖V δ u i g (n + t • E j) - V δ u i (fun d => zt d (i - j) ^ t * g d) n‖ ≤ ∑ s ∈ Finset.range t, (L + t * Z * B + B) * μ (n + s • E j) := by
  induction t with
  | zero => intro g B L _; simp [V]
  | succ t ih =>
    intro g B L hg
    have h1 := V_step hW hg i j (hn t (Nat.le_succ t)) (by
      have := hn (t + 1) le_rfl
      rwa [succ_nsmul, ← add_assoc] at this)
    have h2 := ih (fun s hs => hn s (hs.trans (Nat.le_succ t))) (hg.mulZt hZ (i - j))
    have hB := hg.B0
    have hL := hg.L0
    have hZ0 := hZ.1
    have e1 : n + (t + 1) • E j = n + t • E j + E j := by rw [succ_nsmul, ← add_assoc]
    have e2 : (fun d => zt d (i - j) ^ (t + 1) * g d) = fun d => zt d (i - j) ^ t * (zt d (i - j) * g d) := by
      funext d
      ring
    rw [e1, e2]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V δ u i (fun d => zt d (i - j) * g d) (n + t • E j)) _).trans ?_
    rw [Finset.sum_range_succ, add_comm]
    have c1 : (L + Z * B + t * Z * B + B) = (L + ((t + 1 : ℕ) : ℝ) * Z * B + B) := by push_cast; ring
    rw [c1] at h2
    refine add_le_add h2 (h1.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (hW.nonneg _)
    have : 0 ≤ ((t + 1 : ℕ) : ℝ) * Z * B := by positivity
    linarith
theorem sum_mu_le (hW : WaveData D δ u μ) (j : Fin 3) (s : ℕ) {r : ℝ} (h : r + 2 * s ≤ D) : ∑ n ∈ HX r, μ (n + s • E j) ≤ ∑ n ∈ HX D, μ n :=
  sum_shift_E hW.nonneg s j h
theorem L1_avg (hW : WaveData D δ u μ) {Z : ℝ} (hZ : LipZ Z) (i j : Fin 3) {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℂ} {L r e : ℝ} (hg : Sy g 1 L)
    (hr : r + 2 * m ≤ D) {ψ : G → ℂ} (hψ : L1 (ψ - V δ u i g) (r + 2 * m) ≤ e) :
    L1 (act (avg m j) ψ - V δ u i (fun d => geo m d (i - j) * g d)) r ≤ e + m * (L + m * Z + 1) * ∑ n ∈ HX D, μ n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL := hg.L0
  have hZ0 := hZ.1
  refine (L1_tri _ (act (avg m j) (V δ u i g)) _ _).trans (add_le_add ?_ ?_)
  · rw [← act_sub_right]
    exact (L1_act_avg hm _ _ _).trans hψ
  · set c := L + m * Z + 1 with hc
    have hc0 : 0 ≤ c := by positivity
    have key : ∀ n ∈ HX r, ‖(act (avg m j) (V δ u i g) - V δ u i (fun d => geo m d (i - j) * g d)) n‖ ≤
        ∑ s ∈ Finset.range m, c * μ (n + s • E j) := by
      intro n hn
      have hin : ∀ s ≤ m, n + s • E j ∈ HX D := fun s hs => by
        have hs' : (s : ℝ) ≤ m := by exact_mod_cast hs
        exact HX_mono (by linarith) (add_smul_E_mem hn s j)
      have e1 : (act (avg m j) (V δ u i g) - V δ u i (fun d => geo m d (i - j) * g d)) n =
          (1 / (m : ℂ)) * ∑ t ∈ Finset.range m, (V δ u i g (n + t • E j) - V δ u i (fun d => zt d (i - j) ^ t * g d) n) := by
        rw [Pi.sub_apply, act_avg, Finset.sum_sub_distrib, mul_sub]
        congr 1
        simp only [V, geo]
        rw [mul_assoc, mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [e1, norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have h1 : ‖∑ t ∈ Finset.range m, (V δ u i g (n + t • E j) - V δ u i (fun d => zt d (i - j) ^ t * g d) n)‖ ≤
          m * ∑ s ∈ Finset.range m, c * μ (n + s • E j) := by
        refine (norm_sum_le _ _).trans ?_
        have h2 : ∀ t ∈ Finset.range m, ‖V δ u i g (n + t • E j) - V δ u i (fun d => zt d (i - j) ^ t * g d) n‖ ≤
            ∑ s ∈ Finset.range m, c * μ (n + s • E j) := by
          intro t ht
          have ht' : t ≤ m := (Finset.mem_range.1 ht).le
          have ht'' : (t : ℝ) ≤ m := by exact_mod_cast ht'
          refine (V_steps hW hZ i j n t (fun s hs => hin s (hs.trans ht')) hg).trans ?_
          refine (Finset.sum_le_sum (g := fun s => c * μ (n + s • E j)) fun s _ => ?_).trans ?_
          · refine mul_le_mul_of_nonneg_right ?_ (hW.nonneg _)
            rw [hc]
            have : (t : ℝ) * Z ≤ m * Z := by gcongr
            linarith
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht') fun s _ _ => mul_nonneg hc0 (hW.nonneg _)
        refine (Finset.sum_le_sum h2).trans ?_
        simp
      calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * (m * ∑ s ∈ Finset.range m, c * μ (n + s • E j)) := by gcongr
        _ = _ := by field_simp
    refine (Finset.sum_le_sum key).trans ?_
    rw [Finset.sum_comm]
    have h3 : ∀ s ∈ Finset.range m, ∑ n ∈ HX r, c * μ (n + s • E j) ≤ c * ∑ n ∈ HX D, μ n := by
      intro s hs
      have hs' : (s : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hs).le
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_mu_le hW j s (by linarith)) hc0
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
theorem sy_chi : ∃ L, Sy (fun d => (chi d : ℂ)) 1 L := by
  obtain ⟨K, hK⟩ := exists_lipschitz_chi
  refine ⟨K, fun d => ?_, fun d d' => ?_, fun d h => by rw [h, Complex.ofReal_zero]⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg d)]
    exact chi_le_one d
  · rw [← Complex.ofReal_sub, Complex.norm_real]
    have := hK.dist_le_mul d d'
    rwa [Real.dist_eq, Real.dist_eq] at this
theorem V_chi (i : Fin 3) : V δ u i (fun d => (chi d : ℂ)) = wv δ u i := rfl
theorem L1_KK_sub : ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : ℝ} {δ : G → ℝ} {u : Fin 3 → G → ℂ} {μ : G → ℝ}, WaveData D δ u μ → ∀ (i : Fin 3) (m : ℕ) (r : ℝ), 1 ≤ m →
    r + 12 * m ≤ D → L1 (act (KK m) (wv δ u i) - fun n => fm m (δ n) * wv δ u i n) r ≤ C * m ^ 2 * ∑ n ∈ HX D, μ n := by
  obtain ⟨Z, hZ⟩ : ∃ Z, LipZ Z := ztLip
  obtain ⟨L, hL⟩ := sy_chi
  have hL0 := hL.L0
  have hZ0 := hZ.1
  refine ⟨6 * (L + 6 * Z + 1), by positivity, fun {D δ u μ} hW i m r hm hr => ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M := ∑ n ∈ HX D, μ n with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => hW.nonneg n
  have s0 := hL
  have s1 := s0.mulGeo hZ hm (i - 2)
  have s2 := s1.mulGeo hZ hm (i - 1)
  have s3 := s2.mulGeo hZ hm (i - 0)
  have s4 := s3.mulGeo hZ hm (i - 2)
  have s5 := s4.mulGeo hZ hm (i - 1)
  have h0 : L1 (wv δ u i - V δ u i (fun d => (chi d : ℂ))) (r + 2 * m + 2 * m + 2 * m + 2 * m + 2 * m + 2 * m) ≤ 0 := by
    rw [V_chi, sub_self, L1]
    simp
  have h1 := L1_avg hW hZ i 2 hm s0 (by linarith) h0
  have h2 := L1_avg hW hZ i 1 hm s1 (by linarith) h1
  have h3 := L1_avg hW hZ i 0 hm s2 (by linarith) h2
  have h4 := L1_avg hW hZ i 2 hm s3 (by linarith) h3
  have h5 := L1_avg hW hZ i 1 hm s4 (by linarith) h4
  have h6 := L1_avg hW hZ i 0 hm s5 (by linarith) h5
  have e : V δ u i (fun d => geo m d (i - 0) * (geo m d (i - 1) * (geo m d (i - 2) * (geo m d (i - 0) * (geo m d (i - 1) *
      (geo m d (i - 2) * (chi d : ℂ))))))) = fun n => fm m (δ n) * wv δ u i n := by
    funext n
    simp only [V, wv, fm]
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.reduceSub, sub_zero, sub_self] <;> ring
  rw [act_KK]
  rw [e] at h6
  refine h6.trans ?_
  have g1 : ∀ k : ℝ, 0 ≤ k → k ≤ 5 → m * (L + k * (m * Z) + m * Z + 1) * M ≤ (L + 6 * Z + 1) * m ^ 2 * M := by
    intro k hk0 hk
    refine mul_le_mul_of_nonneg_right ?_ hM0
    have a1 : L ≤ L * m := le_mul_of_one_le_right hL0 hm'
    have a2 : k * (m * Z) ≤ 5 * (m * Z) := by gcongr
    calc (m : ℝ) * (L + k * (m * Z) + m * Z + 1) ≤ m * (L * m + 5 * (m * Z) + m * Z + m) := by gcongr
      _ = (L + 6 * Z + 1) * m ^ 2 := by ring
  have k0 := g1 0 le_rfl (by norm_num)
  have k1 := g1 1 (by norm_num) (by norm_num)
  have k2 := g1 2 (by norm_num) (by norm_num)
  have k3 := g1 3 (by norm_num) (by norm_num)
  have k4 := g1 4 (by norm_num) (by norm_num)
  have k5 := g1 5 (by norm_num) le_rfl
  ring_nf at k0 k1 k2 k3 k4 k5 ⊢
  linarith
theorem L1_X (hW : WaveData D δ u μ) (i j : Fin 3) {g : ℝ → ℂ} {B L r e : ℝ} (hg : Sy g B L) (hr : r + 2 ≤ D) {ψ : G → ℂ}
    (hψ : L1 (ψ - V δ u i g) (r + 2) ≤ e) :
    L1 (act (X j) ψ - V δ u i (fun d => zt d (i - j) * g d)) r ≤ e + (L + B) * ∑ n ∈ HX D, μ n := by
  have hB := hg.B0
  have hL := hg.L0
  refine (L1_tri _ (act (X j) (V δ u i g)) _ _).trans (add_le_add ?_ ?_)
  · rw [← act_sub_right]
    refine le_trans ?_ hψ
    rw [L1, L1]
    simp only [act_X]
    have := sum_shift_E (f := fun n => ‖(ψ - V δ u i g) n‖) (fun _ => norm_nonneg _) 1 j (r' := r) (r := r + 2) (by norm_num)
    simpa only [one_smul] using this
  · rw [L1, Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun n => (L + B) * μ n) fun n hn => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) fun n _ _ => mul_nonneg (by linarith) (hW.nonneg n))
    rw [Pi.sub_apply, act_X]
    have h1 := add_smul_E_mem hn 1 j
    rw [one_smul, Nat.cast_one, mul_one] at h1
    exact V_step hW hg i j (HX_mono (by linarith) hn) (HX_mono hr h1)
theorem Sy.diff {Z : ℝ} (hZ : LipZ Z) {g : ℝ → ℂ} {B L : ℝ} (h : Sy g B L) (k l : Fin 3) :
    Sy (fun δ => (zt δ k - zt δ l) * g δ) (2 * B) (2 * L + 2 * Z * B) := by
  refine h.mulLip (f := fun δ => zt δ k - zt δ l) (A := 2) (F := 2 * Z) (fun δ => ?_) (fun δ δ' => ?_)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_zt, norm_zt]
    norm_num
  · have e : zt δ k - zt δ l - (zt δ' k - zt δ' l) = (zt δ k - zt δ' k) - (zt δ l - zt δ' l) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hZ.2 δ δ' k, hZ.2 δ δ' l]
theorem L1_XX (hW : WaveData D δ u μ) (i j k : Fin 3) {g : ℝ → ℂ} {B L r e : ℝ} (hg : Sy g B L) (hr : r + 2 ≤ D) {ψ : G → ℂ}
    (hψ : L1 (ψ - V δ u i g) (r + 2) ≤ e) :
    L1 (act (X j - X k) ψ - V δ u i (fun d => (zt d (i - j) - zt d (i - k)) * g d)) r ≤ 2 * e + 2 * (L + B) * ∑ n ∈ HX D, μ n := by
  have h1 := L1_X hW i j hg hr hψ
  have h2 := L1_X hW i k hg hr hψ
  have e1 : act (X j - X k) ψ - V δ u i (fun d => (zt d (i - j) - zt d (i - k)) * g d) =
      (act (X j) ψ - V δ u i (fun d => zt d (i - j) * g d)) - (act (X k) ψ - V δ u i (fun d => zt d (i - k) * g d)) := by
    funext n
    simp only [Pi.sub_apply, act_sub, V]
    ring
  rw [e1]
  refine (L1_sub _ _ _).trans ?_
  linarith
theorem L1_law : ∃ C : ℝ, 0 ≤ C ∧ ∃ g : ℝ → ℂ, (∀ d, ‖g d‖ ≤ C) ∧ ∀ {D : ℝ} {δ : G → ℝ} {u : Fin 3 → G → ℂ} {μ : G → ℝ}, WaveData D δ u μ →
    ∀ (i : Fin 3) (r : ℝ), r + 4 ≤ D →
    L1 (act (X i) (wv δ u i) - wv δ u i - act ((X (i + 1) - X (i + 2)) ^ 2) (V δ u i g)) r ≤ C * ∑ n ∈ HX D, μ n := by
  obtain ⟨Z, hZ⟩ : ∃ Z, LipZ Z := ztLip
  obtain ⟨L, hL⟩ := sy_chi
  obtain ⟨g, C, g1, g2, g3, g4⟩ := lawSymbol
  have hg : Sy g C C := ⟨g1, g2, g3⟩
  have hL0 := hL.L0
  have hZ0 := hZ.1
  have hC := hg.B0
  refine ⟨(L + 1) + 2 * (2 * (C + C)) + 2 * (2 * C + 2 * Z * C + 2 * C) + C, by positivity, g, fun d => (g1 d).trans (by nlinarith [mul_nonneg hZ0 hC]), ?_⟩
  intro D δ u μ hW i r hr
  set M := ∑ n ∈ HX D, μ n with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => hW.nonneg n
  have a0 : L1 (wv δ u i - V δ u i (fun d => (chi d : ℂ))) (r + 2) ≤ 0 := by
    rw [V_chi, sub_self, L1]
    simp
  have a1 := L1_X hW i i hL (by linarith) a0
  have b0 : L1 (V δ u i g - V δ u i g) (r + 2 + 2) ≤ 0 := by
    rw [sub_self, L1]
    simp
  have b1 := L1_XX hW i (i + 1) (i + 2) hg (by linarith) b0
  have b2 := L1_XX hW i (i + 1) (i + 2) (hg.diff hZ (i - (i + 1)) (i - (i + 2))) (by linarith) b1
  rw [← act_mul, ← sq] at b2
  have e : act (X i) (wv δ u i) - wv δ u i - act ((X (i + 1) - X (i + 2)) ^ 2) (V δ u i g) =
      (act (X i) (wv δ u i) - V δ u i (fun d => zt d (i - i) * (chi d : ℂ))) -
      (act ((X (i + 1) - X (i + 2)) ^ 2) (V δ u i g) -
        V δ u i (fun d => (zt d (i - (i + 1)) - zt d (i - (i + 2))) * ((zt d (i - (i + 1)) - zt d (i - (i + 2))) * g d))) := by
    funext n
    have h4 := g4 (δ n)
    have c1 : i - (i + 1) = 2 := by fin_cases i <;> rfl
    have c2 : i - (i + 2) = 1 := by fin_cases i <;> rfl
    simp only [Pi.sub_apply, V, wv, c1, c2, sub_self]
    linear_combination u i n * h4
  rw [e]
  refine (L1_sub _ _ _).trans ((add_le_add a1 b2).trans ?_)
  have := mul_nonneg hC hM0
  ring_nf
  linarith
theorem L1_W_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : ℝ} {δ : G → ℝ} {u : Fin 3 → G → ℂ} {μ : G → ℝ}, WaveData D δ u μ → ∀ (i : Fin 3) (m : ℕ) (r : ℝ), 1 ≤ m → 1 ≤ r →
    r + 12 * m + 4 ≤ D →
    L1 (act (X i) (act (KK m) (wv δ u i)) - act (KK m) (wv δ u i)) r ≤ C * (r ^ 2 / m ^ 2 + ∑ n ∈ HX D, μ n) := by
  obtain ⟨C, hC, g, hg, h⟩ := L1_law
  refine ⟨96 * C + C, by positivity, fun {D δ u μ} hW i m r hm hr1 hr => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set M := ∑ n ∈ HX D, μ n with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => hW.nonneg n
  set P := (X (i + 1) - X (i + 2)) ^ 2 with hP
  have h1 := h hW i (r + 12 * m) hr
  set err := act (X i) (wv δ u i) - wv δ u i - act P (V δ u i g) with herr
  have e : act (X i) (act (KK m) (wv δ u i)) - act (KK m) (wv δ u i) = act (P * KK m) (V δ u i g) + act (KK m) err := by
    rw [herr, act_sub_right, act_sub_right, ← act_mul, ← act_mul, ← act_mul, mul_comm (KK m) (X i), mul_comm (KK m) P]
    abel
  rw [e]
  refine (L1_add _ _ _).trans ?_
  have h2 : L1 (act (KK m) err) r ≤ C * M := (L1_act_KK hm err r).trans h1
  have h3 : L1 (act (P * KK m) (V δ u i g)) r ≤ 6 * r ^ 2 * (16 / m ^ 2 * C) := by
    rw [L1]
    refine (Finset.sum_le_sum fun n _ => bd_law hm i (V δ u i g) C hC (fun n => ?_) n).trans ?_
    · rw [V, norm_mul, hW.unit, mul_one]
      exact hg _
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_HX_le hr1) (by positivity)
  have h4 : 6 * r ^ 2 * (16 / (m : ℝ) ^ 2 * C) = 96 * C * (r ^ 2 / m ^ 2) := by ring
  have h5 : 0 ≤ C * (r ^ 2 / m ^ 2) := by positivity
  have h6 : 0 ≤ C * M := mul_nonneg hC hM0
  calc _ ≤ 96 * C * (r ^ 2 / m ^ 2) + C * M := by linarith
    _ ≤ _ := by linarith
end
end E99Hoop.Lat
end

section -- E99Hoop.Sound.BoundsEval
namespace E99Hoop.Sound.Bounds
def mu (x y : ℤ) : ℤ := Int.shiftRight (Int.mul x y) 80
def dv (x y : ℤ) : ℤ := Int.ediv (Int.mul x 1208925819614629174706176) y
structure CI where
  re : ℤ
  im : ℤ
def CI.mul (a b : CI) : CI := ⟨mu a.re b.re - mu a.im b.im, mu a.re b.im + mu a.im b.re⟩
def CI.conj (a : CI) : CI := ⟨a.re, -a.im⟩
def CI.one : CI := ⟨1208925819614629174706176, 0⟩
noncomputable def expN (Y : ℤ) (n : ℕ) : CI × CI :=
  Nat.rec (motive := fun _ => CI × CI) (CI.one, ⟨0, 0⟩)
    (fun k p => (⟨-(Int.ediv (mu Y p.1.im) (Int.ofNat (Nat.succ k))), Int.ediv (mu Y p.1.re) (Int.ofNat (Nat.succ k))⟩, ⟨p.2.re + p.1.re, p.2.im + p.1.im⟩)) n
noncomputable def expI (Y : ℤ) : CI := (expN Y 40).2
structure Node where
  A : ℤ
  B : ℤ
  A' : ℤ
  B' : ℤ
  U : List CI
  V : List CI
  z3 : CI
  z6 : CI
  z12 : CI
  z18 : CI
def PI : ℤ := 3797952473636338580790842
def IS : ℤ := 697973647384795113131132
def powL (u : CI) : List CI :=
  let u2 := CI.mul u u
  [CI.one, u, u2, CI.mul u u2, CI.mul u2 u2]
noncomputable def mkNode (T : ℤ) : Node :=
  let z := expI (T * 1152921504606846976)
  let z2 := CI.mul z z
  let z3 := CI.mul z z2
  let z6 := CI.mul z3 z3
  let z12 := CI.mul z6 z6
  let PS := mu PI IS
  let A := mu PI z.re
  let B := mu PS z.im
  ⟨A, B, mu PI z.im, mu PS z.re, powL (expI (A - B)), powL (expI (2 * B)), z3, z6, z12, CI.mul z6 z12⟩
def pick (l : List CI) (p : ℤ) : CI :=
  match p with
  | Int.ofNat n => l.getD n CI.one
  | Int.negSucc n => CI.conj (l.getD (n + 1) CI.one)
structure B5 where
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
def nsq (X : ℕ) : ℕ :=
  let a := Nat.pow 2 (Nat.div (Nat.log2 X) 2 + 1)
  let b := Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)
  let c := Nat.succ (Nat.div (Nat.add b (Nat.div X b)) 2)
  let d := Nat.succ (Nat.div (Nat.add c (Nat.div X c)) 2)
  Nat.succ (Nat.div (Nat.add d (Nat.div X d)) 2)
def up (δ : ℕ) (x : ℤ) : ℕ := Nat.add (Nat.div (Int.natAbs x) 1152921504606846976) δ
def modB (δ : ℕ) (x y : ℤ) : ℕ :=
  let a := up δ x
  let b := up δ y
  nsq (Nat.add (Nat.mul a a) (Nat.mul b b))
structure SJ where
  s0 : ℤ
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ
  s4 : ℤ
def sinJ (f a c s : ℤ) : SJ :=
  let a2 := mu a a
  ⟨s, mu a c, -(mu a2 s + mu f c), 3 * mu (mu a f) s - mu (mu a2 a + a) c,
    mu (mu a2 a2 + 4 * a2 - 3 * mu f f) s + mu (6 * mu a2 f + f) c⟩
def polJ (c3 s3 : ℤ) (S : SJ) : SJ :=
  let C0 := mu c3 S.s0
  let C1 := mu c3 S.s1
  let C2 := mu c3 S.s2
  let D0 := mu s3 S.s0
  let D1 := mu s3 S.s1
  let N0 := 3 * C0
  let P0 := dv N0 s3
  let G0 := mu c3 P0
  let N1 := 3 * (C1 - 3 * D0) - 3 * G0
  let P1 := dv N1 s3
  let G1 := mu c3 P1
  let N2 := 3 * (C2 - 6 * D1 - 9 * C0) - (6 * G1 - 9 * N0)
  let P2 := dv N2 s3
  let N3 := 3 * (mu c3 S.s3 - 9 * mu s3 S.s2 - 27 * C1 + 27 * D0) - (9 * mu c3 P2 - 27 * N1 - 27 * G0)
  let P3 := dv N3 s3
  let N4 := 3 * (mu c3 S.s4 - 12 * mu s3 S.s3 - 54 * C2 + 108 * D1 + 81 * C0) - (12 * mu c3 P3 - 54 * N2 - 108 * G1 + 81 * N0)
  ⟨P0, P1, P2, P3, dv N4 s3⟩
def partJ (nd : Node) (S P : SJ) (c a1 a2 a3 b1 b2 b3 : ℤ) : SJ :=
  let X1 := a1 * nd.z6.re + b1 * nd.z6.im
  let Y1 := b1 * nd.z6.re - a1 * nd.z6.im
  let X2 := a2 * nd.z12.re + b2 * nd.z12.im
  let Y2 := b2 * nd.z12.re - a2 * nd.z12.im
  let X3 := a3 * nd.z18.re + b3 * nd.z18.im
  let Y3 := b3 * nd.z18.re - a3 * nd.z18.im
  let T0 := X1 + X2 + X3
  let T1 := 6 * Y1 + 12 * Y2 + 18 * Y3
  let T2 := -(36 * X1 + 144 * X2 + 324 * X3)
  let T3 := -(216 * Y1 + 1728 * Y2 + 5832 * Y3)
  let T4 := 1296 * X1 + 20736 * X2 + 104976 * X3
  ⟨c * P.s0 + mu T0 S.s0,
    c * P.s1 + mu T1 S.s0 + mu T0 S.s1,
    c * P.s2 + mu T2 S.s0 + 2 * mu T1 S.s1 + mu T0 S.s2,
    c * P.s3 + mu T3 S.s0 + 3 * mu T2 S.s1 + 3 * mu T1 S.s2 + mu T0 S.s3,
    c * P.s4 + mu T4 S.s0 + 4 * mu T3 S.s1 + 6 * mu T2 S.s2 + 4 * mu T1 S.s3 + mu T0 S.s4⟩
def waveJ (nd : Node) (r : IntWave) : B5 :=
  let e := CI.mul (pick nd.U r.p) (pick nd.V r.q)
  let h := 2 * r.q - r.p
  let S := sinJ (r.p * nd.A + h * nd.B) (h * nd.B' - r.p * nd.A') e.re e.im
  let P := polJ nd.z3.re nd.z3.im S
  let a1 := r.α.getD 0 (0, 0)
  let a2 := r.α.getD 1 (0, 0)
  let a3 := r.α.getD 2 (0, 0)
  let b1 := r.β.getD 0 (0, 0)
  let b2 := r.β.getD 1 (0, 0)
  let b3 := r.β.getD 2 (0, 0)
  let u := partJ nd S P r.c.1 a1.1 a2.1 a3.1 b1.1 b2.1 b3.1
  let v := partJ nd S P r.c.2 a1.2 a2.2 a3.2 b1.2 b2.2 b3.2
  ⟨modB 4 u.s0 v.s0, modB 4 u.s1 v.s1, modB 512 u.s2 v.s2, modB 2097152 u.s3 v.s3, modB 8589934592 u.s4 v.s4⟩
def B5.get (b : B5) (j : ℕ) : ℕ :=
  match j with
  | 0 => b.n0
  | 1 => b.n1
  | 2 => b.n2
  | 3 => b.n3
  | _ => b.n4
def dotJ (j : ℕ) : List ℕ → List B5 → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, b :: bs => Nat.add (Nat.mul w (b.get j)) (dotJ j ws bs)
structure Key where
  j : ℕ
  W : List ℕ
  M : ℕ
  C : ℕ
noncomputable def nodeOK (tab : List IntWave) (keys : List Key) (nd : ℤ × ℕ) : Bool :=
  let N := mkNode nd.1
  let es := tab.map (waveJ N)
  Nat.ble 3022314549036572936766 (Int.natAbs N.z3.im) &&
    keys.all fun κ => Nat.ble (Nat.add (dotJ κ.j κ.W es) (Nat.mul (Nat.mul nd.2 nd.2) κ.M)) κ.C
end E99Hoop.Sound.Bounds
end

section -- E99Hoop.Wave.Circle
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
theorem step_two_cos (t : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) :
    stepL ((2 * Real.cos B) • e t) = e (t + B) ∧ stepR ((2 * Real.cos B) • e t) = e (t - B) := by
  have hc : 0 < Real.cos B := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 ≤ Real.sin B := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hn : ‖(2 * Real.cos B) • e t‖ = 2 * Real.cos B := by
    rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hr : √(1 - (2 * Real.cos B) ^ 2 / 4) = Real.sin B := by
    rw [show 1 - (2 * Real.cos B) ^ 2 / 4 = Real.sin B ^ 2 by rw [Real.sin_sq]; ring, Real.sqrt_sq hs]
  have h2 : (Real.sin B / (2 * Real.cos B)) * (2 * Real.cos B) = Real.sin B := div_mul_cancel₀ _ (by linarith)
  constructor
  · rw [stepL, hn, hr, J_smul, smul_smul, smul_smul, h2]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, e_one_coord, Real.cos_add]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord, e_one_coord, Real.sin_add]
      ring
  · rw [stepR, hn, hr, J_smul, smul_smul, smul_smul, h2]
    apply ext2
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, e_one_coord, Real.cos_sub]
      ring
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord, e_one_coord, Real.sin_sub]
      ring
namespace WaveCoef
variable (w : WaveCoef)
theorem shape_two_cos (t : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) : w.shape ((2 * Real.cos B) • e t) =
    w.W (e (t + B)) * Real.cos (π * inner ℝ w.k (e (t - B))) + w.W (e (t - B)) * Real.cos (π * inner ℝ w.k (e (t + B))) := by
  rw [shape, (step_two_cos t h0 h1).1, (step_two_cos t h0 h1).2]
theorem phi_two_cos (m : R2d) (t : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) :
    w.phi (m - Real.cos B • e t) (m + Real.cos B • e t) =
      ((w.W (e (t + B)) * Real.cos (π * inner ℝ w.k (e (t - B))) +
        w.W (e (t - B)) * Real.cos (π * inner ℝ w.k (e (t + B)))) * w.E m).re := by
  rw [← w.shape_two_cos t h0 h1, phi]
  congr 3
  · module
  · module
theorem phi_shift (z p q : R2d) : w.phi (z + p) (z + q) = (w.shape (q - p) * w.E ((1 / 2 : ℝ) • (p + q)) * w.E z).re := by
  rw [phi, mul_assoc, ← E_add, add_sub_add_left_eq_sub]
  congr 3
  module
theorem phi_add_lat {v : R2d} (hv : v ∈ latVec 0) (p q : R2d) : w.phi (v + p) (v + q) = w.phi p q := by
  rw [phi_shift, E_lat w hv, mul_one, phi]
theorem phi_circle (O : R2d) (R ψ γ B : ℝ) (h0 : 0 ≤ B) (h1 : B < π / 2) (hB : Real.cos B = R * Real.sin γ) :
    w.phi (O + R • e (ψ - γ)) (O + R • e (ψ + γ)) =
      ((w.W (e (ψ + π / 2 + B)) * Real.cos (π * inner ℝ w.k (e (ψ + π / 2 - B))) +
        w.W (e (ψ + π / 2 - B)) * Real.cos (π * inner ℝ w.k (e (ψ + π / 2 + B)))) * w.E ((R * Real.cos γ) • e ψ) * w.E O).re := by
  have a1 : O + R • e (ψ - γ) = (O + (R * Real.cos γ) • e ψ) - Real.cos B • e (ψ + π / 2) := by
    rw [hB]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_sub, Real.cos_add_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_sub, Real.sin_add_pi_div_two]
      ring
  have a2 : O + R • e (ψ + γ) = (O + (R * Real.cos γ) • e ψ) + Real.cos B • e (ψ + π / 2) := by
    rw [hB]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
  rw [a1, a2, w.phi_two_cos _ _ h0 h1, mul_assoc _ (w.E _) (w.E O), ← E_add, add_comm O]
end WaveCoef
theorem sum_map_add3 {ι : Type*} (l : List ι) (f g h : ι → ℝ) :
    (l.map f).sum + (l.map g).sum + (l.map h).sum = (l.map fun i => f i + g i + h i).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith
theorem tablePhi_add_lat (ws : List WaveCoef) {v : R2d} (hv : v ∈ latVec 0) (p q : R2d) :
    tablePhi ws (v + p) (v + q) = tablePhi ws p q := by
  simp only [tablePhi, WaveCoef.phi_add_lat _ hv]
theorem tablePhi_shift (ws : List WaveCoef) (z p q : R2d) :
    tablePhi ws (z + p) (z + q) = (ws.map fun w => (w.shape (q - p) * w.E ((1 / 2 : ℝ) • (p + q)) * w.E z).re).sum := by
  simp only [tablePhi, WaveCoef.phi_shift]
theorem tablePhi_unit_triangle (ws : List WaveCoef) (p : R2d) (t : ℝ) :
    tablePhi ws p (p + e t) + tablePhi ws (p + e t) (p + e (t + π / 3)) + tablePhi ws (p + e (t + π / 3)) p = 0 := by
  rw [tablePhi, tablePhi, tablePhi, sum_map_add3]
  simp [WaveCoef.phi_unit_triangle]
theorem tablePhi_rhomb_triangle (ws : List WaveCoef) (p : R2d) (t : ℝ) :
    tablePhi ws p (p + e t) + tablePhi ws (p + e t) (p + e t + e (t + π / 3)) + tablePhi ws (p + e t + e (t + π / 3)) p = 0 := by
  rw [tablePhi, tablePhi, tablePhi, sum_map_add3]
  simp [WaveCoef.phi_rhomb_triangle]
theorem cross_circle (O : R2d) (R ω a b : ℝ) :
    cross ((O + R • e (ω + 2 * a)) - (O + R • e ω)) ((O + R • e (ω + 2 * a + 2 * b)) - (O + R • e ω)) =
      4 * R ^ 2 * (Real.sin a * Real.sin b * Real.sin (a + b)) := by
  have h1 : cross ((O + R • e (ω + 2 * a)) - (O + R • e ω)) ((O + R • e (ω + 2 * a + 2 * b)) - (O + R • e ω)) =
      R ^ 2 * (Real.sin (2 * a) + Real.sin (2 * b) - Real.sin (2 * (a + b))) := by
    rw [show 2 * a = (ω + 2 * a) - ω by ring, show 2 * b = (ω + 2 * a + 2 * b) - (ω + 2 * a) by ring,
      show 2 * (a + b) = (ω + 2 * a + 2 * b) - ω by ring, show ω + (ω + 2 * a - ω) = ω + 2 * a by ring,
      show ω + 2 * a + (ω + 2 * a + 2 * b - (ω + 2 * a)) = ω + 2 * a + 2 * b by ring]
    simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord, Real.sin_sub]
    ring
  rw [h1, show 2 * (a + b) = 2 * a + 2 * b by ring, Real.sin_add (2 * a), Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul,
    Real.cos_two_mul, Real.sin_add]
  linear_combination (-4 * R ^ 2 * Real.sin a * Real.cos a) * Real.sin_sq_add_cos_sq b +
    (-4 * R ^ 2 * Real.sin b * Real.cos b) * Real.sin_sq_add_cos_sq a
theorem dist_circle (O : R2d) {R : ℝ} (hR : 0 ≤ R) (ω : ℝ) {a : ℝ} (ha : 0 ≤ Real.sin a) :
    dist (O + R • e ω) (O + R • e (ω + 2 * a)) = 2 * R * Real.sin a := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord, Real.cos_add, Real.sin_add, Real.cos_two_mul,
    Real.sin_two_mul]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq ω
  have h3 : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by linarith
  have h4 : Real.cos ω ^ 2 = 1 - Real.sin ω ^ 2 := by linarith
  ring_nf
  simp only [show Real.cos a ^ 4 = (Real.cos a ^ 2) ^ 2 by ring, h3, h4]
  ring
theorem exists_on_circle {O p : R2d} {R : ℝ} (hR : 0 < R) (h : dist p O = R) (ω₀ : ℝ) :
    ∃ ω, ω₀ < ω ∧ ω ≤ ω₀ + 2 * π ∧ p = O + R • e ω := by
  have h1 : ‖R⁻¹ • (p - O)‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, h, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_cancel₀ hR.ne']
  obtain ⟨φ, -, hφ⟩ := exists_e_eq h1
  have h2 := toIocMod_mem_Ioc Real.two_pi_pos ω₀ φ
  refine ⟨toIocMod Real.two_pi_pos ω₀ φ, h2.1, h2.2, ?_⟩
  have h3 : e (toIocMod Real.two_pi_pos ω₀ φ) = e φ := by
    have h4 := self_sub_toIocDiv_zsmul Real.two_pi_pos ω₀ φ
    rw [← h4, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, e_add_int_two_pi]
  rw [h3, ← hφ, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
def AngleShape (α A₁ A₂ A₃ : ℝ) : Prop := π / 6 ≤ α ∧ α ≤ A₁ ∧ α ≤ A₂ ∧ α ≤ A₃ ∧ A₁ + A₂ + A₃ = π
def circR (α : ℝ) : ℝ := 1 / (2 * Real.sin α)
theorem AngleShape.basic {α A₁ A₂ A₃ : ℝ} (h : AngleShape α A₁ A₂ A₃) :
    α ≤ π / 3 ∧ 1 / 2 ≤ Real.sin α ∧ 0 < circR α ∧ circR α ≤ 1 ∧ 2 * circR α * Real.sin α = 1 ∧
      Real.sin α ≤ Real.sin A₁ ∧ Real.sin α ≤ Real.sin A₂ ∧ Real.sin α ≤ Real.sin A₃ := by
  obtain ⟨h0, h1, h2, h3, hs⟩ := h
  have hpi := Real.pi_pos
  have a3 : α ≤ π / 3 := by linarith
  have key : ∀ A, α ≤ A → A ≤ π - α → Real.sin α ≤ Real.sin A := by
    intro A hA hA'
    rcases le_total A (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hA
    · rw [← Real.sin_pi_sub A]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin : 1 / 2 ≤ Real.sin α := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h0
  have hpos : 0 < Real.sin α := by linarith
  refine ⟨a3, hsin, by rw [circR]; positivity, ?_, ?_, key _ h1 (by linarith), key _ h2 (by linarith), key _ h3 (by linarith)⟩
  · rw [circR, div_le_one (by linarith)]
    linarith
  · rw [circR]
    field_simp
theorem AngleShape.triangle {α A₁ A₂ A₃ : ℝ} (h : AngleShape α A₁ A₂ A₃) (O : R2d) (ω : ℝ) :
    Admissible (O + circR α • e ω) (O + circR α • e (ω + 2 * A₃)) (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) ∧
    Ccw (O + circR α • e ω) (O + circR α • e (ω + 2 * A₃)) (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) ∧
    ex (O + circR α • e ω) (O + circR α • e (ω + 2 * A₃)) (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) =
      2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4 := by
  obtain ⟨-, hs, hR, hR1, hRs, s1, s2, s3⟩ := h.basic
  have hA2 : Real.sin (A₃ + A₁) = Real.sin A₂ := by
    rw [show A₃ + A₁ = π - A₂ by linarith [h.2.2.2.2], Real.sin_pi_sub]
  have hside : ∀ ω' {a : ℝ}, Real.sin α ≤ Real.sin a → 1 ≤ dist (O + circR α • e ω') (O + circR α • e (ω' + 2 * a)) := by
    intro ω' a ha
    rw [dist_circle O hR.le ω' (by linarith), ← hRs]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hc : ∀ x, dist (O + circR α • e x) O = circR α := by
    intro x
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  have hx := cross_circle O (circR α) ω A₃ A₁
  rw [hA2] at hx
  have hccw : Ccw (O + circR α • e ω) (O + circR α • e (ω + 2 * A₃)) (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) := by
    rw [Ccw, hx]
    have p1 : 0 < Real.sin A₁ := by linarith
    have p2 : 0 < Real.sin A₂ := by linarith
    have p3 : 0 < Real.sin A₃ := by linarith
    positivity
  refine ⟨⟨hside ω s3, hside _ s1, ?_, O, circR α, hR1, hc _, hc _, hc _⟩, hccw, ?_⟩
  · have h4 := hside (ω + 2 * A₃ + 2 * A₁) s2
    rwa [show ω + 2 * A₃ + 2 * A₁ + 2 * A₂ = ω + 2 * π by linarith [h.2.2.2.2], e_add_two_pi] at h4
  · rw [ex, hccw.triArea_eq, hx]
    ring
theorem exists_angleShape {p q r : R2d} (ha : Admissible p q r) (hc : Ccw p q r) (ω₀ : ℝ) :
    ∃ (O : R2d) (ω α A₁ A₂ A₃ : ℝ), ω₀ < ω ∧ ω ≤ ω₀ + 2 * π ∧ AngleShape α A₁ A₂ A₃ ∧
      p = O + circR α • e ω ∧ q = O + circR α • e (ω + 2 * A₃) ∧ r = O + circR α • e (ω + 2 * A₃ + 2 * A₁) := by
  obtain ⟨h1, h2, h3, O, R, hR1, hp, hq, hr⟩ := ha
  have hpi := Real.pi_pos
  have hR2 : 1 / 2 ≤ R := by
    have := dist_triangle_right p q O
    linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨ω, w1, w2, ep⟩ := exists_on_circle hR0 hp ω₀
  obtain ⟨ω₂, u1, u2, eq⟩ := exists_on_circle hR0 hq ω
  obtain ⟨ω₃, v1, v2, er⟩ := exists_on_circle hR0 hr ω
  obtain ⟨a, ha⟩ : ∃ a, a = (ω₂ - ω) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (ω₃ - ω₂) / 2 := ⟨_, rfl⟩
  have e2 : ω₂ = ω + 2 * a := by linarith
  have e3 : ω₃ = ω + 2 * a + 2 * b := by linarith
  rw [e2] at eq
  rw [e3] at er
  have hx := cross_circle O R ω a b
  rw [← ep, ← eq, ← er] at hx
  rw [Ccw, hx] at hc
  have sa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sab : 0 ≤ Real.sin (a + b) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hprod : 0 < Real.sin a * Real.sin b * Real.sin (a + b) := (mul_pos_iff_of_pos_left (by positivity)).1 hc
  have hb0 : 0 < b := by
    by_contra hneg
    have sb : Real.sin b ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hneg) (by linarith)
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos sa sb) sab
    linarith
  have hab : a + b < π := by
    refine lt_of_le_of_ne (by linarith) fun h => ?_
    rw [h, Real.sin_pi, mul_zero] at hprod
    exact lt_irrefl _ hprod
  have ha0 : 0 < a := by linarith
  have hsb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb0.le (by linarith)
  have d1 : 1 ≤ 2 * R * Real.sin a := by
    rw [ep, eq, dist_circle O hR0.le ω sa] at h1
    exact h1
  have d2 : 1 ≤ 2 * R * Real.sin b := by
    rw [eq, er, dist_circle O hR0.le _ hsb] at h2
    exact h2
  have d3 : 1 ≤ 2 * R * Real.sin (π - (a + b)) := by
    have h4 : 0 ≤ Real.sin (π - (a + b)) := by rw [Real.sin_pi_sub]; exact sab
    have h5 := dist_circle O hR0.le (ω + 2 * a + 2 * b) h4
    have harg : ω + 2 * a + 2 * b + 2 * (π - (a + b)) = ω + 2 * π := by ring
    rw [harg, e_add_two_pi, ← ep, ← er] at h5
    rw [← h5]
    exact h3
  have hq1 : 1 / (2 * R) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hq0 : 0 < 1 / (2 * R) := by positivity
  obtain ⟨α, hα⟩ : ∃ α, α = Real.arcsin (1 / (2 * R)) := ⟨_, rfl⟩
  have hsin : Real.sin α = 1 / (2 * R) := by rw [hα, Real.sin_arcsin (by linarith) hq1]
  have hα2 : α ≤ π / 2 := by rw [hα]; exact Real.arcsin_le_pi_div_two _
  have hα1 : -(π / 2) ≤ α := by rw [hα]; exact Real.neg_pi_div_two_le_arcsin _
  have key : ∀ A, 0 < A → 1 ≤ 2 * R * Real.sin A → α ≤ A := by
    intro A hA hA1
    rcases le_total A (π / 2) with h | h
    · rw [hα, Real.arcsin_le_iff_le_sin ⟨by linarith, hq1⟩ ⟨by linarith, h⟩, div_le_iff₀ (by linarith)]
      linarith
    · linarith
  have h30 : π / 6 ≤ α := by
    rw [hα, Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by linarith, hq1⟩, Real.sin_pi_div_six]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hRα : circR α = R := by
    rw [circR, hsin]
    field_simp
  refine ⟨O, ω, α, b, π - (a + b), a, w1, w2, ⟨h30, key b hb0 d2, key _ (by linarith) d3, key a ha0 d1, by ring⟩, ?_, ?_, ?_⟩
  · rw [hRα]; exact ep
  · rw [hRα]; exact eq
  · rw [hRα]; exact er
def circSum (Φ : R2d → R2d → ℝ) (O : R2d) (ω α A₁ A₃ : ℝ) : ℝ :=
  Φ (O + circR α • e ω) (O + circR α • e (ω + 2 * A₃)) +
    Φ (O + circR α • e (ω + 2 * A₃)) (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) +
    Φ (O + circR α • e (ω + 2 * A₃ + 2 * A₁)) (O + circR α • e ω)
theorem condC_iff_circle (Φ : R2d → R2d → ℝ) : CondC Φ ↔ ∀ (O : R2d) (ω α A₁ A₂ A₃ : ℝ), AngleShape α A₁ A₂ A₃ →
    circSum Φ O ω α A₁ A₃ ≤ 2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4 := by
  constructor
  · intro h O ω α A₁ A₂ A₃ hs
    obtain ⟨h1, h2, h3⟩ := hs.triangle O ω
    rw [← h3]
    exact h _ _ _ h1 h2
  · intro h p q r ha hc
    obtain ⟨O, ω, α, A₁, A₂, A₃, -, -, hs, rfl, rfl, rfl⟩ := exists_angleShape ha hc 0
    rw [(hs.triangle O ω).2.2]
    exact h O ω α A₁ A₂ A₃ hs
theorem exists_latVec_cell (O : R2d) : ∃ v ∈ latVec 0, ∃ x y : ℝ, 0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1 ∧ O = v + (x • e 0 + y • e (π / 3)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * O 1 / √3 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = O 0 - y / 2 := ⟨_, rfl⟩
  refine ⟨(⌊x⌋ : ℝ) • e 0 + (⌊y⌋ : ℝ) • e (0 + π / 3), ⟨⌊x⌋, ⌊y⌋, rfl⟩, Int.fract x, Int.fract y, Int.fract_nonneg _, Int.fract_lt_one _,
    Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
  have fx := Int.floor_add_fract x
  have fy := Int.floor_add_fract y
  apply ext2
  · simp only [zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_zero, Real.cos_pi_div_three]
    linear_combination -hx - fx - fy / 2
  · simp only [zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_zero, Real.sin_pi_div_three]
    have h4 : y * √3 = 2 * O 1 := by rw [hy]; field_simp
    linear_combination -h4 / 2 - fy * √3 / 2
theorem condC_of_circle_cell {Φ : R2d → R2d → ℝ} (hper : ∀ v ∈ latVec 0, ∀ p q, Φ (v + p) (v + q) = Φ p q)
    (h : ∀ x y ω α A₁ A₂ A₃ : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → 0 < ω → ω ≤ 2 * π → AngleShape α A₁ A₂ A₃ →
      circSum Φ (x • e 0 + y • e (π / 3)) ω α A₁ A₃ ≤ 2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4) : CondC Φ := by
  intro p q r ha hc
  obtain ⟨O, ω, α, A₁, A₂, A₃, w1, w2, hs, rfl, rfl, rfl⟩ := exists_angleShape ha hc 0
  rw [zero_add] at w2
  rw [(hs.triangle O ω).2.2]
  obtain ⟨v, hv, x, y, x0, x1, y0, y1, rfl⟩ := exists_latVec_cell O
  simp only [add_assoc v, hper v hv]
  exact h x y ω α A₁ A₂ A₃ x0 x1 y0 y1 w1 w2 hs
theorem condC_table_of_cell (ws : List WaveCoef)
    (h : ∀ x y ω α A₁ A₂ A₃ : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → 0 < ω → ω ≤ 2 * π → AngleShape α A₁ A₂ A₃ →
      circSum (tablePhi ws) (x • e 0 + y • e (π / 3)) ω α A₁ A₃ ≤
        2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4) : CondC (tablePhi ws) :=
  condC_of_circle_cell (fun _ hv => tablePhi_add_lat ws hv) h
end
end E99Hoop
end

section -- E99Hoop.Wave.Exists
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
theorem pA_ge : (0.2110002 : ℝ) ≤ pA := by
  rw [pA, le_div_iff₀ (by norm_num)]
  linarith [Real.pi_gt_d6]
theorem pR_ge : (0.2124023 : ℝ) ≤ pR := by
  have h3 : √3 ≤ 1.7320509 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [pR, le_div_iff₀ (by positivity)]
  linarith [Real.pi_gt_d6]
theorem wavesR (hR : CondC phiR) : ∃ C : ℝ, ∀ (θ : ℝ) (o : R2d) (j : ℤ),
    Wave θ o (turnPhi (θ + j * (π / 3)) o phiR) (pR • e (θ + j * (π / 3) + π / 2)) C := by
  obtain ⟨C, hC⟩ := exists_preWave_table (tableR.map IntWave.toCoef)
  refine ⟨C, fun θ o j => Wave.turn_sixty j ?_⟩
  have h := hC.toWave hR (θ + j * (π / 3)) o
  rwa [tableP_R, rot_smul, rot_e, add_comm (π / 2)] at h
theorem wavesA (hA : CondC phiA) : ∃ C : ℝ, ∀ (θ : ℝ) (o : R2d) (j : ℤ),
    Wave θ o (turnPhi (θ + j * (π / 3)) o phiA) (pA • e (θ + j * (π / 3))) C := by
  obtain ⟨C, hC⟩ := exists_preWave_table (tableA.map IntWave.toCoef)
  refine ⟨C, fun θ o j => Wave.turn_sixty j ?_⟩
  have h := hC.toWave hA (θ + j * (π / 3)) o
  rwa [tableP_A, rot_smul, rot_e, zero_add] at h
theorem twelve_directions (x : ℝ) :
    (∃ j : ℤ, (0.2044 : ℝ) ≤ pA * Real.cos (j * (π / 3) - x)) ∨ ∃ j : ℤ, (0.2044 : ℝ) ≤ pR * Real.cos (j * (π / 3) + π / 2 - x) := by
  obtain ⟨n, hn⟩ := exists_near x
  have h6 := tiltDist_le_pi_div_six x 0
  have h0 := tiltDist_nonneg x 0
  have hpi := Real.pi_lt_d6
  have hA := pA_ge
  have hR := pR_ge
  generalize tiltDist x 0 = d at *
  rcases le_total d 0.2497 with hd | hd
  · left
    refine ⟨n, ?_⟩
    rw [show (n : ℝ) * (π / 3) - x = -(x - n * (π / 3)) by ring, Real.cos_neg, ← Real.cos_abs, hn]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := d)
    have h2 : (0.9688 : ℝ) ≤ Real.cos d := by nlinarith
    calc (0.2044 : ℝ) ≤ 0.2110002 * 0.9688 := by norm_num
      _ ≤ pA * Real.cos d := mul_le_mul hA h2 (by norm_num) (by linarith)
  · right
    have h1 := Real.one_sub_sq_div_two_le_cos (x := π / 6 - d)
    have h2 : (0.96245 : ℝ) ≤ Real.cos (π / 6 - d) := by nlinarith
    have h3 : (0.2044 : ℝ) ≤ pR * Real.cos (π / 6 - d) := by
      calc (0.2044 : ℝ) ≤ 0.2124023 * 0.96245 := by norm_num
        _ ≤ pR * Real.cos (π / 6 - d) := mul_le_mul hR h2 (by norm_num) (by linarith)
    rcases abs_cases (x - n * (π / 3)) with ⟨h, -⟩ | ⟨h, -⟩
    · refine ⟨n - 1, ?_⟩
      rw [show ((n - 1 : ℤ) : ℝ) * (π / 3) + π / 2 - x = π / 6 - d by push_cast; linarith]
      exact h3
    · refine ⟨n - 2, ?_⟩
      rw [show ((n - 2 : ℤ) : ℝ) * (π / 3) + π / 2 - x = -(π / 6 - d) by push_cast; linarith, Real.cos_neg]
      exact h3
theorem existsWave_of_condC (hR : CondC phiR) (hA : CondC phiA) : ExistsWave 0.2044 := by
  obtain ⟨C, hC⟩ := wavesR hR
  obtain ⟨D, hD⟩ := wavesA hA
  refine ⟨max C D, fun θ o ν hν => ?_⟩
  obtain ⟨φ, -, rfl⟩ := exists_e_eq hν
  rcases twelve_directions (φ - θ) with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine ⟨_, _, (hD θ o j).mono (le_max_right _ _), ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + j * (π / 3) - φ = j * (π / 3) - (φ - θ) by ring]
    exact hj
  · refine ⟨_, _, (hC θ o j).mono (le_max_left _ _), ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + j * (π / 3) + π / 2 - φ = j * (π / 3) + π / 2 - (φ - θ) by ring]
    exact hj
theorem wave_across_row (hR : CondC phiR) : ∃ C : ℝ, ∀ (θ : ℝ) (o ν : R2d), ‖ν‖ = 1 → inner ℝ ν (e θ) = 0 →
    ∃ (Φ : R2d → R2d → ℝ) (P : R2d), Wave θ o Φ P C ∧ 0.2124023 ≤ inner ℝ P ν := by
  obtain ⟨C, hC⟩ := wavesR hR
  refine ⟨C, fun θ o ν hν h0 => ?_⟩
  obtain ⟨φ, -, rfl⟩ := exists_e_eq hν
  rw [inner_e_e] at h0
  have h1 : Real.sin (φ - θ) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (φ - θ)
    rw [h0] at this
    linarith
  have hR := pR_ge
  have h2 : (Real.sin (φ - θ) - 1) * (Real.sin (φ - θ) + 1) = 0 := by linarith [sq (Real.sin (φ - θ))]
  rcases mul_eq_zero.1 h2 with h | h
  · refine ⟨_, _, hC θ o 0, ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + ((0 : ℤ) : ℝ) * (π / 3) + π / 2 - φ = π / 2 - (φ - θ) by push_cast; ring,
      Real.cos_pi_div_two_sub, show Real.sin (φ - θ) = 1 by linarith, mul_one]
    exact hR
  · refine ⟨_, _, hC θ o 3, ?_⟩
    rw [real_inner_smul_left, inner_e_e, show θ + ((3 : ℤ) : ℝ) * (π / 3) + π / 2 - φ = π / 2 - (φ - θ) + π by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_two_sub, show Real.sin (φ - θ) = -1 by linarith]
    linarith
end
end E99Hoop
end
