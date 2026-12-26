import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part035
import Conjectures.Erdos.P99.Part039
import Conjectures.Erdos.P99.Part040
import Conjectures.Erdos.P99.Part041
import Conjectures.Erdos.P99.Part043
import Conjectures.Erdos.P99.Part044
import Conjectures.Erdos.P99.Part045
import Conjectures.Erdos.P99.Part046
import Conjectures.Erdos.P99.Part047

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

section -- Erdos99Lean.Z3Hull
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem exists_mem_segment_of_not_mem_interior {s : Set R2d} {x : R2d}
    (hx : x ∈ convexHull ℝ s) (hxi : x ∉ interior (convexHull ℝ s)) :
    ∃ a ∈ s, ∃ b ∈ s, x ∈ segment ℝ a b := by
  obtain ⟨ι, hι, z, w, hzs, hai, hw0, hw1, hxw⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [finrank_euclideanSpace_fin] at h2
    omega
  rcases (show Fintype.card ι = 3 ∨ Fintype.card ι ≤ 2 by omega) with h3 | h2
  · exfalso
    have htot : affineSpan ℝ (Set.range z) = ⊤ := by
      rw [hai.affineSpan_eq_top_iff_card_eq_finrank_add_one, finrank_euclideanSpace_fin, h3]
    let b : AffineBasis ι ℝ R2d := ⟨z, hai, htot⟩
    have hbz : ⇑b = z := rfl
    have hxa : x = Finset.univ.affineCombination ℝ z w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      exact hxw.symm
    have hcoord : ∀ i, 0 < b.coord i x := by
      intro i
      rw [hxa, ← hbz, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw1]
      exact hw0 i
    have hint : x ∈ interior (convexHull ℝ (Set.range b)) := by
      rw [b.interior_convexHull]
      exact hcoord
    rw [hbz] at hint
    exact hxi (interior_mono (convexHull_mono hzs) hint)
  · have hpos : 0 < Fintype.card ι := by
      by_contra h0
      have he : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hw1
      exact zero_ne_one hw1
    rcases (show Fintype.card ι = 1 ∨ Fintype.card ι = 2 by omega) with h1 | h2'
    · rw [← Finset.card_univ] at h1
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
      rw [hi, Finset.sum_singleton] at hw1 hxw
      rw [hw1, one_smul] at hxw
      exact ⟨z i, hzs ⟨i, rfl⟩, z i, hzs ⟨i, rfl⟩, hxw ▸ left_mem_segment ℝ _ _⟩
    · rw [← Finset.card_univ] at h2'
      obtain ⟨i, j, hij, hu⟩ := Finset.card_eq_two.1 h2'
      rw [hu, Finset.sum_pair hij] at hw1 hxw
      exact ⟨z i, hzs ⟨i, rfl⟩, z j, hzs ⟨j, rfl⟩,
        ⟨w i, w j, (hw0 i).le, (hw0 j).le, hw1, hxw⟩⟩
theorem exists_isPreconnected_of_chain {A : Finset R2d} {a w : R2d} (ha : a ∈ coreDrawingR A)
    (h : Relation.ReflTransGen (fun x y => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) a w) :
    ∃ S ⊆ coreDrawingR A, IsPreconnected S ∧ a ∈ S ∧ w ∈ S := by
  induction h with
  | refl =>
    exact ⟨{a}, Set.singleton_subset_iff.2 ha, isPreconnected_singleton, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨S, hSD, hS, haS, hbS⟩ := ih
    refine ⟨S ∪ segment ℝ b c, Set.union_subset hSD ?_, ?_, Or.inl haS,
      Or.inr (right_mem_segment ℝ b c)⟩
    · intro x hx
      exact (mem_coreDrawingR A x).2 (Or.inr ⟨b, hbc.1, c, hbc.2.1, hbc.2.2, hx⟩)
    · exact hS.union b hbS (left_mem_segment ℝ b c) (convex_segment b c).isPreconnected
theorem IsPinned.exists_isPreconnected_diamPoint {A : Finset R2d} (hA : IsPinned A) {x : R2d}
    (hx : x ∈ coreDrawingR A) :
    ∃ S ⊆ coreDrawingR A, IsPreconnected S ∧ x ∈ S ∧ ∃ t ∈ diamPoints A, t ∈ S := by
  obtain ⟨a, haC, S₀, hS₀D, hS₀, hxS₀, haS₀⟩ : ∃ a ∈ core A, ∃ S₀ ⊆ coreDrawingR A,
      IsPreconnected S₀ ∧ x ∈ S₀ ∧ a ∈ S₀ := by
    rcases (mem_coreDrawingR A x).1 hx with h | ⟨p, hp, q, hq, hpq, hxs⟩
    · exact ⟨x, h, {x}, Set.singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, rfl⟩
    · refine ⟨p, hp, segment ℝ p q, ?_, (convex_segment p q).isPreconnected, hxs,
        left_mem_segment ℝ p q⟩
      intro w hw
      exact (mem_coreDrawingR A w).2 (Or.inr ⟨p, hp, q, hq, hpq, hw⟩)
  obtain ⟨t, htK, htT⟩ := hA.exists_diamPoint_mem_unitComp haC
  have haD : a ∈ coreDrawingR A := (mem_coreDrawingR A a).2 (Or.inl haC)
  obtain ⟨S, hSD, hS, haS, htS⟩ := exists_isPreconnected_of_chain haD (mem_unitComp_iff.1 htK).2
  exact ⟨S₀ ∪ S, Set.union_subset hS₀D hSD, hS₀.union a haS₀ haS hS, Or.inl hxS₀, t, htT,
    Or.inr htS⟩
def innerBody (A : Finset R2d) (ρ : ℝ) : Set R2d :=
  {z | Metric.ball z ρ ⊆ convexHull ℝ (A : Set R2d)}
theorem mem_innerBody (A : Finset R2d) (ρ : ℝ) (z : R2d) :
    z ∈ innerBody A ρ ↔ Metric.ball z ρ ⊆ convexHull ℝ (A : Set R2d) := Iff.rfl
theorem convex_innerBody (A : Finset R2d) (ρ : ℝ) : Convex ℝ (innerBody A ρ) :=
  convex_iff_segment_subset.2 fun _ hx _ hy _ hz =>
    ball_subset_of_mem_segment (convex_convexHull ℝ _) hx hy hz
theorem innerBody_subset_interior (A : Finset R2d) {ρ : ℝ} (hρ : 0 < ρ) :
    innerBody A ρ ⊆ interior (convexHull ℝ (A : Set R2d)) :=
  fun _ hz => interior_maximal hz Metric.isOpen_ball (Metric.mem_ball_self hρ)
def freeCentres (A : Finset R2d) (ρ : ℝ) : Set R2d :=
  {z | Metric.ball z ρ ⊆ convexHull ℝ (A : Set R2d) ∧ ∀ x ∈ Metric.ball z ρ, x ∉ coreDrawingR A}
theorem mem_freeCentres (A : Finset R2d) (ρ : ℝ) (z : R2d) :
    z ∈ freeCentres A ρ ↔ Metric.ball z ρ ⊆ convexHull ℝ (A : Set R2d) ∧
      ∀ x ∈ Metric.ball z ρ, x ∉ coreDrawingR A := Iff.rfl
theorem freeCentres_subset_innerBody (A : Finset R2d) (ρ : ℝ) :
    freeCentres A ρ ⊆ innerBody A ρ := fun _ hz => hz.1
theorem two_le_card_core {A : Finset R2d} (hC : (core A).Nonempty) : 2 ≤ (core A).card := by
  obtain ⟨p, hp⟩ := hC
  obtain ⟨hpA, q, hqA, hpq⟩ := (mem_core A p).1 hp
  have hqC : q ∈ core A := (mem_core A q).2 ⟨hqA, p, hpA, by rw [dist_comm]; exact hpq⟩
  have hne : p ≠ q := by
    rintro rfl
    rw [dist_self] at hpq
    exact zero_ne_one hpq
  have h1 := Finset.one_lt_card.2 ⟨p, hp, q, hqC, hne⟩
  omega
theorem half_lt_of_sq_gt {A : Finset R2d} (hC : (core A).Nonempty) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : 4 * ((core A).card : ℝ) - 31 / 4 < ρ ^ 2) : 1 / 2 < ρ := by
  have h2 : (2 : ℝ) ≤ ((core A).card : ℝ) := by exact_mod_cast two_le_card_core hC
  nlinarith
theorem IsPinned.segment_freeCentres {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hpoly : ∀ F ∈ coreFaces A, Bornology.IsBounded F → ∃ P : Finset ℂ, IsFacePolygon A F P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 4 * ((core A).card : ℝ) - 31 / 4 < ρ ^ 2)
    {z₁ z₂ : R2d} (hz₁ : z₁ ∈ freeCentres A ρ) (hz₂ : z₂ ∈ freeCentres A ρ) :
    ∀ x ∈ segment ℝ z₁ z₂, x ∉ coreDrawingR A := by
  intro x hxs hxD
  have hρ' := half_lt_of_sq_gt (core_nonempty_of_mem_coreDrawingR hxD) hρ0 hρ
  have hb := hA.separation_bound_any hsep htf hpoly ρ hρ' hz₁.1 hz₂.1 ⟨x, hxs, hxD⟩
    (Or.inl hz₁.2)
  linarith
theorem IsPinned.hull_form {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hpoly : ∀ F ∈ coreFaces A, Bornology.IsBounded F → ∃ P : Finset ℂ, IsFacePolygon A F P)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : 4 * ((core A).card : ℝ) - 31 / 4 < ρ ^ 2) :
    (∀ z₁ ∈ freeCentres A ρ, ∀ z₂ ∈ freeCentres A ρ, ∀ x ∈ segment ℝ z₁ z₂,
        x ∉ coreDrawingR A) ∧
      (∀ x ∈ convexHull ℝ (freeCentres A ρ), x ∉ coreDrawingR A) ∧
      ((freeCentres A ρ).Nonempty → ∃ F ∈ coreFaces A,
        ∀ x ∈ convexHull ℝ (freeCentres A ρ), Erdos99.toC x ∈ F) := by
  have hseg : ∀ z₁ ∈ freeCentres A ρ, ∀ z₂ ∈ freeCentres A ρ, ∀ x ∈ segment ℝ z₁ z₂,
      x ∉ coreDrawingR A :=
    fun z₁ hz₁ z₂ hz₂ => hA.segment_freeCentres hsep htf hpoly hρ0 hρ hz₁ hz₂
  have hhull : ∀ x ∈ convexHull ℝ (freeCentres A ρ), x ∉ coreDrawingR A := by
    intro p hp hpD
    rw [convexHull_eq_union (𝕜 := ℝ)] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨t, hts, -, hpt⟩ := hp
    have hΔc : IsClosed (convexHull ℝ (t : Set R2d)) :=
      (t.finite_toSet.isCompact_convexHull ℝ).isClosed
    have hΔint : convexHull ℝ (t : Set R2d) ⊆ interior (convexHull ℝ (A : Set R2d)) :=
      (convexHull_min (hts.trans (freeCentres_subset_innerBody A ρ)) (convex_innerBody A ρ)).trans
        (innerBody_subset_interior A hρ0)
    obtain ⟨S, hSD, hS, hpS, t₀, ht₀T, ht₀S⟩ := hA.exists_isPreconnected_diamPoint hpD
    have ht₀Δ : t₀ ∉ convexHull ℝ (t : Set R2d) :=
      fun h => diamPoint_not_mem_interior_convexHull A ht₀T (hΔint h)
    obtain ⟨x, hxS, hxfr⟩ := meets_frontier_of_isPreconnected hS hpS hpt ht₀S ht₀Δ
    have hxΔ : x ∈ convexHull ℝ (t : Set R2d) := hΔc.closure_eq ▸ frontier_subset_closure hxfr
    have hxni : x ∉ interior (convexHull ℝ (t : Set R2d)) := by
      rw [← closure_sdiff_interior] at hxfr
      exact hxfr.2
    obtain ⟨a, ha, b, hb, hxab⟩ := exists_mem_segment_of_not_mem_interior hxΔ hxni
    exact hseg a (hts ha) b (hts hb) x hxab (hSD hxS)
  refine ⟨hseg, hhull, ?_⟩
  rintro ⟨z, hz⟩
  have hzD : z ∉ coreDrawingR A := hz.2 z (Metric.mem_ball_self hρ0)
  obtain ⟨F, hF, hzF⟩ := exists_mem_coreFace hzD
  exact ⟨F, hF, subset_coreFace hF (convex_convexHull ℝ _).isPreconnected hhull
    (subset_convexHull ℝ _ hz) hzF⟩
theorem IsNormalForm.hull_form {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : 4 * ((core A).card : ℝ) - 31 / 4 < ρ ^ 2) :
    (∀ z₁ ∈ freeCentres A ρ, ∀ z₂ ∈ freeCentres A ρ, ∀ x ∈ segment ℝ z₁ z₂,
        x ∉ coreDrawingR A) ∧
      (∀ x ∈ convexHull ℝ (freeCentres A ρ), x ∉ coreDrawingR A) ∧
      ((freeCentres A ρ).Nonempty → ∃ F ∈ coreFaces A,
        ∀ x ∈ convexHull ℝ (freeCentres A ρ), Erdos99.toC x ∈ F) :=
  hA.isPinned.hull_form hsep htf (fun _ hF hb => hA.exists_facePolygon hsep hF hb) ρ hρ0 hρ
theorem IsNormalForm.hull_form_of_le {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 2 * Real.sqrt ((core A).card : ℝ) ≤ ρ) :
    (∀ x ∈ convexHull ℝ (freeCentres A ρ), x ∉ coreDrawingR A) ∧
      ((freeCentres A ρ).Nonempty → ∃ F ∈ coreFaces A,
        ∀ x ∈ convexHull ℝ (freeCentres A ρ), Erdos99.toC x ∈ F) := by
  rcases (core A).eq_empty_or_nonempty with hC | hC
  · have hnone : ∀ x, x ∉ coreDrawingR A := fun x hx => by
      have := core_nonempty_of_mem_coreDrawingR hx
      rw [hC] at this
      exact Finset.not_nonempty_empty this
    refine ⟨fun x _ => hnone x, ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨F, hF, hzF⟩ := exists_mem_coreFace (hnone z)
    exact ⟨F, hF, subset_coreFace hF (convex_convexHull ℝ _).isPreconnected (fun x _ => hnone x)
      (subset_convexHull ℝ _ hz) hzF⟩
  · have h2 : (2 : ℝ) ≤ ((core A).card : ℝ) := by exact_mod_cast two_le_card_core hC
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ ((core A).card : ℝ) by positivity)
    have hs0 : 0 < Real.sqrt ((core A).card : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hρ0 : 0 < ρ := by linarith
    have hsq : 4 * ((core A).card : ℝ) - 31 / 4 < ρ ^ 2 := by nlinarith
    exact (hA.hull_form hsep htf ρ hρ0 hsq).2
end Erdos99Lean
end

section -- Erdos99Lean.PocketSides
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem det2_eq (u x : R2d) : Erdos99.det2 u x = u 0 * x 1 - u 1 * x 0 := rfl
theorem mem_of_mem_cSides {S : Finset ℂ} {x y : ℂ} (h : s(x, y) ∈ Erdos99.cSides S) :
    x ∈ S ∧ y ∈ S := by
  unfold Erdos99.cSides at h
  obtain ⟨⟨p1, p2⟩, hp, heq⟩ := Finset.mem_image.1 h
  obtain ⟨hpS, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpS
  rcases Sym2.eq_iff.1 heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2]
    exact ⟨h1, h2⟩
  · rw [← e1, ← e2]
    exact ⟨h2, h1⟩
theorem IsNormalForm.det2_mid_pos {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) {v w v' w' : R2d} (hs : IsEdgeT A v w) (hs' : IsEdgeT A v' w')
    (hne : s(v, w) ≠ s(v', w')) :
    0 < Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) := by
  have h1 := hs.2.2.2 v' hs'.1
  have h2 := hs.2.2.2 w' hs'.2.1
  have e : Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) =
      (Erdos99.det2 (w - v) (v' - v) + Erdos99.det2 (w - v) (w' - v)) / 2 := by
    simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [e]
  by_contra hle
  have h1' : Erdos99.det2 (w - v) (v' - v) = 0 := by linarith
  have h2' : Erdos99.det2 (w - v) (w' - v) = 0 := by linarith
  have hsC : Erdos99.IsCcwHullSide (core A) v w := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hB := hA.mem_hullVertices_of_mem_frontier
  have hv' := Erdos99.no_point_on_side hB hsC (hTC hs'.1)
    (Erdos99.mem_segment_of_det2_zero hsC (hTC hs'.1) h1')
  have hw' := Erdos99.no_point_on_side hB hsC (hTC hs'.2.1)
    (Erdos99.mem_segment_of_det2_zero hsC (hTC hs'.2.1) h2')
  have hvw' := hs'.2.2.1
  apply hne
  rcases hv' with h | h <;> rcases hw' with h' | h'
  · exact absurd (h.trans h'.symm) hvw'
  · rw [h, h']
  · rw [h, h']
    exact Sym2.eq_swap
  · exact absurd (h.trans h'.symm) hvw'
theorem toC_mem_interior_of_four {S : Finset ℂ}
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) {v w v' w' : R2d}
    (hv : Erdos99.toC v ∈ S) (hw : Erdos99.toC w ∈ S) (hv' : Erdos99.toC v' ∈ S)
    (hw' : Erdos99.toC w' ∈ S)
    (hD : Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) ≠ 0) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) :
    Erdos99.toC ((1 - s) • ((1 / 2 : ℝ) • (v + w)) + s • ((1 / 2 : ℝ) • (v' + w'))) ∈
      interior (convexHull ℝ (S : Set ℂ)) := by
  by_contra hZ
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ (S : Set ℂ)).interior
    isOpen_interior hZ
  have hKcl : IsClosed (convexHull ℝ (S : Set ℂ)) := (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hKsub : convexHull ℝ (S : Set ℂ) ⊆ closure (interior (convexHull ℝ (S : Set ℂ))) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint,
      hKcl.closure_eq]
  set Z := Erdos99.toC ((1 - s) • ((1 / 2 : ℝ) • (v + w)) + s • ((1 / 2 : ℝ) • (v' + w'))) with hZdef
  have hle : ∀ y ∈ S, f y ≤ f Z := by
    intro y hy
    have hyK : y ∈ closure {x | f x ≤ f Z} :=
      closure_mono (fun x hx => (hf x hx).le) (hKsub (subset_convexHull ℝ _ (Finset.mem_coe.2 hy)))
    rwa [(isClosed_le f.continuous continuous_const).closure_eq] at hyK
  have hg : ∀ (a b : ℝ) (x y : R2d), f (Erdos99.toC (a • x + b • y)) =
      a * f (Erdos99.toC x) + b * f (Erdos99.toC y) := by
    intro a b x y
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hgsub : ∀ x y : R2d, f (Erdos99.toC (x - y)) = f (Erdos99.toC x) - f (Erdos99.toC y) := by
    intro x y
    rw [map_sub, map_sub]
  have hfZ : f Z = (1 - s) / 2 * (f (Erdos99.toC v) + f (Erdos99.toC w)) +
      s / 2 * (f (Erdos99.toC v') + f (Erdos99.toC w')) := by
    rw [hZdef, hg, smul_add, smul_add, hg, hg]
    ring
  have a1 := hle _ hv
  have a2 := hle _ hw
  have a3 := hle _ hv'
  have a4 := hle _ hw'
  have hsum : (1 - s) / 2 * (f Z - f (Erdos99.toC v)) + (1 - s) / 2 * (f Z - f (Erdos99.toC w)) +
      s / 2 * (f Z - f (Erdos99.toC v')) + s / 2 * (f Z - f (Erdos99.toC w')) = 0 := by
    rw [hfZ]
    ring
  have p1 : 0 ≤ (1 - s) / 2 * (f Z - f (Erdos99.toC v)) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (1 - s) / 2 * (f Z - f (Erdos99.toC w)) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ s / 2 * (f Z - f (Erdos99.toC v')) := mul_nonneg (by linarith) (by linarith)
  have p4 : 0 ≤ s / 2 * (f Z - f (Erdos99.toC w')) := mul_nonneg (by linarith) (by linarith)
  have q1 : f Z - f (Erdos99.toC v) = 0 := by
    have : (1 - s) / 2 * (f Z - f (Erdos99.toC v)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have q2 : f Z - f (Erdos99.toC w) = 0 := by
    have : (1 - s) / 2 * (f Z - f (Erdos99.toC w)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have q3 : f Z - f (Erdos99.toC v') = 0 := by
    have : s / 2 * (f Z - f (Erdos99.toC v')) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have q4 : f Z - f (Erdos99.toC w') = 0 := by
    have : s / 2 * (f Z - f (Erdos99.toC w')) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hd0 : f (Erdos99.toC (w - v)) = 0 := by
    rw [hgsub]
    linarith
  have hk0 : f (Erdos99.toC ((1 / 2 : ℝ) • (v' + w') - v)) = 0 := by
    rw [hgsub, show (1 / 2 : ℝ) • (v' + w') = (1 / 2 : ℝ) • v' + (1 / 2 : ℝ) • w' from smul_add _ _ _,
      hg]
    linarith
  obtain ⟨g0, hg0⟩ := hint
  set x : R2d := Erdos99.toC.symm (g0 - Z) with hxdef
  have hcr := det2_cramer (w - v) ((1 / 2 : ℝ) • (v' + w') - v) x
  have hfx : Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) * f (Erdos99.toC x) = 0 := by
    have e1 := congrArg (fun y => f (Erdos99.toC y)) hcr
    rw [map_smul, map_smul, smul_eq_mul, hg, hd0, hk0, mul_zero, mul_zero, add_zero] at e1
    exact e1
  have hx0 : f (Erdos99.toC x) = 0 := by
    rcases mul_eq_zero.1 hfx with h | h
    · exact absurd h hD
    · exact h
  rw [hxdef, LinearIsometryEquiv.apply_symm_apply, map_sub] at hx0
  have := hf g0 hg0
  linarith
noncomputable def sepFun (v w v' w' p : R2d) : ℝ :=
  Erdos99.det2 ((1 / 2 : ℝ) • (v' + w') - (1 / 2 : ℝ) • (v + w)) (p - (1 / 2 : ℝ) • (v + w))
theorem sepFun_left (v w v' w' : R2d) :
    sepFun v w v' w' v = Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) / 2 := by
  unfold sepFun
  simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring
theorem sepFun_right (v w v' w' : R2d) :
    sepFun v w v' w' w = -(Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) / 2) := by
  unfold sepFun
  simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring
theorem IsNormalForm.sepFun_unit_step {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) {v w v' w' : R2d} (hs : IsEdgeT A v w) (hs' : IsEdgeT A v' w')
    (hlong : 1 < dist v w) (hlong' : 1 < dist v' w') (hne : s(v, w) ≠ s(v', w'))
    {S : Finset ℂ} (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    (hP : pocket A v w = interior (convexHull ℝ (S : Set ℂ)))
    (hfree : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ pocket A v w)
    (hvS : Erdos99.toC v ∈ S) (hwS : Erdos99.toC w ∈ S) (hv'S : Erdos99.toC v' ∈ S)
    (hw'S : Erdos99.toC w' ∈ S) {a b : R2d} (ha : a ∈ A) (hb : b ∈ A) (hab : dist a b = 1)
    (hpos : 0 < sepFun v w v' w' a) : 0 < sepFun v w v' w' b := by
  by_contra hbn0
  have hbn := not_lt.1 hbn0
  have hsC : Erdos99.IsCcwHullSide (core A) v w := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hsC' : Erdos99.IsCcwHullSide (core A) v' w' :=
    (hA.isCcwHullSide_core_iff_edgeT hTC v' w').2 hs'
  have hG := hA.det2_mid_pos hTC hs hs' hne
  have hG' := hA.det2_mid_pos hTC hs' hs (Ne.symm hne)
  set m : R2d := (1 / 2 : ℝ) • (v + w) with hm
  set m' : R2d := (1 / 2 : ℝ) • (v' + w') with hm'
  set Fa := sepFun v w v' w' a with hFa
  set Fb := sepFun v w v' w' b with hFb
  have hden : 0 < Fa - Fb := by linarith
  set t := Fa / (Fa - Fb) with ht
  have ht0 : 0 < t := div_pos hpos hden
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hden]
    linarith
  set z : R2d := a + t • (b - a) with hz
  have hzs : z ∈ segment ℝ a b := by
    rw [segment_eq_image']
    exact ⟨t, ⟨ht0.le, ht1⟩, rfl⟩
  have hFz : Erdos99.det2 (m' - m) (z - m) = 0 := by
    have e : Erdos99.det2 (m' - m) (z - m) = Fa + t * (Fb - Fa) := by
      rw [hFa, hFb]
      unfold sepFun
      rw [hz, hm, hm']
      simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rw [e, ht]
    field_simp
    ring
  have hu : m' - m ≠ 0 := by
    intro h0
    have : Fa = 0 := by
      rw [hFa]
      unfold sepFun
      rw [← hm, ← hm', h0]
      simp [det2_eq]
    linarith
  obtain ⟨σ, hσ⟩ := Erdos99.eq_smul_of_det2_eq_zero hu hFz
  have hzσ : z = m + σ • (m' - m) := by
    rw [← hσ]
    abel
  have hL := unit_segment_left_of_hullSide hsC ha hb hab z hzs
  have hL' := unit_segment_left_of_hullSide hsC' ha hb hab z hzs
  have eL : Erdos99.det2 (w - v) (z - v) = σ * Erdos99.det2 (w - v) (m' - v) := by
    rw [hzσ, hm, hm']
    simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have eL' : Erdos99.det2 (w' - v') (z - v') = (1 - σ) * Erdos99.det2 (w' - v') (m - v') := by
    rw [hzσ, hm, hm']
    simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hσ0 : 0 ≤ σ := by
    by_contra hneg0
    have hneg := not_le.1 hneg0
    have : σ * Erdos99.det2 (w - v) (m' - v) < 0 := mul_neg_of_neg_of_pos hneg hG
    linarith
  have hσ1 : σ ≤ 1 := by
    by_contra hgt0
    have hgt := not_le.1 hgt0
    have : (1 - σ) * Erdos99.det2 (w' - v') (m - v') < 0 := mul_neg_of_neg_of_pos (by linarith) hG'
    linarith
  rcases hσ0.lt_or_eq with hσpos | hσz
  · rcases hσ1.lt_or_eq with hσlt | hσo
    ·
      have hzc : z = (1 - σ) • m + σ • m' := by
        rw [hzσ, smul_sub, sub_smul, one_smul]
        abel
      have hin := toC_mem_interior_of_four hint hvS hwS hv'S hw'S hG.ne' hσpos hσlt
      rw [← hm, ← hm', ← hzc, ← hP] at hin
      exact hfree a ha b hb hab z hzs hin
    ·
      have hzm : z = m' := by
        rw [hzσ, hσo, one_smul]
        abel
      have hmo : z ∈ openSegment ℝ v' w' := by
        rw [hzm]
        exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hm', smul_add]⟩
      have he := hA.eq_of_unit_segment_meets_openSegment hsC' ha hb hab hzs hmo
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hab
        linarith
      · rw [h1, h2, dist_comm] at hab
        linarith
  ·
    have hzm : z = m := by
      rw [hzσ, ← hσz, zero_smul, add_zero]
    have hmo : z ∈ openSegment ℝ v w := by
      rw [hzm]
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hm, smul_add]⟩
    have he := hA.eq_of_unit_segment_meets_openSegment hsC ha hb hab hzs hmo
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hab
      linarith
    · rw [h1, h2, dist_comm] at hab
      linarith
theorem IsNormalForm.pocketSidesUnit {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) : PocketSidesUnit A v w := by
  obtain ⟨hPf, -, -, -, -, hfree, S, -, -, hFS, hbd, hside, hsides⟩ :=
    hA.pocket_spec_T hTC hsep hs hlong
  rw [pocketSidesUnit_iff hbd]
  intro e he hne
  rcases hsides e he with hu | ⟨v', w', hs', rfl⟩
  · exact hu
  by_cases h1 : dist v' w' = 1
  · exact ⟨v', hTC hs'.1, w', hTC hs'.2.1, h1, rfl⟩
  exfalso
  have hlong' : 1 < dist v' w' :=
    lt_of_le_of_ne (hsep v' (diamPoints_subset A hs'.1) w' (diamPoints_subset A hs'.2.1) hs'.2.2.1)
      (Ne.symm h1)
  have hne' : s(v, w) ≠ s(v', w') := by
    intro h
    apply hne
    rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2]
    · rw [← e1, ← e2]
      exact Sym2.eq_swap
  obtain ⟨hvS, hwS⟩ := mem_of_mem_cSides hside
  obtain ⟨hv'S, hw'S⟩ := mem_of_mem_cSides he
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := by
    obtain ⟨x, hx, hxP⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    refine ⟨x, ?_⟩
    rw [← hFS, hxP]
    exact mem_connectedComponentIn hx
  have hG := hA.det2_mid_pos hTC hs hs' hne'
  have key : ∀ y, Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) v y →
      0 < sepFun v w v' w' y := by
    intro y hy
    induction hy with
    | refl =>
      rw [sepFun_left]
      linarith
    | tail _ hr ih =>
      exact hA.sepFun_unit_step hTC hs hs' hlong hlong' hne' hint hFS hfree hvS hwS hv'S hw'S
        (core_subset A hr.1) (core_subset A hr.2.1) hr.2.2 ih
  have h2 := key w (hSt v (hTC hs.1) w (hTC hs.2.1))
  rw [sepFun_right] at h2
  linarith
theorem IsLexMinimalOptimum.pocketSidesUnit {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) : PocketSidesUnit A v w :=
  h.isNormalForm.pocketSidesUnit (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq) hs hlong
theorem pocketSidesUnit_of_lexMin :
    ∀ (n : ℕ) (A : Finset R2d), IsLexMinimalOptimum n A → ∀ v w : R2d, IsEdgeT A v w →
      1 < dist v w → PocketSidesUnit A v w :=
  fun _ _ h _ _ hs hlong => h.pocketSidesUnit hs hlong
theorem IsLexMinimalOptimum.b3_prime {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) :
    (∀ v w : R2d, IsEdgeT A v w → 1 < dist v w → PocketSidesUnit A v w) ∧
      (Erdos99.contactGraph (core A)).Connected :=
  ⟨fun _ _ hs hlong => h.pocketSidesUnit hs hlong, unitGraph_core_connected h⟩
end Erdos99Lean
end

section -- E99Hoop.Slim.S03.FrontW
namespace E99Hoop.Slim.S03
open E99Hoop.PairCert
theorem xW_holds : XWStmt :=
  xWStmt slotStmt rotWStmt mulWStmt (cornerWStmt slotStmt (wideTStmt slotStmt) rotWStmt) (denseEStmt slotStmt)
end E99Hoop.Slim.S03
end

section -- E99Hoop.Cert.CircSum
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert.CT
noncomputable section
open Sound Sound.Bounds in
theorem wsum_le_of {T : List IntWave} {C : StepConst} (hC : StepBounds (T.map IntWave.toCoef) C) {ns : List (ℤ × ℕ)} (hns : spans ns)
    (hT : ∀ r ∈ T, RowOK r ∧ RowN r) (κ : Key) (hok : ∀ n ∈ ns, nodeOK T [κ] n = true) (hj : κ.j = 0) (hW : κ.W = T.map (wN 0 true))
    (hM : C.c21 * (10 / 36) * 2 ^ 21 ≤ (κ.M : ℝ)) (hc : (κ.C : ℝ) ≤ 3 / 10 * 2 ^ 64) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map changed) 0 0 t ≤ 3 / 10 := by
  have hT1 : ∀ r ∈ T, RowOK r := fun r hr => (hT r hr).1
  have dn : ∀ r : IntWave, r ∈ T → Bounds.gw 0 true r ≤ 10 / 36 * Bounds.gw 1 true r := by
    intro r hr
    have h1 := norm_k_sq r.toCoef
    rw [show ((r.toCoef.p * r.toCoef.p - r.toCoef.p * r.toCoef.q + r.toCoef.q * r.toCoef.q : ℤ) : ℝ) = (nn r : ℝ) from (nn_cast r).symm] at h1
    have h2 : 1 ≤ nn r := by
      have := (hT r hr).2
      simp only [RowN, List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    have h3 : (1 : ℝ) ≤ nn r := by exact_mod_cast h2
    have h6 := Real.pi_gt_d4
    have h9 : 1154 / 1000 ≤ ‖r.toCoef.k‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h1]
      linarith
    have h10 : 36 / 10 ≤ π * ‖r.toCoef.k‖ := by
      norm_num at h6
      nlinarith
    have h11 : Bounds.gw 1 true r = π * ‖r.toCoef.k‖ * Bounds.gw 0 true r := by simp only [Bounds.gw]; ring
    have h12 := mul_le_mul_of_nonneg_right h10 (gw_nonneg (hT1 r hr) 0 true)
    rw [h11]
    linarith
  rw [derivSum_changed_eq_wsum T hT1]
  have h := grid hns hok hT1 (fun r hr t => polSize (hT r hr).2 t) (fun r hr => gw_nonneg (hT1 r hr) 0 true) (wN 0 true)
    (fun r hr => gw_le (hT1 r hr) 0 true) (κ := κ) (by simp) (by rw [hj]; norm_num) hW hM (fun s => by
      rw [hj]
      refine (wsum_le_wsum (10 / 36) dn (0 + 2) s).trans ?_
      have := hC.k21 s
      rw [derivSum_changed_eq_wsum T hT1] at this
      linarith) t
  rw [hj] at h
  exact le_of_mul_le_mul_right (h.trans hc) (by positivity)
theorem norm_gw (w : WaveCoef) (β : ℝ) : ‖gw w β‖ = ‖w.W (e β)‖ := by
  rw [gw, norm_mul, WaveCoef.E, Complex.norm_exp_ofReal_mul_I, mul_one]
theorem gsum_of {T : List IntWave} (hp : GroupPerm T) (h : ∀ t : ℝ, derivSum ((T.map IntWave.toCoef).map changed) 0 0 t ≤ 3 / 10) (β : ℝ) :
    ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10 := by
  simp only [norm_gw]
  rw [sum_groupsW hp (fun w : WaveCoef => ‖w.W (e β)‖) fun w => by
    have : w.conjNeg.W (e β) = (starRingEnd ℂ) (w.W (e β)) := w.W_conjNeg (e β)
    rw [this, Complex.norm_conj]]
  refine le_trans (le_of_eq ?_) (h β)
  simp only [derivSum, pow_zero, one_mul, iteratedDeriv_zero]
def keyR : Sound.Bounds.Key := ⟨0, Sound.Bounds.R.kc40.W, 54060000, 5534023222112865484⟩
def keyA : Sound.Bounds.Key := ⟨0, Sound.Bounds.A.kc40.W, 54060000, 5534023222112865484⟩
theorem okR0 : ∀ n ∈ Sound.Bounds.R.n0, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n0.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR1 : ∀ n ∈ Sound.Bounds.R.n1, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n1.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR2 : ∀ n ∈ Sound.Bounds.R.n2, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n2.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR3 : ∀ n ∈ Sound.Bounds.R.n3, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n3.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR4 : ∀ n ∈ Sound.Bounds.R.n4, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n4.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR5 : ∀ n ∈ Sound.Bounds.R.n5, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n5.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR6 : ∀ n ∈ Sound.Bounds.R.n6, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n6.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR7 : ∀ n ∈ Sound.Bounds.R.n7, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n7.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR8 : ∀ n ∈ Sound.Bounds.R.n8, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n8.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR9 : ∀ n ∈ Sound.Bounds.R.n9, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n9.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR10 : ∀ n ∈ Sound.Bounds.R.n10, Sound.Bounds.nodeOK tableR [keyR] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.R.n10.all (Sound.Bounds.nodeOK tableR [keyR]) = true)
theorem okR : ∀ n ∈ Sound.Bounds.R.nodes, Sound.Bounds.nodeOK tableR [keyR] n = true := by
  intro n hn
  simp only [Sound.Bounds.R.nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact okR0 n hn
  · exact okR1 n hn
  · exact okR2 n hn
  · exact okR3 n hn
  · exact okR4 n hn
  · exact okR5 n hn
  · exact okR6 n hn
  · exact okR7 n hn
  · exact okR8 n hn
  · exact okR9 n hn
  · exact okR10 n hn
theorem okA0 : ∀ n ∈ Sound.Bounds.A.n0, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n0.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA1 : ∀ n ∈ Sound.Bounds.A.n1, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n1.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA2 : ∀ n ∈ Sound.Bounds.A.n2, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n2.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA3 : ∀ n ∈ Sound.Bounds.A.n3, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n3.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA4 : ∀ n ∈ Sound.Bounds.A.n4, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n4.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA5 : ∀ n ∈ Sound.Bounds.A.n5, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n5.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA6 : ∀ n ∈ Sound.Bounds.A.n6, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n6.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA7 : ∀ n ∈ Sound.Bounds.A.n7, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n7.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA8 : ∀ n ∈ Sound.Bounds.A.n8, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n8.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA9 : ∀ n ∈ Sound.Bounds.A.n9, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n9.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA10 : ∀ n ∈ Sound.Bounds.A.n10, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n10.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA11 : ∀ n ∈ Sound.Bounds.A.n11, Sound.Bounds.nodeOK tableA [keyA] n = true := List.all_eq_true.1 (by decide +kernel : Sound.Bounds.A.n11.all (Sound.Bounds.nodeOK tableA [keyA]) = true)
theorem okA : ∀ n ∈ Sound.Bounds.A.nodes, Sound.Bounds.nodeOK tableA [keyA] n = true := by
  intro n hn
  simp only [Sound.Bounds.A.nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact okA0 n hn
  · exact okA1 n hn
  · exact okA2 n hn
  · exact okA3 n hn
  · exact okA4 n hn
  · exact okA5 n hn
  · exact okA6 n hn
  · exact okA7 n hn
  · exact okA8 n hn
  · exact okA9 n hn
  · exact okA10 n hn
  · exact okA11 n hn
theorem gsum_R (β : ℝ) : ((groupsW tableR).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10 :=
  gsum_of groups_perm_R (wsum_le_of Sound.stepBounds_R Sound.Bounds.R.spans_nodes Sound.Bounds.R.rows keyR okR rfl (by decide +kernel)
    (by norm_num [keyR, constR]) (by norm_num [keyR])) β
theorem gsum_A (β : ℝ) : ((groupsW tableA).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10 :=
  gsum_of groups_perm_A (wsum_le_of Sound.stepBounds_A Sound.Bounds.A.spans_nodes Sound.Bounds.A.rows keyA okA rfl (by decide +kernel)
    (by norm_num [keyA, constA]) (by norm_num [keyA])) β
end
end E99Hoop.PairCert.CT
end

section -- E99Hoop.Cert.GroupSound
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
namespace GroupJoin
theorem six_real {t f0 f1 f2 f3 : ℤ} (h : Six t f0 f1 f2 f3) {D e g0 g1 g2 g3 x r c : ℝ} (hD : 0 < D) (h0 : |(f0 : ℝ) / D - g0| ≤ e) (h1 : |(f1 : ℝ) / D - g1| ≤ e)
    (h2 : |(f2 : ℝ) / D - g2| ≤ e) (h3 : |(f3 : ℝ) / D - g3| ≤ e) (hr : 5 / 4 * e ≤ r) (hc : c = (t : ℝ) / D - x + r) :
    g0 - x ≤ c ∧ -2 * (g0 - x) + 33 * (g1 - x) + 6 * (g2 - x) - (g3 - x) ≤ 36 * c ∧ -5 * (g0 - x) + 54 * (g1 - x) + 27 * (g2 - x) - 4 * (g3 - x) ≤ 72 * c ∧
      -(g0 - x) + 9 * (g1 - x) + 9 * (g2 - x) - (g3 - x) ≤ 16 * c ∧ -4 * (g0 - x) + 27 * (g1 - x) + 54 * (g2 - x) - 5 * (g3 - x) ≤ 72 * c ∧
      -(g0 - x) + 6 * (g1 - x) + 33 * (g2 - x) - 2 * (g3 - x) ≤ 36 * c := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  have he : 0 ≤ e := (abs_nonneg _).trans h0
  have key : ∀ (k0 k1 k2 k3 m : ℤ), k0 * f0 + k1 * f1 + k2 * f2 + k3 * f3 ≤ m * t →
      (k0 : ℝ) * ((f0 : ℝ) / D) + k1 * ((f1 : ℝ) / D) + k2 * ((f2 : ℝ) / D) + k3 * ((f3 : ℝ) / D) ≤ m * ((t : ℝ) / D) := by
    intro k0 k1 k2 k3 m hk
    have hk' : (k0 : ℝ) * f0 + k1 * f1 + k2 * f2 + k3 * f3 ≤ m * t := by exact_mod_cast hk
    have := div_le_div_of_nonneg_right hk' hD.le
    calc (k0 : ℝ) * ((f0 : ℝ) / D) + k1 * ((f1 : ℝ) / D) + k2 * ((f2 : ℝ) / D) + k3 * ((f3 : ℝ) / D) = ((k0 : ℝ) * f0 + k1 * f1 + k2 * f2 + k3 * f3) / D := by ring
      _ ≤ (m * t : ℝ) / D := this
      _ = m * ((t : ℝ) / D) := by ring
  have b0 := key 1 0 0 0 1 (by linarith)
  have b1 := key (-2) 33 6 (-1) 36 (by linarith)
  have b2 := key (-5) 54 27 (-4) 72 (by linarith)
  have b3 := key (-1) 9 9 (-1) 16 (by linarith)
  have b4 := key (-4) 27 54 (-5) 72 (by linarith)
  have b5 := key (-1) 6 33 (-2) 36 (by linarith)
  push_cast at b0 b1 b2 b3 b4 b5
  obtain ⟨l0, u0⟩ := abs_le.1 h0
  obtain ⟨l1, u1⟩ := abs_le.1 h1
  obtain ⟨l2, u2⟩ := abs_le.1 h2
  obtain ⟨l3, u3⟩ := abs_le.1 h3
  subst hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
theorem circSum_shift (ws : List WaveCoef) {v : R2d} (hv : v ∈ latVec 0) (O : R2d) (ω α A₁ A₃ : ℝ) :
    circSum (tablePhi ws) (v + O) ω α A₁ A₃ = circSum (tablePhi ws) O ω α A₁ A₃ := by
  simp only [circSum, add_assoc v, tablePhi_add_lat ws hv]
theorem circSum_turn (Φ : R2d → R2d → ℝ) (O : R2d) (ω α A₁ A₃ : ℝ) (k : ℤ) : circSum Φ O (ω + k * (2 * π)) α A₁ A₃ = circSum Φ O ω α A₁ A₃ := by
  have h1 : ω + k * (2 * π) + 2 * A₃ = ω + 2 * A₃ + k * (2 * π) := by ring
  have h2 : ω + 2 * A₃ + k * (2 * π) + 2 * A₁ = ω + 2 * A₃ + 2 * A₁ + k * (2 * π) := by ring
  simp only [circSum, h1, h2, e_add_int_two_pi]
theorem position {x : ℕ} (hx : x < 48) (y : ℕ) : ∃ (σ : ℤ) (x' : ℕ), (σ = 1 ∨ σ = -1) ∧ x' < 25 ∧
    ∃ v ∈ latVec 0, gridPt x y = v + (((σ * (x' : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3) : R2d)) := by
  by_cases h : x < 25
  · refine ⟨1, x, Or.inl rfl, h, 0, (latVec 0).zero_mem, ?_⟩
    rw [zero_add, gridPt, Int.cast_one, one_mul]
  · refine ⟨-1, 48 - x, Or.inr rfl, by omega, e 0, mem_latVec.2 ⟨1, 0, by simp⟩, ?_⟩
    have h1 : ((x : ℝ) / 48) = 1 + ((-1 : ℤ) : ℝ) * ((48 - x : ℕ) : ℝ) / 48 := by
      rw [Nat.cast_sub hx.le]
      push_cast
      ring
    rw [gridPt, h1, add_smul, one_smul, add_assoc]
def idx (n : ℕ) (j : ℤ) : ℕ := (j % (n : ℤ)).toNat
theorem idx_lt {n : ℕ} (hn : 0 < n) (j : ℤ) : idx n j < n := by
  have h1 := Int.emod_lt_of_pos j (by exact_mod_cast hn : (0 : ℤ) < n)
  have h2 := Int.emod_nonneg j (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)
  unfold idx
  omega
theorem idx_cast {n : ℕ} (hn : 0 < n) (j : ℤ) : ((idx n j : ℕ) : ℤ) = j % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg j (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0))
theorem idx_add {n : ℕ} (hn : 0 < n) (j : ℤ) (k : ℕ) : (idx n j + k) % n = idx n (j + k) := by
  have h : (((idx n j + k) % n : ℕ) : ℤ) = ((idx n (j + k) : ℕ) : ℤ) := by
    rw [Int.natCast_mod, Nat.cast_add, idx_cast hn, idx_cast hn, Int.emod_add_emod]
  exact_mod_cast h
theorem circSum_idx (Φ : R2d → R2d → ℝ) (O : R2d) (α A₁ A₃ : ℝ) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    circSum Φ O (0 + 2 * π * (j : ℝ) / (n : ℝ)) α A₁ A₃ = circSum Φ O (2 * π * ((idx n j : ℕ) : ℝ) / (n : ℝ)) α A₁ A₃ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (j : ℝ) = ((idx n j : ℕ) : ℝ) + n * ((j / (n : ℤ) : ℤ) : ℝ) := by
    have h2 := Int.emod_add_mul_ediv j n
    rw [← idx_cast hn] at h2
    exact_mod_cast h2.symm
  rw [← circSum_turn Φ O (2 * π * ((idx n j : ℕ) : ℝ) / (n : ℝ)) α A₁ A₃ (j / (n : ℤ))]
  congr 1
  rw [h1]
  field_simp
  ring
theorem rec_and2 : ∀ X Z : Bool, @Bool.rec (fun _ => Bool) false X Z = true → Z = true ∧ X = true := by decide
def esOf (P : Par) (G : Glob) (offs : List Off) : List (List (List (List Pr))) :=
  mapL (fun o : Off => eTable P.con G.groups (mapL (powers P.con G.cs G.sn G.cl G.sl G.one G.zero) (wChunks P.con G.sinT G.cosT o.x1 o.x2))) offs
theorem wavesOf_small {Ws : List (List WaveCoef)} (hW : WavesOK Ws) :
    (wavesOf Ws).length = 5 ∧ (∀ g ∈ wavesOf Ws, ∀ w ∈ g, w.q < 5) ∧ ∀ g ∈ wavesOf Ws, g.length ≤ 9 := by
  obtain ⟨h5, hW⟩ := hW
  have key : ∀ g ∈ Ws, g.length ≤ 9 ∧ ∀ w ∈ g, w.q.natAbs ≤ 4 := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hg
    have h1 := hW p (by omega)
    rw [List.getD_eq_getElem _ _ hp] at h1
    exact ⟨h1.1, fun w hw => (h1.2 w hw).2⟩
  refine ⟨by rw [wavesOf, List.length_map, h5], ?_, ?_⟩
  · intro g hg w hw
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    exact Nat.lt_succ_of_le ((key g' hg').2 w' hw')
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    rw [List.length_map]
    exact (key g' hg').1
theorem shape_six {P : Par} {G : Glob} {M : ℕ} {circ : Circ} {xs : List XRow} {td : Dig} {ct sn : ℕ → ℤ} {a : ℕ} {offs : List Off} {s : Shape} {R : ℝ}
    (hP : P.Good) (h5 : G.groups.length = 5) (hq : ∀ g ∈ G.groups, ∀ w ∈ g, w.q < 5) (h9 : ∀ g ∈ G.groups, g.length ≤ 9) (hM : PowOK P G M)
    (hT : CircHolds P G.groups circ td) (hB : CircBd P G.groups td) (hR : TrigHolds P G.tr ct sn) (hb : TrigBd P ct sn) (hsq : TrigSq P ct sn)
    (hx : ∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) (R0 : 1 / 2 ≤ R) (R1 : R ≤ 1) (hO : ∀ o ∈ offs, OffOK P R o ∧ o.f ≤ P.st) (hs : ShapeFits P a offs s) (ht : s.t ≤ 2 * P.k0)
    (hk : shapeOK P.con (twice P.con circ) G.groups G.tr xs a offs (esOf P G offs) s = true) :
    offsOK P.con a offs s = true ∧ ∃ ed : Dig,
      (∀ en < offs.length, ∀ p < 5, ∀ i < waveNum G.groups p, ∀ j < P.n,
        |((ed en p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤
            1 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
          |((ed en p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤
            1 + 2 ^ P.se * (2560 / 2 ^ P.su)) ∧
      ∀ xr ∈ xs, ∀ x : ℕ, XHolds P xr ct sn x → ∀ y < 48, ∀ j < P.n, ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
        Six ((s.t : ℤ) - P.k0) (Vint G.groups ct sn (Xint P td ed (corners P.con a s)) σ x y j) (Vint G.groups ct sn (Xint P td ed (corners P.con a s)) σ x y ((j + 1) % P.n))
          (Vint G.groups ct sn (Xint P td ed (corners P.con a s)) σ x y ((j + 2) % P.n)) (Vint G.groups ct sn (Xint P td ed (corners P.con a s)) σ x y ((j + 3) % P.n)) := by
  obtain ⟨k1, k2⟩ := rec_and2 _ _ hk
  refine ⟨k1, ?_⟩
  have hE : ∀ en : ℕ, ∃ d : ℕ → ℕ → ℕ → ℤ × ℤ, en < offs.length → ETabHolds P G.groups ((esOf P G offs).getD en []) d ∧ EBd P G.groups d ∧
      ∀ p < 5, ∀ i < waveNum G.groups p, ∀ j < P.n,
        |((d p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤
            1 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
          |((d p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang (offs.getD en ⟨0, 0, 0⟩).f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤
            1 + 2 ^ P.se * (2560 / 2 ^ P.su) := by
    intro en
    by_cases hen : en < offs.length
    · have hm : offs.getD en ⟨0, 0, 0⟩ ∈ offs := by
        rw [List.getD_eq_getElem _ _ hen]
        exact List.getElem_mem hen
      obtain ⟨o1, o2⟩ := hO _ hm
      obtain ⟨d, d1, d2, d3⟩ := eStage P G M R _ hP hM R0 R1 o1 o2 h5 hq
      refine ⟨d, fun _ => ⟨?_, d2, d3⟩⟩
      rw [esOf, mapL_eq, getD_map' _ _ en ⟨0, 0, 0⟩ [] hen]
      exact d1
    · exact ⟨fun _ _ _ => (0, 0), fun h => absurd h hen⟩
  choose ed hed using hE
  refine ⟨ed, fun en hen => (hed en hen).2.2, ?_⟩
  have hl : (esOf P G offs).length = offs.length := by rw [esOf, mapL_eq, List.length_map]
  obtain ⟨-, x2, x3⟩ := xStage9 P G.groups circ td (esOf P G offs) ed a offs s hP h5 h9 hT hB hl
    (fun en hen => ⟨(hed en (by rwa [hl] at hen)).1, (hed en (by rwa [hl] at hen)).2.1⟩) hs
  exact testStageR P G.groups G.tr ct sn xs (prods P circ G.groups (esOf P G offs) a s) (Xint P td ed (corners P.con a s)) s.t hP h5 hq h9 hR hb hsq ht x2 x3 hx k2
theorem table_facts {T : List IntWave} {C : StepConst} (hT : T = tableR ∨ T = tableA) (hC : StepBounds (T.map IntWave.toCoef) C) :
    WavesOK (groupsW T) ∧ GroupPhi T ∧ ChBounds (groupsW T).flatten C (1.1 * C.a10 + C.c01) := by
  rcases hT with rfl | rfl
  · exact ⟨wavesOK_R, groupPhi_R, chBounds_R hC⟩
  · exact ⟨wavesOK_A, groupPhi_A, chBounds_A hC⟩
theorem mem_shs {g : Group} {ms : List ℕ} {Q : Shape → ℕ → Prop} (h : List.Forall₂ Q g.shapes ms) {s : Sh} (hs : s ∈ shs g ms) :
    ∃ s' ∈ g.shapes, ∃ m : ℕ, Q s' m ∧ s = ⟨g.a, s'.b1, s'.b2, m⟩ := by
  unfold shs at hs
  generalize g.shapes = l at h hs ⊢
  induction h with
  | nil => simp at hs
  | cons h1 _ ih =>
    rw [List.zipWith_cons_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨_, List.mem_cons_self, _, h1, rfl⟩
    · obtain ⟨s', m1, m, m2, m3⟩ := ih hs
      exact ⟨s', List.mem_cons_of_mem _ m1, m, m2, m3⟩
end GroupJoin
open GroupJoin
set_option maxRecDepth 20000 in
theorem groupSound : GroupSound := by
  intro T C cn P G circ xs eT gs rest rho g ms hT hC hcn h h1 h2 sh hsh
  obtain ⟨hW, hPhi, hCh⟩ := table_facts hT hC
  obtain ⟨hP, hG, ⟨M, hM⟩, ⟨td, t1, t2, t3⟩, hgs, ⟨ct, sn, c1, c2, c3, c4, c5⟩, heT, hgs2, hEE, hrest⟩ := h
  obtain ⟨-, r2, r3⟩ := realsSound P C cn rest rho g ms hP hcn h2
  obtain ⟨s, hs, m, hg, rfl⟩ := mem_shs r3 hsh
  obtain ⟨w5, wq, w9⟩ := wavesOf_small hW
  have h1' : allL (shapeOK P.con (twice P.con circ) G.groups G.tr xs g.a g.offs (esOf P G g.offs)) g.shapes = true := h1
  rw [allL_eq, List.all_eq_true] at h1'
  have hk := h1' s hs
  obtain ⟨-, -, hR0, hR1, hRs, -⟩ := hg.angle.basic
  have hR2 : 1 / 2 ≤ circR (π / 6 + ang g.a) := by
    have := Real.sin_le_one (π / 6 + ang g.a)
    nlinarith
  have hsix := shape_six (R := circR (π / 6 + ang g.a)) hP (by rw [hG]; exact w5) (by rw [hG]; exact wq) (by rw [hG]; exact w9) hM t1 t2 c1 c2
    (trigSq_of_OK hP c3 heT.2) c4 hR2 hR1 r2 hg.fits hg.t_le hk
  rw [hG] at hsix t2
  obtain ⟨ho, ed, e1, e2⟩ := hsix
  have hn : 0 < P.n := hP.rd_n_pos
  have htt : (0 : ℝ) < P.tt := by
    have := hP.tt_lo
    exact_mod_cast (by omega : 0 < P.tt)
  have hD : (0 : ℝ) < 2 ^ P.sx * (P.tt : ℝ) ^ 2 := by positivity
  have hfine : 0 ≤ fine P 1 := by
    unfold fine
    positivity
  set α : ℝ := π / 6 + ang g.a with hα
  set c : ℝ := ((s.t : ℝ) - P.k0) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) - excess α (α + ang s.b1) (α + ang s.b2) + (rest : ℝ) / 2 ^ 60 with hc
  refine ⟨P.n, c, hn, ⟨0, fun x y hx hy => ?_⟩, ?_⟩
  swap
  · have := hg.margin
    change c + turnErr C (circR α) P.n ≤ -((m : ℝ) / 2 ^ 60)
    rw [hc]
    linarith
  obtain ⟨σ, x', hσ, hx', v, hv, hpt⟩ := position hx y
  obtain ⟨xr, hxr, hX⟩ := c5 x' hx'
  have hV := e2 xr hxr x' hX y hy
  have herr : ∀ j < P.n, |(Vint (wavesOf (groupsW T)) ct sn (Xint P td ed (corners P.con g.a s)) σ x' y j : ℝ) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) -
      circSum (tablePhi ((T.map IntWave.toCoef).map changed)) (gridPt x y) (2 * π * j / P.n) α (α + ang s.b1) (π - (α + ang s.b1) - (α + ang s.b2))| ≤
      ErrBound P 2560 eT gs (groupsW T).flatten.length + (6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 6 * (1.1 * C.a10 + C.c01) * fine P 1) := by
    intro j hj
    have a1 := roundStage P (groupsW T) td ed ct sn 2560 eT gs g.a g.offs s hP hW t3 t2 c3 (by norm_num) hEE heT.1 heT.2 hgs2.1 hgs2.2 hgs hg.fits ho e1 σ x' y j hσ hj
    have a2 := interpStage P (groupsW T) C (1.1 * C.a10 + C.c01) g.a g.offs s (fine P 1) hP hW hCh hfine hg.fits hg.angle hg.arc1 hg.arc2 hg.arc3 σ x' y j hσ
    rw [← hPhi, hpt, circSum_shift _ hv]
    exact (abs_sub_le _ _ _).trans (add_le_add a1 a2)
  intro j
  have i0 := idx_lt hn (j - 1)
  have q1 : (idx P.n (j - 1) + 1) % P.n = idx P.n j := by
    rw [idx_add hn]
    congr 1
    push_cast
    ring
  have q2 : (idx P.n (j - 1) + 2) % P.n = idx P.n (j + 1) := by
    rw [idx_add hn]
    congr 1
    push_cast
    ring
  have q3 : (idx P.n (j - 1) + 3) % P.n = idx P.n (j + 2) := by
    rw [idx_add hn]
    congr 1
    push_cast
    ring
  have s1 := hV _ i0 σ hσ
  rw [q1, q2, q3] at s1
  have s0 := hV _ (idx_lt hn j) σ hσ
  have hcc : c = (((s.t : ℤ) - P.k0 : ℤ) : ℝ) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) - excess α (α + ang s.b1) (α + ang s.b2) + (rest : ℝ) / 2 ^ 60 := by
    rw [hc]
    push_cast
    ring
  have hr : 5 / 4 * (ErrBound P 2560 eT gs (groupsW T).flatten.length + (6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 6 * (1.1 * C.a10 + C.c01) * fine P 1)) ≤
      (rest : ℝ) / 2 ^ 60 := by
    rw [← add_assoc]
    exact hrest
  have z1 := six_real s1 hD (herr _ i0) (herr _ (idx_lt hn j)) (herr _ (idx_lt hn (j + 1))) (herr _ (idx_lt hn (j + 2))) hr hcc
  have z0 := six_real s0 hD (herr _ (idx_lt hn j)) (herr _ (Nat.mod_lt _ hn)) (herr _ (Nat.mod_lt _ hn)) (herr _ (Nat.mod_lt _ hn)) hr hcc
  simp only [gridVal, circSum_idx _ _ _ _ _ hn]
  exact ⟨z0.1, z1.2⟩
theorem group_R {P : Par} {G : Glob} {circ : Circ} {xs : List XRow} {eT gs : ℝ} {rest rho : ℕ} {g : Group} {ms : List ℕ} (h : TabOK tableR constR P G circ xs eT gs rest)
    (h1 : groupOK P.con G circ xs g = true) (h2 : realOK P kR rest rho g ms = true) : ∀ s ∈ shs g ms, s.Holds (tableR.map IntWave.toCoef) constR :=
  groupSound tableR constR kR P G circ xs eT gs rest rho g ms (Or.inl rfl) Sound.stepBounds_R kR_is h h1 h2
theorem group_A {P : Par} {G : Glob} {circ : Circ} {xs : List XRow} {eT gs : ℝ} {rest rho : ℕ} {g : Group} {ms : List ℕ} (h : TabOK tableA constA P G circ xs eT gs rest)
    (h1 : groupOK P.con G circ xs g = true) (h2 : realOK P kA rest rho g ms = true) : ∀ s ∈ shs g ms, s.Holds (tableA.map IntWave.toCoef) constA :=
  groupSound tableA constA kA P G circ xs eT gs rest rho g ms (Or.inr rfl) Sound.stepBounds_A kA_is h h1 h2
end
end E99Hoop.PairCert
end

section -- E99Hoop.Sound.Main
open scoped EuclideanGeometry
open Real E99Hoop.PairCert
namespace E99Hoop.Sound
noncomputable section
theorem soundness_of_good (ws : List WaveCoef) (C : StepConst) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
    (hC : StepBounds ws C) (hs : ClaimSymm (tablePhi ws)) (hc : Certificate ws C) : SortedCert (tablePhi ws) :=
  sortedCert_of_lemmas hC (StepBounds.four_self hC hws) hs (nclaim_of_grid hC (positionLemma ws) hws) (lineBLemma hC) (lineALemma hC hws hG)
    (tipLineLemma hC) hc
theorem sortedCert_R (h : Certificate (tableR.map IntWave.toCoef) constR) : SortedCert phiR :=
  soundness_of_good _ _ good_R small_R stepBounds_R claimSymm_R h
theorem sortedCert_A (h : Certificate (tableA.map IntWave.toCoef) constA) : SortedCert phiA :=
  soundness_of_good _ _ good_A small_A stepBounds_A claimSymm_A h
theorem existsWave_of_two_certificates (cR : Certificate (tableR.map IntWave.toCoef) constR)
    (cA : Certificate (tableA.map IntWave.toCoef) constA) : ExistsWave 0.2044 :=
  existsWave_of_sortedCert (sortedCert_R cR) (sortedCert_A cA)
end
end E99Hoop.Sound
end

section -- E99Hoop.Slim.S02.CircS
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02
open E99Hoop.PairCert
noncomputable section
def CP.sg (k : CP) : ℕ := k.a + k.s + 21 - k.t
structure GoodF (Q : Par) (k : CP) : Prop where
  good : Q.Good
  six : 6 ∣ Q.n
  L_hi : Q.L ≤ 20
  su_hi : Q.su ≤ 90
  b : k.b0 * k.m0 = 3 * 2 ^ Q.L
  b_lo : 0 < k.b0
  b_hi : k.b0 ≤ 448
  F0 : k.s + 2 ≤ k.F0
  s_hi : k.s ≤ 100
  bc : k.bc = k.s + Q.L + 1
  t_lo : 1 ≤ k.t
  t_hi : k.t ≤ k.a + k.s + 21
  sm_lo : 20 ≤ k.sm
  h1 : Q.L + k.sg ≤ Q.sm + 4
  h2 : Q.sm + 3 + k.t ≤ Q.F
  h3 : Q.sx + k.sg = k.sm + 1 + Q.sm
  h4 : k.sm + 5 ≤ k.sg
  h5 : k.sm + Q.L + 12 ≤ Q.se
  h6 : k.sm + 2 * Q.L + 4 ≤ k.s
  h7 : k.sm + Q.L + 3 ≤ k.a
  h8 : Q.sx + 13 ≤ Q.se
  h9 : Q.sx + 5 ≤ k.F
  h10 : k.F * (Q.c + 1) ≤ 48 * Q.F
  h11 : k.sm ≤ Q.sx
def nodeB (Q : Par) (r j : ℕ) : ℝ := 2 * π * ((r + Q.mm * j : ℕ) : ℝ) / Q.nn
def bv (β : ℝ) (m : ℕ) : ℝ :=
  [Real.cos (3 * β) / Real.sin (3 * β), Real.cos (6 * β), Real.sin (6 * β), Real.cos (12 * β), Real.sin (12 * β), Real.cos (18 * β), Real.sin (18 * β)].getD m 0
def lam (w : IntWave) : ℝ := 506306251562500 / (kk w : ℝ)
def gpart (f : ℤ × ℤ → ℤ) (w : IntWave) (β : ℝ) : ℝ := lam w / 2 ^ 21 * ∑ m ∈ Finset.range 7, (((coefs f w).getD m 0 : ℤ) : ℝ) * bv β m
def fI (z : ℤ × ℤ) : ℤ := z.2
def fN (z : ℤ × ℤ) : ℤ := Int.neg z.1
structure WOK (w : IntWave) : Prop where
  p0 : 0 ≤ w.p
  p4 : w.p.natAbs ≤ 4
  q4 : w.q.natAbs ≤ 4
  deg : w.α.length = 3
  sI : ((coefs fI w).map Int.natAbs).sum ≤ 2 ^ 17
  sN : ((coefs fN w).map Int.natAbs).sum ≤ 2 ^ 17
instance (w : IntWave) : Decidable (WOK w) :=
  decidable_of_iff (0 ≤ w.p ∧ w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4 ∧ w.α.length = 3 ∧ ((coefs fI w).map Int.natAbs).sum ≤ 2 ^ 17 ∧ ((coefs fN w).map Int.natAbs).sum ≤ 2 ^ 17)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
def poleV (w : IntWave) (x : ℤ) (a : ℕ) : ℝ := lam w * x * (((jas w).getD a 0 : ℤ) : ℝ) * (π / √3) / 2 ^ 20
def coR (Q : Par) (k : CP) : ℕ :=
  rowC k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0).re (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0).im
def siR (Q : Par) (k : CP) : ℕ :=
  rowSn k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0).re (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0).im
def baseQ (Q : Par) (k : CP) (r : ℕ) : List Pr := baseR Q k (coR Q k) (siR Q k) Q.nn Q.mm (Q.n / 6) r
def wv (w : IntWave) : PairCert.Wave := ⟨w.q.natAbs, decide (0 ≤ w.q)⟩
end
end E99Hoop.Slim.S02
end

section -- E99Hoop.Slim.S04.FBN
open E99Hoop.Sound.Bounds
namespace E99Hoop.Slim.S04.FB_
noncomputable section
def Bz (x' : ℕ) (x : ℤ) : Prop := (x' : ℤ) = x + 1329227995784915872903807060280344576 ∧ |x| ≤ 1329227995784915872903807060280344576
def Bc (a' : ℕ) (a : ℤ) : Prop := (a' : ℤ) = a + 65536 ∧ |a| ≤ 131072
theorem subN {P N : ℕ} {v : ℤ} (h : (P : ℤ) - (N : ℤ) = v) (hv : 0 ≤ v) : ((Nat.sub P N : ℕ) : ℤ) = v := by
  have e : Nat.sub P N = P - N := rfl
  rw [e]
  omega
theorem mul_bd {a x A X : ℤ} (ha : |a| ≤ A) (hx : |x| ≤ X) : -(A * X) ≤ a * x ∧ a * x ≤ A * X := by
  rw [← abs_le, abs_mul]
  exact mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)
def bz (x : ℤ) : ℕ := @Int.rec (fun _ => ℕ) (fun n => Nat.add 1329227995784915872903807060280344576 n) (fun n => Nat.sub 1329227995784915872903807060280344576 (Nat.succ n)) x
def ck (x : ℕ) : Bool := andF (Nat.ble 1 x) (Nat.ble x 2658455991569831745807614120560689152)
theorem bz_ok {x : ℤ} (h : ck (bz x) = true) : Bz (bz x) x := by
  rw [ck, andF_eq, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 := Nat.le_of_ble_eq_true h.2
  cases x with
  | ofNat n =>
    have e : bz (Int.ofNat n) = 1329227995784915872903807060280344576 + n := rfl
    rw [e] at h1 h2 ⊢
    constructor
    · rw [Int.ofNat_eq_natCast]
      omega
    · rw [Int.ofNat_eq_natCast, abs_le]
      constructor <;> omega
  | negSucc n =>
    have e : bz (Int.negSucc n) = 1329227995784915872903807060280344576 - (n + 1) := rfl
    rw [e] at h1 h2 ⊢
    constructor
    · rw [Int.negSucc_eq]
      omega
    · rw [Int.negSucc_eq, abs_le]
      constructor <;> omega
def xN (a b x y : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.mul a x) (Nat.mul b y)) 1568021146771684439639230191045587918389248) (Nat.add (Nat.mul 1329227995784915872903807060280344576 (Nat.add a b)) (Nat.mul 65536 (Nat.add x y)))
def yN (a b x y : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.mul b x) (Nat.mul 1329227995784915872903807060280344576 a)) (Nat.add (Nat.mul 65536 y) 1393796574908163946345982392040522594123776))
    (Nat.add (Nat.add (Nat.mul a y) (Nat.mul 1329227995784915872903807060280344576 b)) (Nat.mul 65536 x))
theorem xN_eq {a' b' x' y' : ℕ} {a b x y : ℤ} (ha : Bc a' a) (hb : Bc b' b) (hx : Bz x' x) (hy : Bz y' y) :
    ((xN a' b' x' y' : ℕ) : ℤ) = a * x + b * y + 1393796574908163946345982392040522594123776 ∧ |a * x + b * y| ≤ 348449143727040986586495598010130648530944 := by
  have h1 := mul_bd ha.2 hx.2
  have h2 := mul_bd hb.2 hy.2
  norm_num at h1 h2
  refine ⟨subN ?_ (by linarith [h1.1, h2.1]), abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩⟩
  change (((a' * x' + b' * y' + 1568021146771684439639230191045587918389248 : ℕ) : ℤ)) - ((1329227995784915872903807060280344576 * (a' + b') + 65536 * (x' + y') : ℕ) : ℤ) = _
  push_cast
  rw [ha.1, hb.1, hx.1, hy.1]
  ring
theorem yN_eq {a' b' x' y' : ℕ} {a b x y : ℤ} (ha : Bc a' a) (hb : Bc b' b) (hx : Bz x' x) (hy : Bz y' y) :
    ((yN a' b' x' y' : ℕ) : ℤ) = b * x - a * y + 1393796574908163946345982392040522594123776 ∧ |b * x - a * y| ≤ 348449143727040986586495598010130648530944 := by
  have h1 := mul_bd hb.2 hx.2
  have h2 := mul_bd ha.2 hy.2
  norm_num at h1 h2
  refine ⟨subN ?_ (by linarith [h1.1, h2.2]), abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩⟩
  change (((b' * x' + 1329227995784915872903807060280344576 * a' + (65536 * y' + 1393796574908163946345982392040522594123776) : ℕ) : ℤ)) - ((a' * y' + 1329227995784915872903807060280344576 * b' + 65536 * x' : ℕ) : ℤ) = _
  push_cast
  rw [ha.1, hb.1, hx.1, hy.1]
  ring
def mN (t s : ℕ) : ℕ := Nat.shiftRight (Nat.sub (Nat.add (Nat.mul t s) 2177973238943377956493172365447253847452456666450758349372187271013736777514152361984) (Nat.add (Nat.mul 1329227995784915872903807060280344576 t) (Nat.mul 177023315385936086497510531648282693634472542208 s))) 80
theorem mN_eq {t' s' : ℕ} {t s : ℤ} (ht : (t' : ℤ) = t + 177023315385936086497510531648282693634472542208) (bt : |t| ≤ 44255828846484021624377632912070673408618135552) (hs : Bz s' s) : ((mN t' s' : ℕ) : ℤ) = mu t s + 1606938044258990275541962092341162602522202993782792835301376 := by
  have h1 := mul_bd bt hs.2
  norm_num at h1
  have h2 : ((Nat.sub (Nat.add (Nat.mul t' s') 2177973238943377956493172365447253847452456666450758349372187271013736777514152361984) (Nat.add (Nat.mul 1329227995784915872903807060280344576 t') (Nat.mul 177023315385936086497510531648282693634472542208 s')) : ℕ) : ℤ) = t * s + 1606938044258990275541962092341162602522202993782792835301376 * 1208925819614629174706176 := by
    refine subN ?_ (by linarith [h1.1])
    change (((t' * s' + 2177973238943377956493172365447253847452456666450758349372187271013736777514152361984 : ℕ) : ℤ)) - ((1329227995784915872903807060280344576 * t' + 177023315385936086497510531648282693634472542208 * s' : ℕ) : ℤ) = _
    push_cast
    rw [ht, hs.1]
    ring
  have e1 : mN t' s' = Nat.sub (Nat.add (Nat.mul t' s') 2177973238943377956493172365447253847452456666450758349372187271013736777514152361984) (Nat.add (Nat.mul 1329227995784915872903807060280344576 t') (Nat.mul 177023315385936086497510531648282693634472542208 s')) / 2 ^ 80 := Nat.shiftRight_eq_div_pow _ 80
  have e2 : mu t s = (t * s) / ((2 ^ 80 : ℕ) : ℤ) := Int.shiftRight_eq_div_pow _ _
  rw [e1, e2, Int.natCast_div, h2]
  norm_num
  omega
def cN (c p m : ℕ) : ℕ := Nat.sub (Nat.add (Nat.mul c p) m) (Nat.add (Nat.mul 1329227995784915872903807060280344576 c) (Nat.mul 65536 p))
theorem cN_eq {c' p' m' : ℕ} {c p m : ℤ} (hc : Bc c' c) (hp : Bz p' p) (hm : (m' : ℤ) = m + 27317946752402834684300467855731524489524074793810010862256128) (h0 : -(16 * 1606938044258990275541962092341162602522202993782792835301376) ≤ m) :
    ((cN c' p' m' : ℕ) : ℤ) = c * p + m + 27317946752402834684213355569799764242877450894307478200123392 := by
  have h1 := mul_bd hc.2 hp.2
  norm_num at h1 h0
  refine subN ?_ (by linarith [h1.1])
  change (((c' * p' + m' : ℕ) : ℤ)) - ((1329227995784915872903807060280344576 * c' + 65536 * p' : ℕ) : ℤ) = _
  push_cast
  rw [hc.1, hp.1, hm]
  ring
def l0N (X Y Z : ℕ) : ℕ := Nat.add (Nat.add X Y) (Nat.add Z 177019133996211362005671493701106572066690170880)
def l1N (X Y Z : ℕ) : ℕ := Nat.add (Nat.add (Nat.mul 6 X) (Nat.mul 12 Y)) (Nat.add (Nat.mul 18 Z) 176973138709239392595442076282169234821084086272)
def l2N (X Y Z : ℕ) : ℕ := Nat.sub 177725788859689801126468906773871117021910925312 (Nat.add (Nat.add (Nat.mul 36 X) (Nat.mul 144 Y)) (Nat.mul 324 Z))
def l3N (X Y Z : ℕ) : ℕ := Nat.sub 187861477552421969344296890728789797326379024384 (Nat.add (Nat.add (Nat.mul 216 X) (Nat.mul 1728 Y)) (Nat.mul 5832 Z))
def l4N (X Y Z : ℕ) : ℕ := Nat.add (Nat.add (Nat.mul 1296 X) (Nat.mul 20736 Y)) (Nat.mul 104976 Z)
theorem l0N_eq {X Y Z : ℕ} {x y z : ℤ} (hx : (X : ℤ) = x + 1393796574908163946345982392040522594123776) (hy : (Y : ℤ) = y + 1393796574908163946345982392040522594123776) (hz : (Z : ℤ) = z + 1393796574908163946345982392040522594123776)
    (bx : |x| ≤ 348449143727040986586495598010130648530944) (by' : |y| ≤ 348449143727040986586495598010130648530944) (bz' : |z| ≤ 348449143727040986586495598010130648530944) :
    ((l0N X Y Z : ℕ) : ℤ) = x + y + z + 177023315385936086497510531648282693634472542208 ∧ |x + y + z| ≤ 44255828846484021624377632912070673408618135552 := by
  rw [abs_le] at bx by' bz'
  refine ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩
  simp only [l0N, Nat.add_eq]
  omega
theorem l1N_eq {X Y Z : ℕ} {x y z : ℤ} (hx : (X : ℤ) = x + 1393796574908163946345982392040522594123776) (hy : (Y : ℤ) = y + 1393796574908163946345982392040522594123776) (hz : (Z : ℤ) = z + 1393796574908163946345982392040522594123776)
    (bx : |x| ≤ 348449143727040986586495598010130648530944) (by' : |y| ≤ 348449143727040986586495598010130648530944) (bz' : |z| ≤ 348449143727040986586495598010130648530944) :
    ((l1N X Y Z : ℕ) : ℤ) = 6 * x + 12 * y + 18 * z + 177023315385936086497510531648282693634472542208 ∧ |6 * x + 12 * y + 18 * z| ≤ 44255828846484021624377632912070673408618135552 := by
  rw [abs_le] at bx by' bz'
  refine ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩
  simp only [l1N, Nat.add_eq, Nat.mul_eq]
  omega
theorem l2N_eq {X Y Z : ℕ} {x y z : ℤ} (hx : (X : ℤ) = x + 1393796574908163946345982392040522594123776) (hy : (Y : ℤ) = y + 1393796574908163946345982392040522594123776) (hz : (Z : ℤ) = z + 1393796574908163946345982392040522594123776)
    (bx : |x| ≤ 348449143727040986586495598010130648530944) (by' : |y| ≤ 348449143727040986586495598010130648530944) (bz' : |z| ≤ 348449143727040986586495598010130648530944) :
    ((l2N X Y Z : ℕ) : ℤ) = -(36 * x + 144 * y + 324 * z) + 177023315385936086497510531648282693634472542208 ∧ |-(36 * x + 144 * y + 324 * z)| ≤ 44255828846484021624377632912070673408618135552 := by
  rw [abs_le] at bx by' bz'
  refine ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩
  simp only [l2N, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  omega
theorem l3N_eq {X Y Z : ℕ} {x y z : ℤ} (hx : (X : ℤ) = x + 1393796574908163946345982392040522594123776) (hy : (Y : ℤ) = y + 1393796574908163946345982392040522594123776) (hz : (Z : ℤ) = z + 1393796574908163946345982392040522594123776)
    (bx : |x| ≤ 348449143727040986586495598010130648530944) (by' : |y| ≤ 348449143727040986586495598010130648530944) (bz' : |z| ≤ 348449143727040986586495598010130648530944) :
    ((l3N X Y Z : ℕ) : ℤ) = -(216 * x + 1728 * y + 5832 * z) + 177023315385936086497510531648282693634472542208 ∧ |-(216 * x + 1728 * y + 5832 * z)| ≤ 44255828846484021624377632912070673408618135552 := by
  rw [abs_le] at bx by' bz'
  refine ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩
  simp only [l3N, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  omega
theorem l4N_eq {X Y Z : ℕ} {x y z : ℤ} (hx : (X : ℤ) = x + 1393796574908163946345982392040522594123776) (hy : (Y : ℤ) = y + 1393796574908163946345982392040522594123776) (hz : (Z : ℤ) = z + 1393796574908163946345982392040522594123776)
    (bx : |x| ≤ 348449143727040986586495598010130648530944) (by' : |y| ≤ 348449143727040986586495598010130648530944) (bz' : |z| ≤ 348449143727040986586495598010130648530944) :
    ((l4N X Y Z : ℕ) : ℤ) = 1296 * x + 20736 * y + 104976 * z + 177023315385936086497510531648282693634472542208 ∧ |1296 * x + 20736 * y + 104976 * z| ≤ 44255828846484021624377632912070673408618135552 := by
  rw [abs_le] at bx by' bz'
  refine ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩
  simp only [l4N, Nat.add_eq, Nat.mul_eq]
  omega
def partN (x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 c a1 a2 a3 b1 b2 b3 : ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  letN (xN a1 b1 x6 y6) fun X1 : ℕ => letN (yN a1 b1 x6 y6) fun Y1 : ℕ => letN (xN a2 b2 x12 y12) fun X2 : ℕ => letN (yN a2 b2 x12 y12) fun Y2 : ℕ =>
  letN (xN a3 b3 x18 y18) fun X3 : ℕ => letN (yN a3 b3 x18 y18) fun Y3 : ℕ =>
  letN (l0N X1 X2 X3) fun T0 : ℕ =>
  letN (l1N Y1 Y2 Y3) fun T1 : ℕ =>
  letN (l2N X1 X2 X3) fun T2 : ℕ =>
  letN (l3N Y1 Y2 Y3) fun T3 : ℕ =>
  letN (l4N X1 X2 X3) fun T4 : ℕ =>
    K (cN c P0 (Nat.add (mN T0 S0) 25711008708143844408758505763390361887001871800027218026954752))
      (cN c P1 (Nat.add (Nat.add (mN T1 S0) (mN T0 S1)) 24104070663884854133216543671049199284479668806244425191653376))
      (cN c P2 (Nat.add (Nat.add (Nat.add (mN T2 S0) (Nat.mul 2 (mN T1 S1))) (mN T0 S2)) 20890194575366873582132619486366874079435262818678839521050624))
      (cN c P3 (Nat.add (Nat.add (Nat.add (Nat.add (mN T3 S0) (Nat.mul 3 (mN T2 S1))) (Nat.mul 3 (mN T1 S2))) (mN T0 S3)) 14462442398330912479964771117002223669346450843547668179845120))
      (cN c P4 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (mN T4 S0) (Nat.mul 4 (mN T3 S1))) (Nat.mul 6 (mN T2 S2))) (Nat.mul 4 (mN T1 S3))) (mN T0 S4)) 1606938044258990275629074378272922849168826893285325497434112))
structure BS (S' : ℕ × ℕ × ℕ × ℕ × ℕ) (S : SJ) : Prop where
  h0 : Bz S'.1 S.s0
  h1 : Bz S'.2.1 S.s1
  h2 : Bz S'.2.2.1 S.s2
  h3 : Bz S'.2.2.2.1 S.s3
  h4 : Bz S'.2.2.2.2 S.s4
theorem partN_eq (nd : Node) {S P : SJ} {x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 c' a1' a2' a3' b1' b2' b3' : ℕ} {c a1 a2 a3 b1 b2 b3 : ℤ}
    (z1 : Bz x6 nd.z6.re) (z2 : Bz y6 nd.z6.im) (z3 : Bz x12 nd.z12.re) (z4 : Bz y12 nd.z12.im) (z5 : Bz x18 nd.z18.re) (z6 : Bz y18 nd.z18.im)
    (hS : BS (S0, S1, S2, S3, S4) S) (hP : BS (P0, P1, P2, P3, P4) P) (hc : Bc c' c) (h1 : Bc a1' a1) (h2 : Bc a2' a2) (h3 : Bc a3' a3)
    (k1 : Bc b1' b1) (k2 : Bc b2' b2) (k3 : Bc b3' b3) (K : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    ∃ v0 v1 v2 v3 v4 : ℕ, partN x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 c' a1' a2' a3' b1' b2' b3' K = K v0 v1 v2 v3 v4 ∧
      (v0 : ℤ) = (partJ nd S P c a1 a2 a3 b1 b2 b3).s0 + 27317946752402834684213355569799764242877450894307478200123392 ∧ (v1 : ℤ) = (partJ nd S P c a1 a2 a3 b1 b2 b3).s1 + 27317946752402834684213355569799764242877450894307478200123392 ∧
      (v2 : ℤ) = (partJ nd S P c a1 a2 a3 b1 b2 b3).s2 + 27317946752402834684213355569799764242877450894307478200123392 ∧ (v3 : ℤ) = (partJ nd S P c a1 a2 a3 b1 b2 b3).s3 + 27317946752402834684213355569799764242877450894307478200123392 ∧
      (v4 : ℤ) = (partJ nd S P c a1 a2 a3 b1 b2 b3).s4 + 27317946752402834684213355569799764242877450894307478200123392 := by
  obtain ⟨X1, dX1⟩ := xN_eq h1 k1 z1 z2
  obtain ⟨Y1, dY1⟩ := yN_eq h1 k1 z1 z2
  obtain ⟨X2, dX2⟩ := xN_eq h2 k2 z3 z4
  obtain ⟨Y2, dY2⟩ := yN_eq h2 k2 z3 z4
  obtain ⟨X3, dX3⟩ := xN_eq h3 k3 z5 z6
  obtain ⟨Y3, dY3⟩ := yN_eq h3 k3 z5 z6
  obtain ⟨S0', S1', S2', S3', S4'⟩ := hS
  obtain ⟨P0', P1', P2', P3', P4'⟩ := hP
  simp only at S0' S1' S2' S3' S4' P0' P1' P2' P3' P4'
  simp only [partN, letN_eq]
  refine ⟨_, _, _, _, _, rfl, ?_⟩
  simp only [partJ]
  generalize xN a1' b1' x6 y6 = U1 at *
  generalize yN a1' b1' x6 y6 = V1 at *
  generalize xN a2' b2' x12 y12 = U2 at *
  generalize yN a2' b2' x12 y12 = V2 at *
  generalize xN a3' b3' x18 y18 = U3 at *
  generalize yN a3' b3' x18 y18 = V3 at *
  generalize a1 * nd.z6.re + b1 * nd.z6.im = x1 at *
  generalize b1 * nd.z6.re - a1 * nd.z6.im = y1 at *
  generalize a2 * nd.z12.re + b2 * nd.z12.im = x2 at *
  generalize b2 * nd.z12.re - a2 * nd.z12.im = y2 at *
  generalize a3 * nd.z18.re + b3 * nd.z18.im = x3 at *
  generalize b3 * nd.z18.re - a3 * nd.z18.im = y3 at *
  obtain ⟨t0, d0⟩ := l0N_eq X1 X2 X3 dX1 dX2 dX3
  obtain ⟨t1, d1⟩ := l1N_eq Y1 Y2 Y3 dY1 dY2 dY3
  obtain ⟨t2, d2⟩ := l2N_eq X1 X2 X3 dX1 dX2 dX3
  obtain ⟨t3, d3⟩ := l3N_eq Y1 Y2 Y3 dY1 dY2 dY3
  obtain ⟨t4, d4⟩ := l4N_eq X1 X2 X3 dX1 dX2 dX3
  generalize l0N U1 U2 U3 = t0' at *
  generalize l1N V1 V2 V3 = t1' at *
  generalize l2N U1 U2 U3 = t2' at *
  generalize l3N V1 V2 V3 = t3' at *
  generalize l4N U1 U2 U3 = t4' at *
  generalize x1 + x2 + x3 = q0 at *
  generalize 6 * y1 + 12 * y2 + 18 * y3 = q1 at *
  generalize -(36 * x1 + 144 * x2 + 324 * x3) = q2 at *
  generalize -(216 * y1 + 1728 * y2 + 5832 * y3) = q3 at *
  generalize 1296 * x1 + 20736 * x2 + 104976 * x3 = q4 at *
  have m00 := mN_eq t0 d0 S0'
  have m01 := mN_eq t0 d0 S1'
  have m02 := mN_eq t0 d0 S2'
  have m03 := mN_eq t0 d0 S3'
  have m04 := mN_eq t0 d0 S4'
  have m10 := mN_eq t1 d1 S0'
  have m11 := mN_eq t1 d1 S1'
  have m12 := mN_eq t1 d1 S2'
  have m13 := mN_eq t1 d1 S3'
  have m20 := mN_eq t2 d2 S0'
  have m21 := mN_eq t2 d2 S1'
  have m22 := mN_eq t2 d2 S2'
  have m30 := mN_eq t3 d3 S0'
  have m31 := mN_eq t3 d3 S1'
  have m40 := mN_eq t4 d4 S0'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine cN_eq hc P0' (m := mu q0 S.s0) ?_ ?_
    · change ((mN t0' S0 + 25711008708143844408758505763390361887001871800027218026954752 : ℕ) : ℤ) = _
      omega
    · omega
  · refine (cN_eq hc P1' (m := mu q1 S.s0 + mu q0 S.s1) ?_ ?_).trans (by ring)
    · change ((mN t1' S0 + mN t0' S1 + 24104070663884854133216543671049199284479668806244425191653376 : ℕ) : ℤ) = _
      omega
    · omega
  · refine (cN_eq hc P2' (m := mu q2 S.s0 + 2 * mu q1 S.s1 + mu q0 S.s2) ?_ ?_).trans (by ring)
    · change ((mN t2' S0 + 2 * mN t1' S1 + mN t0' S2 + 20890194575366873582132619486366874079435262818678839521050624 : ℕ) : ℤ) = _
      omega
    · omega
  · refine (cN_eq hc P3' (m := mu q3 S.s0 + 3 * mu q2 S.s1 + 3 * mu q1 S.s2 + mu q0 S.s3) ?_ ?_).trans (by ring)
    · change ((mN t3' S0 + 3 * mN t2' S1 + 3 * mN t1' S2 + mN t0' S3 + 14462442398330912479964771117002223669346450843547668179845120 : ℕ) : ℤ) = _
      omega
    · omega
  · refine (cN_eq hc P4' (m := mu q4 S.s0 + 4 * mu q3 S.s1 + 6 * mu q2 S.s2 + 4 * mu q1 S.s3 + mu q0 S.s4) ?_ ?_).trans (by ring)
    · change ((mN t4' S0 + 4 * mN t3' S1 + 6 * mN t2' S2 + 4 * mN t1' S3 + mN t0' S4 + 1606938044258990275629074378272922849168826893285325497434112 : ℕ) : ℤ) = _
      omega
    · omega
def absN (x : ℕ) : ℕ := Nat.add (Nat.sub x 27317946752402834684213355569799764242877450894307478200123392) (Nat.sub 27317946752402834684213355569799764242877450894307478200123392 x)
theorem absN_eq {x' : ℕ} {x : ℤ} (h : (x' : ℤ) = x + 27317946752402834684213355569799764242877450894307478200123392) : absN x' = Int.natAbs x := by
  have e : absN x' = (x' - 27317946752402834684213355569799764242877450894307478200123392) + (27317946752402834684213355569799764242877450894307478200123392 - x') := rfl
  apply Int.natCast_inj.1
  rw [e, Int.natCast_natAbs]
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega
def modN (δ : ℕ) (x y : ℕ) (K : ℕ → Bool) : Bool :=
  letN (Nat.add (Nat.div (absN x) 1152921504606846976) δ) fun a : ℕ => letN (Nat.add (Nat.div (absN y) 1152921504606846976) δ) fun b : ℕ =>
  letN (Nat.add (Nat.mul a a) (Nat.mul b b)) fun X : ℕ => lgF X fun L : ℕ => letN (Nat.pow 2 (Nat.add (Nat.div L 2) 1)) fun a : ℕ =>
  letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ =>
  letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => K a
theorem modN_eq (δ : ℕ) {x' y' : ℕ} {x y : ℤ} (hx : (x' : ℤ) = x + 27317946752402834684213355569799764242877450894307478200123392) (hy : (y' : ℤ) = y + 27317946752402834684213355569799764242877450894307478200123392) (K : ℕ → Bool) :
    modN δ x' y' K = K (modB δ x y) := by
  simp only [modN, letN_eq, absN_eq hx, absN_eq hy, lgF_eq]
  rfl
structure FN where
  p : ℤ
  q : ℤ
  c1 : ℕ
  c2 : ℕ
  a1 : ℕ
  a1' : ℕ
  a2 : ℕ
  a2' : ℕ
  a3 : ℕ
  a3' : ℕ
  b1 : ℕ
  b1' : ℕ
  b2 : ℕ
  b2' : ℕ
  b3 : ℕ
  b3' : ℕ
def ub (n : ℕ) : ℤ := Int.subNatNat n 65536
def FN.toWave (r : FN) : IntWave :=
  ⟨r.p, r.q, (ub r.c1, ub r.c2), [(ub r.a1, ub r.a1'), (ub r.a2, ub r.a2'), (ub r.a3, ub r.a3')], [(ub r.b1, ub r.b1'), (ub r.b2, ub r.b2'), (ub r.b3, ub r.b3')]⟩
def FN.OK (r : FN) : Prop := (r.c1 ≤ 131072 ∧ r.c2 ≤ 131072) ∧ (r.a1 ≤ 131072 ∧ r.a1' ≤ 131072 ∧ r.a2 ≤ 131072 ∧ r.a2' ≤ 131072 ∧ r.a3 ≤ 131072 ∧ r.a3' ≤ 131072) ∧
  r.b1 ≤ 131072 ∧ r.b1' ≤ 131072 ∧ r.b2 ≤ 131072 ∧ r.b2' ≤ 131072 ∧ r.b3 ≤ 131072 ∧ r.b3' ≤ 131072
instance (r : FN) : Decidable r.OK := by unfold FN.OK; infer_instance
theorem ub_ok {n : ℕ} (h : n ≤ 131072) : Bc n (ub n) := by
  have e : ub n = (n : ℤ) - 65536 := by rw [ub, Int.subNatNat_eq_coe]; rfl
  rw [e]
  refine ⟨by ring, abs_le.2 ⟨by omega, by omega⟩⟩
def waveN (x6 y6 x12 y12 x18 y18 : ℕ) (nd : Node) (r : FN) (K : B5 → Bool) : Bool :=
  pickF nd.U r.p fun u v : ℤ => pickF nd.V r.q fun x y : ℤ => cmF u v x y fun c s : ℤ =>
  letZ (zsub (zml 2 r.q) r.p) fun h : ℤ =>
  letZ (zadd (zmul r.p nd.A) (zmul h nd.B)) fun f : ℤ => letZ (zsub (zmul h nd.B') (zmul r.p nd.A')) fun a : ℤ =>
  sinF f a c s fun S1 S2 S3 S4 : ℤ => polF nd.z3.re nd.z3.im s S1 S2 S3 S4 fun P0 P1 P2 P3 P4 : ℤ =>
  letN (bz s) fun S0 : ℕ => letN (bz S1) fun S1 : ℕ => letN (bz S2) fun S2 : ℕ => letN (bz S3) fun S3 : ℕ => letN (bz S4) fun S4 : ℕ =>
  letN (bz P0) fun P0 : ℕ => letN (bz P1) fun P1 : ℕ => letN (bz P2) fun P2 : ℕ => letN (bz P3) fun P3 : ℕ => letN (bz P4) fun P4 : ℕ =>
  andF (andF (andF (ck S0) (andF (ck S1) (andF (ck S2) (andF (ck S3) (ck S4))))) (andF (ck P0) (andF (ck P1) (andF (ck P2) (andF (ck P3) (ck P4))))))
  (partN x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 r.c1 r.a1 r.a2 r.a3 r.b1 r.b2 r.b3 fun u0 u1 u2 u3 u4 : ℕ =>
  partN x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 r.c2 r.a1' r.a2' r.a3' r.b1' r.b2' r.b3' fun v0 v1 v2 v3 v4 : ℕ =>
  modN 4 u0 v0 fun n0 : ℕ => modN 4 u1 v1 fun n1 : ℕ => modN 512 u2 v2 fun n2 : ℕ => modN 2097152 u3 v3 fun n3 : ℕ =>
  modN 8589934592 u4 v4 fun n4 : ℕ => K ⟨n0, n1, n2, n3, n4⟩)
structure ZN (x6 y6 x12 y12 x18 y18 : ℕ) (nd : Node) : Prop where
  z1 : Bz x6 nd.z6.re
  z2 : Bz y6 nd.z6.im
  z3 : Bz x12 nd.z12.re
  z4 : Bz y12 nd.z12.im
  z5 : Bz x18 nd.z18.re
  z6 : Bz y18 nd.z18.im
theorem waveN_ok {x6 y6 x12 y12 x18 y18 : ℕ} {nd : Node} (hz : ZN x6 y6 x12 y12 x18 y18 nd) {r : FN} (hr : r.OK) {K : B5 → Bool}
    (h : waveN x6 y6 x12 y12 x18 y18 nd r K = true) : K (waveJ nd r.toWave) = true := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
  obtain ⟨⟨o1, o2⟩, ⟨o3, o4, o5, o6, o7, o8⟩, o9, o10, o11, o12, o13, o14⟩ := hr
  have h2 : zml 2 r.q = 2 * r.q := zml_eq _ _
  rw [waveN, pickF_eq, pickF_eq, cmF_eq] at h
  simp only [letZ_eq, zsub_eq, zadd_eq, zmul_eq, h2] at h
  rw [sinF_eq] at h
  have h3 := (polF_eq nd.z3.re nd.z3.im (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) _).symm.trans h
  clear h
  have hw : waveJ nd r.toWave = (fun S : SJ => (fun P : SJ => (fun u v : SJ =>
      (⟨modB 4 u.s0 v.s0, modB 4 u.s1 v.s1, modB 512 u.s2 v.s2, modB 2097152 u.s3 v.s3, modB 8589934592 u.s4 v.s4⟩ : B5))
      (partJ nd S P (ub r.c1) (ub r.a1) (ub r.a2) (ub r.a3) (ub r.b1) (ub r.b2) (ub r.b3))
      (partJ nd S P (ub r.c2) (ub r.a1') (ub r.a2') (ub r.a3') (ub r.b1') (ub r.b2') (ub r.b3'))) (polJ nd.z3.re nd.z3.im S))
      (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
        (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) := rfl
  rw [hw]
  clear hw
  beta_reduce
  have hs : (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im = (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im).s0 := rfl
  simp only [letN_eq] at h3
  generalize sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im = S at *
  rw [hs] at h3
  generalize polJ nd.z3.re nd.z3.im S = P at *
  simp only [andF_eq, Bool.and_eq_true] at h3
  obtain ⟨⟨⟨c0, c1, c2, c3, c4⟩, e0, e1, e2, e3, e4⟩, h4⟩ := h3
  have hS : BS (bz S.s0, bz S.s1, bz S.s2, bz S.s3, bz S.s4) S := ⟨bz_ok c0, bz_ok c1, bz_ok c2, bz_ok c3, bz_ok c4⟩
  have hP : BS (bz P.s0, bz P.s1, bz P.s2, bz P.s3, bz P.s4) P := ⟨bz_ok e0, bz_ok e1, bz_ok e2, bz_ok e3, bz_ok e4⟩
  obtain ⟨u0, u1, u2, u3, u4, eu, f0, f1, f2, f3, f4⟩ :=
    partN_eq nd z1 z2 z3 z4 z5 z6 hS hP (ub_ok o1) (ub_ok o3) (ub_ok o5) (ub_ok o7) (ub_ok o9) (ub_ok o11) (ub_ok o13) _
  have h5 := eu.symm.trans h4
  obtain ⟨v0, v1, v2, v3, v4, ev, g0, g1, g2, g3, g4⟩ :=
    partN_eq nd z1 z2 z3 z4 z5 z6 hS hP (ub_ok o2) (ub_ok o4) (ub_ok o6) (ub_ok o8) (ub_ok o10) (ub_ok o12) (ub_ok o14) _
  have h6 := ev.symm.trans h5
  have h7 := (modN_eq 4 f0 g0 _).symm.trans h6
  have h8 := (modN_eq 4 f1 g1 _).symm.trans h7
  have h9 := (modN_eq 512 f2 g2 _).symm.trans h8
  have h10 := (modN_eq 2097152 f3 g3 _).symm.trans h9
  exact (modN_eq 8589934592 f4 g4 _).symm.trans h10
def esN (x6 y6 x12 y12 x18 y18 : ℕ) (nd : Node) (T : List FN) : (List B5 → Bool) → Bool :=
  @List.rec FN (fun _ => (List B5 → Bool) → Bool) (fun K => K List.nil)
    (fun r _ ih K => ih fun l : List B5 => waveN x6 y6 x12 y12 x18 y18 nd r fun b : B5 => K (List.cons b l)) T
theorem esN_ok {x6 y6 x12 y12 x18 y18 : ℕ} {nd : Node} (hz : ZN x6 y6 x12 y12 x18 y18 nd) (T : List FN) (hT : ∀ r ∈ T, r.OK) :
    ∀ K : List B5 → Bool, esN x6 y6 x12 y12 x18 y18 nd T K = true → K (T.map fun r : FN => waveJ nd r.toWave) = true := by
  induction T with
  | nil => exact fun K h => h
  | cons r T ih =>
    intro K h
    exact waveN_ok hz (hT r (by simp)) (ih (fun r' h' => hT r' (by simp [h'])) (fun l : List B5 => waveN x6 y6 x12 y12 x18 y18 nd r fun b : B5 => K (b :: l)) h)
def nodeN (T : List FN) (keys : List Key) (n : ℤ × ℕ) : Bool :=
  mkF n.1 fun nd : Node => letN (bz nd.z6.re) fun x6 : ℕ => letN (bz nd.z6.im) fun y6 : ℕ => letN (bz nd.z12.re) fun x12 : ℕ =>
    letN (bz nd.z12.im) fun y12 : ℕ => letN (bz nd.z18.re) fun x18 : ℕ => letN (bz nd.z18.im) fun y18 : ℕ =>
      andF (andF (Nat.ble 3022314549036572936766 (zabs nd.z3.im)) (andF (ck x6) (andF (ck y6) (andF (ck x12) (andF (ck y12) (andF (ck x18) (ck y18)))))))
        (letN (Nat.mul n.2 n.2) fun e : ℕ => esN x6 y6 x12 y12 x18 y18 nd T fun es : List B5 => keysF keys e es)
theorem nodeN_ok {T : List FN} (hT : ∀ r ∈ T, r.OK) {keys : List Key} {n : ℤ × ℕ} (h : nodeN T keys n = true) : nodeOK (T.map FN.toWave) keys n = true := by
  rw [nodeN, mkF_eq] at h
  simp only [letN_eq, andF_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, c1, c2, c3, c4, c5, c6⟩, h2⟩ := h
  have h3 := esN_ok ⟨bz_ok c1, bz_ok c2, bz_ok c3, bz_ok c4, bz_ok c5, bz_ok c6⟩ T hT _ h2
  rw [zabs_eq] at h1
  have h4 := (keysF_eq keys _ _).symm.trans h3
  rw [nodeOK, List.map_map]
  exact Bool.and_eq_true_iff.2 ⟨h1, h4⟩
def allN (T : List FN) (keys : List Key) (l : List (ℤ × ℕ)) : Bool :=
  @List.rec (ℤ × ℕ) (fun _ => Bool) true (fun n _ ih => andF (nodeN T keys n) ih) l
theorem allN_ok {T : List FN} (hT : ∀ r ∈ T, r.OK) {keys : List Key} {l : List (ℤ × ℕ)} (h : allN T keys l = true) :
    ∀ n ∈ l, nodeOK (T.map FN.toWave) keys n = true := by
  induction l with
  | nil => exact fun n hn => absurd hn (List.not_mem_nil)
  | cons a l ih =>
    have h1 : allN T keys (a :: l) = andF (nodeN T keys a) (allN T keys l) := rfl
    rw [h1, andF_eq, Bool.and_eq_true] at h
    intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact nodeN_ok hT h.1
    · exact ih h.2 n hn
end
end E99Hoop.Slim.S04.FB_
end

section -- E99Hoop.Slim.S04.FBSplit
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds
namespace E99Hoop.Slim.S04.FB_
def IsSum (r a b : IntWave) : Prop :=
  (a.p = r.p ∧ a.q = r.q ∧ b.p = r.p ∧ b.q = r.q) ∧ (r.α.length = 3 ∧ a.α.length = 3 ∧ b.α.length = 3) ∧
    (r.c.1 = a.c.1 + b.c.1 ∧ r.c.2 = a.c.2 + b.c.2) ∧
    (∀ j < 3, (r.α.getD j (0, 0)).1 = (a.α.getD j (0, 0)).1 + (b.α.getD j (0, 0)).1 ∧
      (r.α.getD j (0, 0)).2 = (a.α.getD j (0, 0)).2 + (b.α.getD j (0, 0)).2) ∧
    ∀ j < 3, (r.β.getD j (0, 0)).1 = (a.β.getD j (0, 0)).1 + (b.β.getD j (0, 0)).1 ∧
      (r.β.getD j (0, 0)).2 = (a.β.getD j (0, 0)).2 + (b.β.getD j (0, 0)).2
theorem coef20_sum {x y z : ℤ × ℤ} (h1 : x.1 = y.1 + z.1) (h2 : x.2 = y.2 + z.2) : coef20 x = coef20 y + coef20 z := by
  apply Complex.ext
  · simp only [coef20, Complex.add_re]
    rw [h1]
    push_cast
    ring
  · simp only [coef20, Complex.add_im]
    rw [h2]
    push_cast
    ring
variable {r a b : IntWave}
theorem IsSum.k_eq (h : IsSum r a b) : a.toCoef.k = r.toCoef.k ∧ b.toCoef.k = r.toCoef.k := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := h
  constructor
  · simp only [WaveCoef.k, IntWave.toCoef, h1, h2]
  · simp only [WaveCoef.k, IntWave.toCoef, h3, h4]
theorem IsSum.trigU_eq (h : IsSum r a b) (u : R2d) : r.toCoef.trigU u = a.toCoef.trigU u + b.toCoef.trigU u := by
  obtain ⟨-, ⟨l0, l1, l2⟩, -, hα, hβ⟩ := h
  simp only [WaveCoef.trigU, IntWave.toCoef]
  rw [l0, l1, l2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [coef20_sum (hα j hj').1 (hα j hj').2, coef20_sum (hβ j hj').1 (hβ j hj').2]
  ring
theorem IsSum.wt_eq (h : IsSum r a b) (t : ℝ) : wt r.toCoef t = wt a.toCoef t + wt b.toCoef t := by
  have hc : r.toCoef.c = a.toCoef.c + b.toCoef.c := coef20_sum h.2.2.1.1 h.2.2.1.2
  simp only [wt, WaveCoef.W]
  rw [h.trigU_eq, h.k_eq.1, h.k_eq.2, hc]
  ring
theorem IsSum.iter (h : IsSum r a b) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (wt r.toCoef) t = iteratedDeriv j (wt a.toCoef) t + iteratedDeriv j (wt b.toCoef) t := by
  induction j generalizing t with
  | zero => simp only [iteratedDeriv_zero, h.wt_eq]
  | succ j ih =>
    have h1 := (hasDerivAt_wt a.toCoef j t).add (hasDerivAt_wt b.toCoef j t)
    rw [iteratedDeriv_succ, show iteratedDeriv j (wt r.toCoef) = fun x : ℝ => iteratedDeriv j (wt a.toCoef) x + iteratedDeriv j (wt b.toCoef) x from funext ih]
    exact h1.deriv
theorem derivSum_split (l l' : List IntWave) (h : IsSum r a b) (j i : ℕ) (t : ℝ) :
    derivSum ((l ++ r :: l').map IntWave.toCoef) j i t ≤ derivSum ((l ++ a :: b :: l').map IntWave.toCoef) j i t := by
  have hp := Real.pi_pos
  have h1 : (π * ‖r.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt r.toCoef) t‖ ≤ (π * ‖a.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt a.toCoef) t‖ +
      (π * ‖b.toCoef.k‖) ^ i * ‖iteratedDeriv j (wt b.toCoef) t‖ := by
    rw [h.k_eq.1, h.k_eq.2, h.iter, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  rw [derivSum_eq, derivSum_eq]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith
theorem derivSum_split_changed (l l' : List IntWave) (h : IsSum r a b) (j i : ℕ) (t : ℝ) :
    derivSum (((l ++ r :: l').map IntWave.toCoef).map changed) j i t ≤ derivSum (((l ++ a :: b :: l').map IntWave.toCoef).map changed) j i t := by
  have hp := Real.pi_pos
  have ea : kerB a.toCoef.p.natAbs * kerB a.toCoef.q.natAbs = kerB r.toCoef.p.natAbs * kerB r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.1, h.1.2.1]
  have eb : kerB b.toCoef.p.natAbs * kerB b.toCoef.q.natAbs = kerB r.toCoef.p.natAbs * kerB r.toCoef.q.natAbs := by
    simp only [IntWave.toCoef, h.1.2.2.1, h.1.2.2.2]
  have h1 : (π * ‖(changed r.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed r.toCoef)) t‖ ≤
      (π * ‖(changed a.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed a.toCoef)) t‖ +
      (π * ‖(changed b.toCoef).k‖) ^ i * ‖iteratedDeriv j (wt (changed b.toCoef)) t‖ := by
    rw [k_changed, k_changed, k_changed, iteratedDeriv_wt_changed, iteratedDeriv_wt_changed, iteratedDeriv_wt_changed, ea, eb, h.k_eq.1, h.k_eq.2, h.iter, add_div, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  rw [derivSum_eq, derivSum_eq]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith
theorem stepBounds_split (l l' : List IntWave) (h : IsSum r a b) {C : StepConst} (hC : StepBounds ((l ++ a :: b :: l').map IntWave.toCoef) C) :
    StepBounds ((l ++ r :: l').map IntWave.toCoef) C := by
  have d := derivSum_split l l' h
  have d' := derivSum_split_changed l l' h
  exact ⟨fun t => (d _ _ t).trans (hC.h20 t), fun t => (d _ _ t).trans (hC.h10 t), fun t => (d _ _ t).trans (hC.h11 t), fun t => (d _ _ t).trans (hC.h02 t),
    fun t => (d _ _ t).trans (hC.h01 t), fun t => (d' _ _ t).trans (hC.k40 t), fun t => (d' _ _ t).trans (hC.k31 t), fun t => (d' _ _ t).trans (hC.k22 t),
    fun t => (d' _ _ t).trans (hC.k21 t), fun t => (d' _ _ t).trans (hC.k13 t), fun t => (d' _ _ t).trans (hC.k12 t), fun t => (d' _ _ t).trans (hC.k11 t),
    fun t => (d' _ _ t).trans (hC.k04 t), fun t => (d' _ _ t).trans (hC.k03 t), fun t => (d' _ _ t).trans (hC.k02 t), fun t => (d' _ _ t).trans (hC.k01 t)⟩
end E99Hoop.Slim.S04.FB_
end

section -- Erdos99Lean.CaseH
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def cArea (X : Set ℂ) : ℝ :=
  (MeasureTheory.volume (Erdos99.toC ⁻¹' X : Set R2d)).toReal
noncomputable def sym2Len (e : Sym2 ℂ) : ℝ :=
  Sym2.lift ⟨fun a b => dist a b, fun a b => dist_comm a b⟩ e
noncomputable def hullCorners (S : Finset ℂ) : Finset ℂ :=
  S.filter (fun z => z ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
noncomputable def polyPerimeter (S : Finset ℂ) : ℝ :=
  ∑ e ∈ Erdos99.cSides (hullCorners S), sym2Len e
noncomputable def omegaStar (A : Finset R2d) : Set R2d :=
  freeCentres A (2 * Real.sqrt ((core A).card : ℝ))
noncomputable def nThinBound (A : Finset R2d) : ℝ :=
  150 * Metric.diam (A : Set R2d) * Real.sqrt ((core A).card : ℝ) + 30 * ((core A).card : ℝ) +
    44 * Metric.diam (A : Set R2d) + 17 * Real.sqrt ((core A).card : ℝ) + 3
noncomputable def z5Bound (A : Finset R2d) : ℝ :=
  83 * Metric.diam (A : Set R2d) * Real.sqrt ((core A).card : ℝ) + 18 * ((core A).card : ℝ) +
    27 * Metric.diam (A : Set R2d) + 10 * Real.sqrt ((core A).card : ℝ) + 2
noncomputable def k5Bound (ε : ℝ) : ℝ := 883 / 100 * ε + ε * Real.tan (Real.arcsin ε)
noncomputable def mainFace (A : Finset R2d) : Set ℂ :=
  if h : ∃ F ∈ coreFaces A, ∀ x ∈ convexHull ℝ (omegaStar A), Erdos99.toC x ∈ F then
    Classical.choose h else ∅
def Z4aAt (A : Finset R2d) : Prop :=
  (((rattlers A).filter (fun x => x ∉ omegaStar A)).card : ℝ) < nThinBound A
def Z4aCount : Prop :=
  ∀ (n : ℕ) (A : Finset R2d), IsLexMinimalOptimum n A → Z4aAt A
def Z5At (A : Finset R2d) : Prop :=
  (omegaStar A).Nonempty → ∃ d : ℝ, d ^ 2 < z5Bound A ∧
    ∀ v ∈ core A, Metric.infDist v (frontier (convexHull ℝ (A : Set R2d))) ≤ d
def Z5Rim : Prop :=
  ∀ (n : ℕ) (A : Finset R2d), IsLexMinimalOptimum n A → Z5At A
def K5Outer : Prop :=
  ∀ δ : ℝ, 0 < δ → 155 * δ < 1 → ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset R2d, IsLexMinimalOptimum n A → ((core A).card : ℝ) ≤ δ * (n : ℝ) →
      ∀ F ∈ coreFaces A, ¬ Bornology.IsBounded F →
        (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤
          (k5Bound ((155 * δ) ^ ((1 : ℝ) / 3)) + θ) * (n : ℝ)
def DiamUpperAt (A : Finset R2d) : Prop :=
  Metric.diam (A : Set R2d) ≤
    Real.sqrt (2 * Real.sqrt 3 * (A.card : ℝ) / Real.pi) + 2 / Real.sqrt 3
def DiamUpper : Prop :=
  ∀ (n : ℕ) (A : Finset R2d), IsOptimal n A → DiamUpperAt A
def RattlersPerFaceAt (A : Finset R2d) : Prop :=
  ∀ F ∈ coreFaces A, Bornology.IsBounded F →
    (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤ 2 / Real.sqrt 3 * cArea F
def RattlersPerFace : Prop :=
  ∀ (n : ℕ) (A : Finset R2d), IsLexMinimalOptimum n A → RattlersPerFaceAt A
def Isoperimetric : Prop :=
  ∀ S : Finset ℂ, (interior (convexHull ℝ (S : Set ℂ))).Nonempty →
    4 * Real.pi * cArea (interior (convexHull ℝ (S : Set ℂ))) ≤ polyPerimeter S ^ 2
def BarbierBound : Prop :=
  ∀ S : Finset ℂ, (interior (convexHull ℝ (S : Set ℂ))).Nonempty →
    polyPerimeter S ≤ Real.pi * Metric.diam (S : Set ℂ)
def PerimeterMono : Prop :=
  ∀ S S' : Finset ℂ, (interior (convexHull ℝ (S : Set ℂ))).Nonempty →
    (S : Set ℂ) ⊆ convexHull ℝ (S' : Set ℂ) → polyPerimeter S ≤ polyPerimeter S'
def IsCaseH (A : ℕ → Finset R2d) : Prop :=
  ∃ (F : ℕ → Set ℂ) (η : ℕ → ℝ), Filter.Tendsto η Filter.atTop (nhds 0) ∧
    ∀ᶠ k in Filter.atTop,
      F k ∈ coreFaces (A k) ∧ Bornology.IsBounded (F k) ∧
      (((rattlers (A k)).filter (fun x => Erdos99.toC x ∉ F k)).card : ℝ) ≤
        η k * ((A k).card : ℝ) ∧
      (Real.pi / 4 - η k) * Metric.diam (A k : Set R2d) ^ 2 ≤ cArea (F k) ∧
      (∃ P : Finset ℂ, IsFacePolygon (A k) (F k) P ∧ (∀ e ∈ Erdos99.cSides P, sym2Len e = 1) ∧
        2 * Real.sqrt (Real.pi * cArea (F k)) ≤ (P.card : ℝ) ∧
        (Real.pi - η k) * Metric.diam (A k : Set R2d) ≤ (P.card : ℝ) ∧
        (P.card : ℝ) ≤ polyPerimeter (Erdos99.cVerts (A k)) ∧
        polyPerimeter (Erdos99.cVerts (A k)) ≤ (P.card : ℝ) + η k * Metric.diam (A k : Set R2d)) ∧
      (∀ v ∈ core (A k),
        Metric.infDist v (frontier (convexHull ℝ (diamPoints (A k) : Set R2d))) ≤
          η k * Metric.diam (A k : Set R2d)) ∧
      (∀ v ∈ core (A k), Metric.infDist v (frontier (convexHull ℝ (A k : Set R2d))) ≤
          η k * Metric.diam (A k : Set R2d))
theorem IsFacePolygon.hullCorners_eq {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) : hullCorners P = P :=
  Finset.filter_true_of_mem (fun z hz => hP.2.1 z hz)
theorem IsFacePolygon.sym2Len_eq_one {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) : ∀ e ∈ Erdos99.cSides P, sym2Len e = 1 := by
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have h1 := hP.side_unit a b he
    show dist a b = 1
    exact h1.2.2.2
theorem IsFacePolygon.polyPerimeter_eq {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) : polyPerimeter P = (P.card : ℝ) := by
  unfold polyPerimeter
  rw [hP.hullCorners_eq, Finset.sum_congr rfl hP.sym2Len_eq_one, Finset.sum_const,
    Erdos99.card_cSides hP.2.1 (hP.nonempty_interior hF), nsmul_eq_mul, mul_one]
theorem diam_cVerts (A : Finset R2d) :
    Metric.diam (Erdos99.cVerts A : Set ℂ) = Metric.diam (A : Set R2d) := by
  unfold Erdos99.cVerts
  rw [Finset.coe_image]
  exact Erdos99.toC.diam_image _
theorem IsLexMinimalOptimum.mem_convexHull_diamPoints_of_mem_face {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hb : Bornology.IsBounded F) {x : R2d} (hx : Erdos99.toC x ∈ F) :
    x ∈ convexHull ℝ (diamPoints A : Set R2d) := by
  have hsep := h.1.isOptimal.sep
  have hplane := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  have h1 := Erdos99.boundedFace_subset_hull hplane hF hb hx
  rw [toC_mem_convexHull_iff] at h1
  exact convexHull_min h.core_subset_convexHull_diamPoints (convex_convexHull ℝ _) h1
theorem mainFace_spec {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (hΩ : (omegaStar A).Nonempty) :
    mainFace A ∈ coreFaces A ∧ ∀ x ∈ convexHull ℝ (omegaStar A), Erdos99.toC x ∈ mainFace A := by
  have hm := h.1
  have hex : ∃ F ∈ coreFaces A, ∀ x ∈ convexHull ℝ (omegaStar A), Erdos99.toC x ∈ F :=
    (h.isNormalForm.hull_form_of_le hm.1.sep hm.2.1 _ le_rfl).2 hΩ
  unfold mainFace
  rw [dif_pos hex]
  exact Classical.choose_spec hex
theorem card_rattlers_add_core {n : ℕ} {A : Finset R2d} (h : IsOptimal n A) :
    (rattlers A).card + (core A).card = n := by
  have h1 := Finset.card_sdiff_add_card_eq_card (core_subset A)
  rw [h.1] at h1
  exact h1
theorem card_split (R : Finset R2d) (F : Set ℂ) :
    (R.filter (fun x => Erdos99.toC x ∈ F)).card + (R.filter (fun x => Erdos99.toC x ∉ F)).card =
      R.card := by
  convert Finset.card_filter_add_card_filter_not (s := R) (fun x => Erdos99.toC x ∈ F)
theorem one_face (hZ4 : Z4aCount) {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    (hbig : nThinBound A < (n : ℝ) - ((core A).card : ℝ)) :
    (omegaStar A).Nonempty ∧ mainFace A ∈ coreFaces A ∧
      (∀ x ∈ convexHull ℝ (omegaStar A), Erdos99.toC x ∈ mainFace A) ∧
      (((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card : ℝ) < nThinBound A := by
  have hZ : Z4aAt A := hZ4 n A h
  unfold Z4aAt at hZ
  have hR := card_rattlers_add_core h.1.1
  have hR' : ((rattlers A).card : ℝ) = (n : ℝ) - ((core A).card : ℝ) := by
    have h1 : (((rattlers A).card + (core A).card : ℕ) : ℝ) = (n : ℝ) := by rw [hR]
    push_cast at h1
    linarith
  have hΩ : (omegaStar A).Nonempty := by
    by_contra hne
    have hall : (rattlers A).filter (fun x => x ∉ omegaStar A) = rattlers A :=
      Finset.filter_true_of_mem (fun x _ hx => hne ⟨x, hx⟩)
    rw [hall, hR'] at hZ
    linarith
  have hspec := mainFace_spec h hΩ
  refine ⟨hΩ, hspec.1, hspec.2, ?_⟩
  have hsub : (rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A) ⊆
      (rattlers A).filter (fun x => x ∉ omegaStar A) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, fun hxΩ => hx.2 (hspec.2 x (subset_convexHull ℝ _ hxΩ))⟩
  have h1 : (((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card : ℝ) ≤
      (((rattlers A).filter (fun x => x ∉ omegaStar A)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith
theorem quarter_pi_bound {n D : ℝ} (hn : 0 ≤ n) (hD : 0 ≤ D)
    (h : D ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) + 2 / Real.sqrt 3) :
    Real.pi / 4 * D ^ 2 - Real.pi / Real.sqrt 3 * D ≤ Real.sqrt 3 / 2 * n := by
  have hσ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hσ0 : Real.sqrt 3 ≠ 0 := hσ.ne'
  have hπ := Real.pi_pos
  have hπ0 : Real.pi ≠ 0 := hπ.ne'
  have hR0 : 0 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := Real.sqrt_nonneg _
  have hR2 : Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) ^ 2 = 2 * Real.sqrt 3 * n / Real.pi :=
    Real.sq_sqrt (by positivity)
  have hb0 : 0 < 2 / Real.sqrt 3 := by positivity
  have key : D ^ 2 - 2 * (2 / Real.sqrt 3) * D ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) ^ 2 := by
    rcases le_or_gt (2 / Real.sqrt 3) D with h1 | h1
    · have h2 : D - 2 / Real.sqrt 3 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := by linarith
      have h3 : 0 ≤ D - 2 / Real.sqrt 3 := by linarith
      nlinarith [mul_le_mul h2 h2 h3 hR0]
    · nlinarith [mul_nonneg hD (show (0 : ℝ) ≤ 2 * (2 / Real.sqrt 3) - D by linarith),
        sq_nonneg (Real.sqrt (2 * Real.sqrt 3 * n / Real.pi))]
  have e1 : Real.pi / 4 * (2 * Real.sqrt 3 * n / Real.pi) = Real.sqrt 3 / 2 * n := by
    field_simp
    ring
  have e2 : Real.pi / Real.sqrt 3 * D = Real.pi / 4 * (2 * (2 / Real.sqrt 3) * D) := by
    field_simp
    ring
  rw [hR2] at key
  have h4 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ Real.pi / 4)
  rw [e2]
  linarith
theorem diam_sq_le_five {n D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D)
    (h : D ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) + 2 / Real.sqrt 3) : D ^ 2 ≤ 5 * n := by
  have hσ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hσ2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσle : Real.sqrt 3 ≤ 7 / 4 := by nlinarith
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hR0 : 0 ≤ Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) := Real.sqrt_nonneg _
  have hR2 : Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) ^ 2 = 2 * Real.sqrt 3 * n / Real.pi :=
    Real.sq_sqrt (by positivity)
  have hRn : 2 * Real.sqrt 3 * n / Real.pi ≤ 7 / 6 * n := by
    rw [div_le_iff₀ hπ]
    nlinarith [mul_nonneg (sub_nonneg.2 hσle) (by linarith : (0 : ℝ) ≤ n),
      mul_nonneg (sub_nonneg.2 hπ3.le) (by linarith : (0 : ℝ) ≤ n)]
  have hb2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, hσ2]
    norm_num
  have hb0 : 0 < 2 / Real.sqrt 3 := by positivity
  have h1 : D ^ 2 ≤ (Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) + 2 / Real.sqrt 3) ^ 2 :=
    pow_le_pow_left₀ hD h 2
  nlinarith [sq_nonneg (Real.sqrt (2 * Real.sqrt 3 * n / Real.pi) - 2 / Real.sqrt 3)]
theorem card_le_nine_diam_sq (A : Finset R2d) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hD : 1 ≤ Metric.diam (A : Set R2d)) : (A.card : ℝ) ≤ 9 * Metric.diam (A : Set R2d) ^ 2 := by
  have h := E99.DensityBound.card_le_density_mul_sq A hsep
  have hσ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hσ2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσge : 17 / 10 ≤ Real.sqrt 3 := by nlinarith
  have hπ := Real.pi_lt_d2
  have hk : Real.pi / (2 * Real.sqrt 3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2 : 0 ≤ (Metric.diam (A : Set R2d) + 2) ^ 2 := sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_right hk h2
  nlinarith
theorem le_of_sq_le_sq' {X Y : ℝ} (hY : 0 ≤ Y) (h : X ^ 2 ≤ Y ^ 2) : X ≤ Y := by
  nlinarith
theorem caseH_numeric {n D c s u : ℝ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hc0 : 0 ≤ c) (hs0 : 0 ≤ s)
    (hcs : c = s * n) (hu0 : 0 ≤ u) (hun : u ^ 2 * n = 1) (hD5 : D ^ 2 ≤ 5 * n)
    (hn9 : n ≤ 9 * D ^ 2) :
    150 * D * Real.sqrt c + 30 * c + 44 * D + 17 * Real.sqrt c + 3 ≤
        n * (467 * Real.sqrt s + 30 * s + 135 * u) ∧
      1 ≤ 3 * u * D ∧ Real.sqrt c ≤ 3 * Real.sqrt s * D ∧
      83 * D * Real.sqrt c + 18 * c + 27 * D + 10 * Real.sqrt c + 2 ≤
        D ^ 2 * (279 * Real.sqrt s + 162 * s + 87 * u) := by
  have hr0 := Real.sqrt_nonneg c
  have hr2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc0
  have hq0 := Real.sqrt_nonneg s
  have hq2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have i1 : D * Real.sqrt c ≤ 3 * Real.sqrt s * n := by
    apply le_of_sq_le_sq' (by positivity)
    have e1 : (D * Real.sqrt c) ^ 2 = D ^ 2 * c := by rw [mul_pow, hr2]
    have e2 : (3 * Real.sqrt s * n) ^ 2 = 9 * s * n ^ 2 := by
      rw [mul_pow, mul_pow, hq2]
      ring
    rw [e1, e2, hcs]
    nlinarith [mul_le_mul_of_nonneg_right hD5 (mul_nonneg hs0 hn0), mul_nonneg hs0 (sq_nonneg n)]
  have i2 : D ≤ 3 * n * u := by
    apply le_of_sq_le_sq' (by positivity)
    have e1 : (3 * n * u) ^ 2 = 9 * n * (u ^ 2 * n) := by ring
    rw [e1, hun]
    nlinarith
  have i3 : Real.sqrt c ≤ Real.sqrt s * n := by
    apply le_of_sq_le_sq' (by positivity)
    rw [hr2, mul_pow, hq2, hcs]
    nlinarith [mul_le_mul_of_nonneg_left (show n ≤ n ^ 2 by nlinarith) hs0]
  have i4 : 1 ≤ n * u := by
    have h0 : 0 ≤ n * u := by positivity
    have h5 : (n * u) ^ 2 = n := by
      rw [show (n * u) ^ 2 = n * (u ^ 2 * n) by ring, hun, mul_one]
    nlinarith
  have ib : 1 ≤ 3 * u * D := by
    have h0 : 0 ≤ 3 * u * D := by positivity
    have h1 : 1 ≤ (3 * u * D) ^ 2 := by
      have e1 : (3 * u * D) ^ 2 = 9 * u ^ 2 * D ^ 2 := by ring
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left hn9 (sq_nonneg u)]
    nlinarith
  have ic : Real.sqrt c ≤ 3 * Real.sqrt s * D := by
    apply le_of_sq_le_sq' (by positivity)
    rw [hr2, show (3 * Real.sqrt s * D) ^ 2 = 9 * Real.sqrt s ^ 2 * D ^ 2 by ring, hq2, hcs]
    nlinarith [mul_le_mul_of_nonneg_left hn9 hs0]
  refine ⟨?_, ib, ic, ?_⟩
  · nlinarith
  · have d1 : D * Real.sqrt c ≤ 3 * Real.sqrt s * D ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ic hD0]
    have d2 : c ≤ 9 * s * D ^ 2 := by
      rw [hcs]
      nlinarith [mul_le_mul_of_nonneg_left hn9 hs0]
    have d3 : D ≤ 3 * u * D ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ib hD0]
    have d4 : Real.sqrt c ≤ 3 * Real.sqrt s * D ^ 2 := by
      have h1 : 3 * Real.sqrt s * D ≤ 3 * Real.sqrt s * D ^ 2 := by
        have h2 : D ≤ D ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt s)]
      linarith
    have d5 : 1 ≤ 3 * u * D ^ 2 := by
      have h2 : D ≤ D ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * u)]
    nlinarith
theorem isoperimetric_step {p e D a q : ℝ} (hp : 0 < p) (he : 0 ≤ e) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (ha : (p / 4 - e) * D ^ 2 ≤ a) (hiso : 4 * p * a ≤ q ^ 2) : (p - 4 * e) * D ≤ q := by
  by_cases h : (p - 4 * e) * D ≤ 0
  · linarith
  · rw [not_le] at h
    have h1 : 0 < p - 4 * e := by
      by_contra h2
      rw [not_lt] at h2
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ -(p - 4 * e) by linarith) hD]
    have h3 : (p - 4 * e) ^ 2 ≤ p ^ 2 - 4 * p * e := by nlinarith [mul_nonneg he h1.le]
    have h4 : (p - 4 * e) ^ 2 * D ^ 2 ≤ (p ^ 2 - 4 * p * e) * D ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg D)
    have h5 : (p ^ 2 - 4 * p * e) * D ^ 2 = 4 * p * ((p / 4 - e) * D ^ 2) := by ring
    have h6 : 4 * p * ((p / 4 - e) * D ^ 2) ≤ 4 * p * a := mul_le_mul_of_nonneg_left ha (by linarith)
    have h7 : ((p - 4 * e) * D) ^ 2 ≤ q ^ 2 := by
      have e1 : ((p - 4 * e) * D) ^ 2 = (p - 4 * e) ^ 2 * D ^ 2 := by ring
      rw [e1]
      linarith
    exact le_of_sq_le_sq' hq h7
theorem caseH_bounds (hZ5 : Z5Rim) (hP11 : DiamUpper) (hRF : RattlersPerFace)
    (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hΩ : (omegaStar A).Nonempty)
    (hb : Bornology.IsBounded (mainFace A)) :
    Real.sqrt 3 / 2 * ((n : ℝ) - ((core A).card : ℝ) -
        (((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card : ℝ)) ≤
      cArea (mainFace A) ∧
    Real.pi / 4 * Metric.diam (A : Set R2d) ^ 2 -
        Real.pi / Real.sqrt 3 * Metric.diam (A : Set R2d) ≤ Real.sqrt 3 / 2 * (n : ℝ) ∧
    (∃ P : Finset ℂ, IsFacePolygon A (mainFace A) P ∧ (∀ e ∈ Erdos99.cSides P, sym2Len e = 1) ∧
      4 * Real.pi * cArea (mainFace A) ≤ (P.card : ℝ) ^ 2 ∧
      (P.card : ℝ) ≤ polyPerimeter (Erdos99.cVerts A) ∧
      polyPerimeter (Erdos99.cVerts A) ≤ Real.pi * Metric.diam (A : Set R2d)) ∧
    (∀ v ∈ core A, Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set R2d))) ≤
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4)) ∧
    Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) ∧
    (∃ d : ℝ, d ^ 2 < z5Bound A ∧
      ∀ v ∈ core A, Metric.infDist v (frontier (convexHull ℝ (A : Set R2d))) ≤ d) := by
  have hm := h.1
  have hopt := hm.1
  have hsep := hopt.sep
  have htf := hm.2.1
  have hNF := h.isNormalForm
  obtain ⟨hF, hFΩ⟩ := mainFace_spec h hΩ
  have hz5 : Z5At A := hZ5 n A h
  have hz5' := hz5 hΩ
  set F := mainFace A with hF_def
  have hR := card_rattlers_add_core hopt
  have hsplit := card_split (rattlers A) F
  have hRFk : RattlersPerFaceAt A := hRF n A h
  have hRF1 := hRFk F hF hb
  have hσ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hH2a : Real.sqrt 3 / 2 * ((n : ℝ) - ((core A).card : ℝ) -
      (((rattlers A).filter (fun x => Erdos99.toC x ∉ F)).card : ℝ)) ≤ cArea F := by
    have e1 : Real.sqrt 3 / 2 * (2 / Real.sqrt 3 * cArea F) = cArea F := by
      field_simp
    have e2 := mul_le_mul_of_nonneg_left hRF1 (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)
    have e3 : (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) +
        (((rattlers A).filter (fun x => Erdos99.toC x ∉ F)).card : ℝ) +
        ((core A).card : ℝ) = (n : ℝ) := by
      have e4 : ((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card +
          ((rattlers A).filter (fun x => Erdos99.toC x ∉ F)).card + (core A).card = n := by
        omega
      exact_mod_cast e4
    have e5 : (n : ℝ) - ((core A).card : ℝ) -
        (((rattlers A).filter (fun x => Erdos99.toC x ∉ F)).card : ℝ) =
        (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) := by linarith
    rw [e5]
    linarith
  have hP11k : DiamUpperAt A := hP11 n A hopt
  unfold DiamUpperAt at hP11k
  rw [hopt.1] at hP11k
  have hH2b := quarter_pi_bound (Nat.cast_nonneg n) Metric.diam_nonneg hP11k
  obtain ⟨P, hP⟩ := hNF.exists_facePolygon hsep hF hb
  have hint := hP.nonempty_interior hF
  have hper : polyPerimeter P = (P.card : ℝ) := hP.polyPerimeter_eq hF
  have hiso := hIso P hint
  rw [hper, ← hP.2.2.1] at hiso
  have hPA : (P : Set ℂ) ⊆ convexHull ℝ (Erdos99.cVerts A : Set ℂ) := by
    intro w hw
    apply subset_convexHull
    have h1 := hP.1 (Finset.mem_coe.1 hw)
    exact Finset.mem_coe.2 (Finset.image_subset_image (core_subset A) h1)
  have hmono := hMono P (Erdos99.cVerts A) hint hPA
  rw [hper] at hmono
  have hint' : (interior (convexHull ℝ (Erdos99.cVerts A : Set ℂ))).Nonempty :=
    hint.mono (interior_mono (convexHull_min hPA (convex_convexHull ℝ _)))
  have hbar := hBar (Erdos99.cVerts A) hint'
  rw [diam_cVerts] at hbar
  have hC3 : 3 ≤ (core A).card := by
    have h3 := hP.three_le_card hsep htf hF hb
    have h4 := Finset.card_le_card hP.cornersR_subset_core
    omega
  have hρ0 := rho0_lt hsep htf hC3
  obtain ⟨z, hz⟩ := hΩ
  have hz' : z ∈ freeCentres A (2 * Real.sqrt ((core A).card : ℝ)) := hz
  rw [mem_freeCentres] at hz'
  have hc0 : (0 : ℝ) < ((core A).card : ℝ) := by
    have h1 : 0 < (core A).card := by omega
    exact_mod_cast h1
  have hρpos : 0 < 2 * Real.sqrt ((core A).card : ℝ) := mul_pos two_pos (Real.sqrt_pos.2 hc0)
  have hzF : Erdos99.toC z ∈ F := hFΩ z (subset_convexHull ℝ _ hz)
  have hball : ∀ w ∈ Metric.ball z (2 * Real.sqrt ((core A).card : ℝ)), Erdos99.toC w ∈ F :=
    subset_coreFace hF (convex_ball z _).isPreconnected hz'.2 (Metric.mem_ball_self hρpos) hzF
  have hlen4 := hP.four_mul_le_card hsep htf hF hb hρpos hball
  have hzQ : z ∈ convexHull ℝ (diamPoints A : Set R2d) :=
    h.mem_convexHull_diamPoints_of_mem_face hF hb hzF
  have hAne : A.Nonempty := Finset.Nonempty.mono (core_subset A) (core_nonempty A hopt.2.1)
  have hfne : (frontier (convexHull ℝ (diamPoints A : Set R2d))).Nonempty := by
    obtain ⟨t, ht⟩ := diamPoints_nonempty hAne
    exact ⟨t, diamPoints_subset_frontier A (Finset.mem_coe.2 ht)⟩
  have hdepth : 2 * Real.sqrt ((core A).card : ℝ) ≤
      Metric.infDist z (frontier (convexHull ℝ (diamPoints A : Set R2d))) :=
    le_infDist_frontier_of_ball_subset hfne
      (fun w hw => h.mem_convexHull_diamPoints_of_mem_face hF hb (hball w hw))
  have hlen : 2 * Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      (faceLen (core A) F : ℝ) := by
    have hfl : faceLen (core A) F = P.card := hP.card_bdryEdges hF
    rw [hfl]
    have hsq := Real.sqrt_nonneg ((core A).card : ℝ)
    linarith
  obtain ⟨-, hrim, hρ⟩ := h.rim_width hF hb hlen hzQ hzF (lt_of_lt_of_le hρ0 hdepth)
  exact ⟨hH2a, hH2b, ⟨P, hP, hP.sym2Len_eq_one, hiso, hmono, hbar⟩, hrim, hρ, hz5'⟩
theorem rpow_third_fortieth : ((155 : ℝ) * (1 / 9920000)) ^ ((1 : ℝ) / 3) = 1 / 40 := by
  have h1 : (155 : ℝ) * (1 / 9920000) = (1 / 40) ^ (3 : ℕ) := by norm_num
  have h2 : ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [h1, h2]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
theorem k5Bound_fortieth_le : k5Bound (1 / 40) ≤ 23 / 100 := by
  unfold k5Bound
  rw [Real.tan_arcsin]
  have h1 : (1 : ℝ) / 2 ≤ Real.sqrt (1 - (1 / 40) ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h2 : (1 / 40 : ℝ) / Real.sqrt (1 - (1 / 40) ^ 2) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith
noncomputable def rateG1 (s u : ℝ) : ℝ := 467 * Real.sqrt s + 30 * s + 135 * u
noncomputable def rateE2 (s u : ℝ) : ℝ := 6 * u + 9 * (s + rateG1 s u)
noncomputable def rateX (s u : ℝ) : ℝ := 279 * Real.sqrt s + 162 * s + 87 * u
noncomputable def rateEta (s u : ℝ) : ℝ :=
  rateG1 s u + 4 * rateE2 s u + 6 * Real.sqrt s + Real.sqrt (rateX s u)
theorem rate_facts {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    0 ≤ rateG1 s u ∧ 0 ≤ rateE2 s u ∧ 0 ≤ rateX s u ∧ rateG1 s u ≤ rateEta s u ∧
      4 * rateE2 s u ≤ rateEta s u ∧ 6 * Real.sqrt s ≤ rateEta s u ∧
      Real.sqrt (rateX s u) ≤ rateEta s u := by
  have hq := Real.sqrt_nonneg s
  have hg : 0 ≤ rateG1 s u := by
    unfold rateG1
    linarith
  have he : 0 ≤ rateE2 s u := by
    unfold rateE2
    linarith
  have hX : 0 ≤ rateX s u := by
    unfold rateX
    linarith
  have hXs := Real.sqrt_nonneg (rateX s u)
  refine ⟨hg, he, hX, ?_, ?_, ?_, ?_⟩ <;> unfold rateEta <;> linarith
theorem tendsto_rateG1 {s u : ℕ → ℝ} (hs : Filter.Tendsto s Filter.atTop (nhds 0))
    (hu : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => rateG1 (s k) (u k)) Filter.atTop (nhds 0) := by
  have hq : Filter.Tendsto (fun k => Real.sqrt (s k)) Filter.atTop (nhds 0) := by
    have h1 := hs.sqrt
    rw [Real.sqrt_zero] at h1
    exact h1
  have h1 := ((hq.const_mul 467).add (hs.const_mul 30)).add (hu.const_mul 135)
  simp only [mul_zero, add_zero] at h1
  exact h1
theorem tendsto_rateEta {s u : ℕ → ℝ} (hs : Filter.Tendsto s Filter.atTop (nhds 0))
    (hu : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => rateEta (s k) (u k)) Filter.atTop (nhds 0) := by
  have hq : Filter.Tendsto (fun k => Real.sqrt (s k)) Filter.atTop (nhds 0) := by
    have h1 := hs.sqrt
    rw [Real.sqrt_zero] at h1
    exact h1
  have hg := tendsto_rateG1 hs hu
  have he : Filter.Tendsto (fun k => rateE2 (s k) (u k)) Filter.atTop (nhds 0) := by
    have h1 := (hu.const_mul 6).add ((hs.add hg).const_mul 9)
    simp only [mul_zero, add_zero] at h1
    exact h1
  have hX : Filter.Tendsto (fun k => Real.sqrt (rateX (s k) (u k))) Filter.atTop (nhds 0) := by
    have h1 := (((hq.const_mul 279).add (hs.const_mul 162)).add (hu.const_mul 87)).sqrt
    simp only [mul_zero, add_zero, Real.sqrt_zero] at h1
    exact h1
  have h1 := ((hg.add (he.const_mul 4)).add (hq.const_mul 6)).add hX
  simp only [mul_zero, add_zero] at h1
  exact h1
theorem sqrt3_consts : 0 < Real.sqrt 3 ∧ Real.sqrt 3 / 2 ≤ 1 ∧ Real.pi / Real.sqrt 3 ≤ 2 := by
  have hσ : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hσ2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσge : 17 / 10 ≤ Real.sqrt 3 := by nlinarith
  have hσle : Real.sqrt 3 ≤ 2 := by nlinarith
  refine ⟨hσ, by linarith, ?_⟩
  rw [div_le_iff₀ hσ]
  linarith [Real.pi_lt_d2]
theorem caseH_arith {n D c m a k per r d s u nth z5 : ℝ}
    (hn : 0 < n) (hD0 : 0 ≤ D) (hc : c = s * n) (hs0 : 0 ≤ s) (hu0 : 0 ≤ u) (hk0 : 0 ≤ k)
    (hm0 : 0 ≤ m) (hm : m < nth) (hN : nth ≤ n * rateG1 s u) (hib : 1 ≤ 3 * u * D)
    (hic : Real.sqrt c ≤ 3 * Real.sqrt s * D) (hn9 : n ≤ 9 * D ^ 2) (hz5 : z5 ≤ D ^ 2 * rateX s u)
    (hH2a : Real.sqrt 3 / 2 * (n - c - m) ≤ a)
    (hH2b : Real.pi / 4 * D ^ 2 - Real.pi / Real.sqrt 3 * D ≤ Real.sqrt 3 / 2 * n)
    (hiso : 4 * Real.pi * a ≤ k ^ 2) (hbar : per ≤ Real.pi * D)
    (hr : r < 2 * Real.sqrt c) (hd : d ^ 2 < z5) :
    m ≤ rateEta s u * n ∧ (Real.pi / 4 - rateEta s u) * D ^ 2 ≤ a ∧
      2 * Real.sqrt (Real.pi * a) ≤ k ∧ (Real.pi - rateEta s u) * D ≤ k ∧
      per ≤ k + rateEta s u * D ∧ r ≤ rateEta s u * D ∧ d ≤ rateEta s u * D := by
  obtain ⟨hσ, hσ1, hπσ⟩ := sqrt3_consts
  obtain ⟨hg0, he0, hX0, hgη, heη, hqη, hXη⟩ := rate_facts hs0 hu0
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg hs0 hn.le
  have hπ := Real.pi_pos
  have p1 : Real.sqrt 3 / 2 * (c + m) ≤ c + m := mul_le_of_le_one_left (by linarith) hσ1
  have p2 : Real.pi / Real.sqrt 3 * D ≤ 2 * D := mul_le_mul_of_nonneg_right hπσ hD0
  have p3 : D * 1 ≤ D * (3 * u * D) := mul_le_mul_of_nonneg_left hib hD0
  have p4 : n * (s + rateG1 s u) ≤ 9 * D ^ 2 * (s + rateG1 s u) :=
    mul_le_mul_of_nonneg_right hn9 (by linarith)
  have he : rateE2 s u = 6 * u + 9 * (s + rateG1 s u) := rfl
  have hAe : (Real.pi / 4 - rateE2 s u) * D ^ 2 ≤ a := by
    rw [he]
    linarith
  have h1 : rateE2 s u ≤ rateEta s u := by linarith
  have hk := isoperimetric_step hπ he0 hD0 hk0 hAe hiso
  have q1 : n * rateG1 s u ≤ n * rateEta s u := mul_le_mul_of_nonneg_left hgη hn.le
  have q2 : rateE2 s u * D ^ 2 ≤ rateEta s u * D ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg D)
  have q3 : 4 * rateE2 s u * D ≤ rateEta s u * D := mul_le_mul_of_nonneg_right heη hD0
  have q4 : 6 * Real.sqrt s * D ≤ rateEta s u * D := mul_le_mul_of_nonneg_right hqη hD0
  have q5 : Real.sqrt (rateX s u) * D ≤ rateEta s u * D := mul_le_mul_of_nonneg_right hXη hD0
  have hsq : Real.sqrt (Real.pi * a) ≤ k / 2 := by
    calc Real.sqrt (Real.pi * a) ≤ Real.sqrt ((k / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = k / 2 := Real.sqrt_sq (by linarith)
  have hdX : d ≤ Real.sqrt (rateX s u) * D := by
    apply le_of_sq_le_sq' (mul_nonneg (Real.sqrt_nonneg _) hD0)
    have e1 : (Real.sqrt (rateX s u) * D) ^ 2 = D ^ 2 * rateX s u := by
      rw [mul_pow, Real.sq_sqrt hX0]
      ring
    rw [e1]
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
theorem caseH_at (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hP11 : DiamUpper) (hRF : RattlersPerFace)
    (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) (hn : 1 ≤ n) {s u : ℝ}
    (hs0 : 0 ≤ s) (hu0 : 0 ≤ u) (hcs : ((core A).card : ℝ) = s * (n : ℝ))
    (hun : u ^ 2 * (n : ℝ) = 1) (hsmall : s + rateG1 s u < 1 / 4)
    (hout : ∀ F ∈ coreFaces A, ¬ Bornology.IsBounded F →
      (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤ 48 / 100 * (n : ℝ)) :
    mainFace A ∈ coreFaces A ∧ Bornology.IsBounded (mainFace A) ∧
      (((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card : ℝ) ≤
        rateEta s u * (A.card : ℝ) ∧
      (Real.pi / 4 - rateEta s u) * Metric.diam (A : Set R2d) ^ 2 ≤ cArea (mainFace A) ∧
      (∃ P : Finset ℂ, IsFacePolygon A (mainFace A) P ∧ (∀ e ∈ Erdos99.cSides P, sym2Len e = 1) ∧
        2 * Real.sqrt (Real.pi * cArea (mainFace A)) ≤ (P.card : ℝ) ∧
        (Real.pi - rateEta s u) * Metric.diam (A : Set R2d) ≤ (P.card : ℝ) ∧
        (P.card : ℝ) ≤ polyPerimeter (Erdos99.cVerts A) ∧
        polyPerimeter (Erdos99.cVerts A) ≤ (P.card : ℝ) + rateEta s u * Metric.diam (A : Set R2d)) ∧
      (∀ v ∈ core A, Metric.infDist v (frontier (convexHull ℝ (diamPoints A : Set R2d))) ≤
        rateEta s u * Metric.diam (A : Set R2d)) ∧
      (∀ v ∈ core A, Metric.infDist v (frontier (convexHull ℝ (A : Set R2d))) ≤
        rateEta s u * Metric.diam (A : Set R2d)) := by
  have hm := h.1
  have hopt := hm.1
  have hsep := hopt.sep
  have hcard : A.card = n := hopt.1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hD1 : 1 ≤ Metric.diam (A : Set R2d) := one_le_diam A hopt.2.1
  have hD0 : 0 ≤ Metric.diam (A : Set R2d) := by linarith
  have hc0 : (0 : ℝ) ≤ ((core A).card : ℝ) := Nat.cast_nonneg _
  have hP11k : DiamUpperAt A := hP11 n A hopt
  unfold DiamUpperAt at hP11k
  rw [hcard] at hP11k
  have hD5 := diam_sq_le_five hn1 hD0 hP11k
  have hn9 : (n : ℝ) ≤ 9 * Metric.diam (A : Set R2d) ^ 2 := by
    have h5 := card_le_nine_diam_sq A hsep hD1
    rw [hcard] at h5
    exact h5
  obtain ⟨hN, hib, hic, hz5⟩ := caseH_numeric hn1 hD1 hc0 hs0 hcs hu0 hun hD5 hn9
  have hN' : nThinBound A ≤ (n : ℝ) * rateG1 s u := hN
  have hz5' : z5Bound A ≤ Metric.diam (A : Set R2d) ^ 2 * rateX s u := hz5
  have h5 : (n : ℝ) * (s + rateG1 s u) < (n : ℝ) * (1 / 4) := mul_lt_mul_of_pos_left hsmall hnpos
  have hbig : nThinBound A < (n : ℝ) - ((core A).card : ℝ) := by linarith
  obtain ⟨hΩ, hFmem, -, hcount⟩ := one_face hZ4 h hbig
  have hsplit := card_split (rattlers A) (mainFace A)
  have hR := card_rattlers_add_core hopt
  have e3 : (((rattlers A).filter (fun x => Erdos99.toC x ∈ mainFace A)).card : ℝ) +
      (((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card : ℝ) +
      ((core A).card : ℝ) = (n : ℝ) := by
    have e4 : ((rattlers A).filter (fun x => Erdos99.toC x ∈ mainFace A)).card +
        ((rattlers A).filter (fun x => Erdos99.toC x ∉ mainFace A)).card + (core A).card = n := by
      omega
    exact_mod_cast e4
  have hb : Bornology.IsBounded (mainFace A) := by
    by_contra hnb
    have hK := hout (mainFace A) hFmem hnb
    linarith
  obtain ⟨hH2a, hH2b, ⟨P, hP, hunit, hiso, hmono, hbar⟩, hrim, hρ, ⟨d, hd, hdv⟩⟩ :=
    caseH_bounds hZ5 hP11 hRF hIso hBar hMono h hΩ hb
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := caseH_arith hnpos hD0 hcs hs0 hu0 (Nat.cast_nonneg P.card)
    (Nat.cast_nonneg _) hcount hN' hib hic hn9 hz5' hH2a hH2b hiso hbar hρ hd
  refine ⟨hFmem, hb, ?_, c2, ⟨P, hP, hunit, c3, c4, hmono, c5⟩, fun v hv => (hrim v hv).trans c6,
    fun v hv => (hdv v hv).trans c7⟩
  rw [hcard]
  exact c1
theorem isCaseH_of_lexMin_seq (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer) (hP11 : DiamUpper)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    {ν : ℕ → ℕ} {A : ℕ → Finset R2d} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A := by
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ → ℝ, ∀ k, s k = ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ) :=
    ⟨_, fun k => rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ → ℝ, ∀ k, u k = Real.sqrt (((ν k : ℕ) : ℝ)⁻¹) :=
    ⟨_, fun k => rfl⟩
  have hs : Filter.Tendsto s Filter.atTop (nhds 0) := by
    have e : s = fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ) := funext hs_def
    rw [e]
    exact hδ
  have hnR : Filter.Tendsto (fun k => ((ν k : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hν
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have e : u = fun k : ℕ => Real.sqrt (((ν k : ℕ) : ℝ)⁻¹) := funext hu_def
    rw [e]
    have h1 := (tendsto_inv_atTop_zero.comp hnR).sqrt
    rw [Real.sqrt_zero] at h1
    exact h1
  have hg := tendsto_rateG1 hs hu
  obtain ⟨N₀, hN₀⟩ := hK5 (1 / 9920000) (by norm_num) (by norm_num) (1 / 4) (by norm_num)
  rw [rpow_third_fortieth] at hN₀
  have hk5 := k5Bound_fortieth_le
  have ev1 : ∀ᶠ k in Filter.atTop, N₀ ≤ ν k := hν.eventually (Filter.eventually_ge_atTop N₀)
  have ev2 : ∀ᶠ k in Filter.atTop, 1 ≤ ν k := hν.eventually (Filter.eventually_ge_atTop 1)
  have ev3 : ∀ᶠ k in Filter.atTop, s k < 1 / 9920000 :=
    (tendsto_order.1 hs).2 (1 / 9920000) (by norm_num)
  have ev4 : ∀ᶠ k in Filter.atTop, s k + rateG1 (s k) (u k) < 1 / 4 := by
    have h1 := hs.add hg
    rw [add_zero] at h1
    exact (tendsto_order.1 h1).2 (1 / 4) (by norm_num)
  refine ⟨fun k => mainFace (A k), fun k => rateEta (s k) (u k), tendsto_rateEta hs hu, ?_⟩
  filter_upwards [ev1, ev2, ev3, ev4] with k h1 h2 h3 h4
  have hn0 : (0 : ℝ) ≤ ((ν k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnpos : (0 : ℝ) < ((ν k : ℕ) : ℝ) := by
    have h5 : (1 : ℝ) ≤ ((ν k : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hs0 : 0 ≤ s k := by
    rw [hs_def]
    exact div_nonneg (Nat.cast_nonneg _) hn0
  have hcs : ((core (A k)).card : ℝ) = s k * ((ν k : ℕ) : ℝ) := by
    rw [hs_def, div_mul_cancel₀ _ hnpos.ne']
  have hu0 : 0 ≤ u k := by
    rw [hu_def]
    exact Real.sqrt_nonneg _
  have hun : u k ^ 2 * ((ν k : ℕ) : ℝ) = 1 := by
    rw [hu_def, Real.sq_sqrt (inv_nonneg.2 hn0), inv_mul_cancel₀ hnpos.ne']
  have hout : ∀ F ∈ coreFaces (A k), ¬ Bornology.IsBounded F →
      (((rattlers (A k)).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤
        48 / 100 * ((ν k : ℕ) : ℝ) := by
    intro F hF hnb
    have hcδ : ((core (A k)).card : ℝ) ≤ 1 / 9920000 * ((ν k : ℕ) : ℝ) := by
      rw [hcs]
      exact mul_le_mul_of_nonneg_right h3.le hn0
    have hK := hN₀ (ν k) h1 (A k) (hA k) hcδ F hF hnb
    have h5 := mul_le_mul_of_nonneg_right hk5 hn0
    linarith
  exact caseH_at hZ4 hZ5 hP11 hRF hIso hBar hMono (hA k) h2 hs0 hu0 hcs hun h4 hout
theorem caseH_of_not_G3oLex (hZ4 : Z4aCount) (hZ5 : Z5Rim) (hK5 : K5Outer) (hP11 : DiamUpper)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hBar : BarbierBound) (hMono : PerimeterMono)
    (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A := by
  unfold G3oLex at hG
  obtain ⟨ν, A, hν, hA, hδ⟩ := not_not.1 hG
  exact ⟨ν, A, hν, hA, hδ,
    isCaseH_of_lexMin_seq hZ4 hZ5 hK5 hP11 hRF hIso hBar hMono hν hA hδ⟩
end Erdos99Lean
end
