import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part039
import Conjectures.Erdos.P99.Part041
import Conjectures.Erdos.P99.Part045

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

section -- Erdos99Lean.Z3
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem frontier_face_subset_drawing {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) {y : ℂ} (hy : y ∈ frontier f) :
    y ∈ EstablishedExternalResults.drawing V E := by
  by_contra hyd
  have hfo := EstablishedExternalResults.isOpen_face hf
  have hgf : connectedComponentIn (EstablishedExternalResults.drawing V E)ᶜ y ∈
      EstablishedExternalResults.faces V E :=
    EstablishedExternalResults.mem_faces_iff.2 ⟨y, hyd, rfl⟩
  have hgo := EstablishedExternalResults.isOpen_face hgf
  have hyg : y ∈ connectedComponentIn (EstablishedExternalResults.drawing V E)ᶜ y :=
    mem_connectedComponentIn hyd
  obtain ⟨w, hwg, hwf⟩ := (mem_closure_iff.1 (frontier_subset_closure hy)) _ hgo hyg
  have hgfeq := face_eq_of_mem hgf hf hwg hwf
  rw [hfo.frontier_eq] at hy
  exact hy.2 (hgfeq ▸ hyg)
theorem frontier_dart {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) (hdeg : ∀ v ∈ V, (nbrs V E v).Nonempty)
    {f : Set ℂ} (hf : f ∈ EstablishedExternalResults.faces V E) {y : ℂ} (hy : y ∈ frontier f) :
    ∃ d ∈ darts V E, y ∈ segment ℝ d.1 d.2 ∧ leftFace V E d.1 d.2 = f := by
  have hyD := frontier_face_subset_drawing hf hy
  have hcl : y ∈ closure f := frontier_subset_closure hy
  have hfo := EstablishedExternalResults.isOpen_face hf
  by_cases hyV : y ∈ V
  · obtain ⟨r, hr, hrV, hloc⟩ := exists_local_radius hP hyV
    obtain ⟨w, hwf, hwd⟩ := Metric.mem_closure_iff.1 hcl r hr
    have hwD : w ∉ EstablishedExternalResults.drawing V E := face_subset_compl' hf hwf
    have hwy : w ≠ y := by
      rintro rfl
      exact hwD hyD
    have hwB : w ∈ Metric.ball y r := by
      rw [Metric.mem_ball, dist_comm]
      exact hwd
    obtain ⟨u, hu, hwu⟩ := exists_leftFace_of_near hP hyV (hdeg y hyV) hr hrV hloc hwB hwy hwD
    have huE : s(u, y) ∈ E := swap_mem_edges (mem_nbrs.1 hu).2
    exact ⟨(u, y), (mem_darts hP).2 huE, right_mem_segment ℝ _ _,
      face_eq_of_mem (leftFace_mem_faces hP huE) hf hwu hwf⟩
  · have hyE : ∃ e ∈ E, y ∈ EstablishedExternalResults.edgeSeg e := by
      unfold EstablishedExternalResults.drawing at hyD
      rcases hyD with h | h
      · exact absurd (Finset.mem_coe.1 h) hyV
      · rw [Set.mem_iUnion₂] at h
        obtain ⟨e, he, hye⟩ := h
        exact ⟨e, he, hye⟩
    obtain ⟨e, he, hye⟩ := hyE
    induction e using Sym2.ind with
    | _ a b =>
    rw [EstablishedExternalResults.edgeSeg_mk] at hye
    have haV : a ∈ V := hP.mem_V _ he a (Sym2.mem_mk_left _ _)
    have hbV : b ∈ V := hP.mem_V _ he b (Sym2.mem_mk_right _ _)
    have hab : a ≠ b := ne_of_mem_edges hP he
    have hya : a ≠ y := fun h => hyV (h ▸ haV)
    have hyb : b ≠ y := fun h => hyV (h ▸ hbV)
    have hyo : y ∈ openSegment ℝ a b := mem_openSegment_of_ne_left_right hya hyb hye
    obtain ⟨ρ1, hρ1, hL1⟩ := leftFace_local hP he hyo
    obtain ⟨ρ2, hρ2, hL2⟩ := leftFace_local_swap hP he hyo
    have hρ0 : 0 < min ρ1 ρ2 := lt_min hρ1 hρ2
    have hρ1' := min_le_left ρ1 ρ2
    have hρ2' := min_le_right ρ1 ρ2
    obtain ⟨w, hwf, hwd⟩ := Metric.mem_closure_iff.1 hcl (min ρ1 ρ2 / 2) (by linarith)
    obtain ⟨δ, hδ, hδf⟩ := Metric.isOpen_iff.1 hfo w hwf
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    have hnorm : 0 < ‖b - a‖ := norm_pos_iff.2 hba
    have hm0 : 0 < min δ (min ρ1 ρ2 / 4) := lt_min hδ (by linarith)
    have hmδ := min_le_left δ (min ρ1 ρ2 / 4)
    have hmρ := min_le_right δ (min ρ1 ρ2 / 4)
    have hεeq : min δ (min ρ1 ρ2 / 4) / (2 * ‖b - a‖) * ‖b - a‖ = min δ (min ρ1 ρ2 / 4) / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnorm.ne']
    obtain ⟨ε, hε0, hεn⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * ‖b - a‖ = min δ (min ρ1 ρ2 / 4) / 2 :=
      ⟨_, div_pos hm0 (by positivity), hεeq⟩
    have hww' : dist (w + (ε : ℂ) * Complex.I * (b - a)) w = ε * ‖b - a‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have hw'f : w + (ε : ℂ) * Complex.I * (b - a) ∈ f := by
      apply hδf
      rw [Metric.mem_ball, hww', hεn]
      linarith
    have hwy : dist w y < min ρ1 ρ2 / 2 := by
      rw [dist_comm]
      exact hwd
    have hw'1 : w + (ε : ℂ) * Complex.I * (b - a) ∈ Metric.ball y ρ1 := by
      rw [Metric.mem_ball]
      have := dist_triangle (w + (ε : ℂ) * Complex.I * (b - a)) w y
      rw [hww', hεn] at this
      linarith
    have hw2 : w ∈ Metric.ball y ρ2 := by
      rw [Metric.mem_ball]
      linarith
    have hwc : (EstablishedExternalResults.wc a b (w + (ε : ℂ) * Complex.I * (b - a))).im =
        (EstablishedExternalResults.wc a b w).im + ε := by
      have h1 : EstablishedExternalResults.wc a b (w + (ε : ℂ) * Complex.I * (b - a)) =
          EstablishedExternalResults.wc a b w + (ε : ℂ) * Complex.I := by
        unfold EstablishedExternalResults.wc
        field_simp
        ring
      rw [h1, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    rcases lt_or_ge (EstablishedExternalResults.wc a b w).im 0 with hneg | hnn
    · have hwL := hL2 w hw2 hneg
      have hbaE : s(b, a) ∈ E := swap_mem_edges he
      refine ⟨(b, a), (mem_darts hP).2 hbaE, ?_,
        face_eq_of_mem (leftFace_mem_faces hP hbaE) hf hwL hwf⟩
      rw [segment_symm]
      exact hye
    · have hw'L := hL1 _ hw'1 (by rw [hwc]; linarith)
      exact ⟨(a, b), (mem_darts hP).2 he, hye,
        face_eq_of_mem (leftFace_mem_faces hP he) hf hw'L hw'f⟩
theorem core_hdeg {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    ∀ v ∈ Erdos99.cVerts (core A),
      (nbrs (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) v).Nonempty := by
  have hsC := isSeparated_of_subset hsep (core_subset A)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  intro v hv
  have hv' : Erdos99.toC.symm v ∈ core A := Erdos99.mem_cVerts.1 hv
  obtain ⟨hvA, q, hqA, hvq⟩ := (mem_core A _).1 hv'
  have hqC : q ∈ core A := (mem_core A q).2 ⟨hqA, _, hvA, by rw [dist_comm]; exact hvq⟩
  have hE : s(Erdos99.toC (Erdos99.toC.symm v), Erdos99.toC q) ∈ Erdos99.cUnitEdges (core A) :=
    (mk_mem_cUnitEdges _ _ _).2 ⟨hv', hqC, hvq⟩
  rw [LinearIsometryEquiv.apply_symm_apply] at hE
  exact ⟨_, mem_nbrs_of_mem hPC hE⟩
theorem IsFirstHit.exists_dart {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {z₁ z₂ y : R2d} (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hz₁ : Erdos99.toC z₁ ∈ F) :
    ∃ d ∈ uDarts (core A), uLeft (core A) d = F ∧ Erdos99.toC y ∈ segment ℝ d.1 d.2 := by
  have hsC := isSeparated_of_subset hsep (core_subset A)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  obtain ⟨d, hd, hyd, hL⟩ := frontier_dart hPC (core_hdeg hsep) hF (hy.mem_frontier hF hz₁)
  exact ⟨d, hd, hL, hyd⟩
theorem le_dist_diamPoints_of_mem_segment {A : Finset R2d} {ρ : ℝ} {z₁ z₂ y : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d)) (hy : y ∈ segment ℝ z₁ z₂) :
    ∀ t ∈ diamPoints A, ρ ≤ dist y t := by
  have hball : Metric.ball y ρ ⊆ interior (convexHull ℝ (A : Set R2d)) :=
    interior_maximal (ball_subset_of_mem_segment (convex_convexHull ℝ _) hB₁ hB₂ hy)
      Metric.isOpen_ball
  intro t ht
  by_contra hlt
  apply diamPoint_not_mem_interior_convexHull A ht
  apply hball
  rw [Metric.mem_ball, dist_comm]
  exact not_le.1 hlt
theorem IsPinned.separation_law_outer {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hz₁ : Erdos99.toC z₁ ∈ outerFace (core A))
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    (∃ d ∈ uDarts (core A), uLeft (core A) d = outerFace (core A) ∧
        Erdos99.toC y ∈ segment ℝ d.1 d.2 ∧ 2 * ρ ≤ ((walkOf (core A) d).card : ℝ)) ∧
      (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  have hsC := isSeparated_of_subset hsep (core_subset A)
  have hOf : outerFace (core A) ∈ coreFaces A := (outerFace_spec (core A) hsC).1
  obtain ⟨d, hd, hL, hyd⟩ := hy.exists_dart hsep hOf hz₁
  have ha := le_dist_diamPoints_of_mem_segment hB₁ hB₂ hy.1
  obtain ⟨t, ht, hlen⟩ := hA.outer_walk_long hsep hd hL
  have h1 := hlen _ hyd
  rw [LinearIsometryEquiv.dist_map] at h1
  have hlen' : 2 * ρ ≤ ((walkOf (core A) d).card : ℝ) := by linarith [ha t ht]
  obtain ⟨h2, h3⟩ := hA.disc_law_walk hsep htf hd hyd ρ hρ ha hlen'
  have hC : ((coreDisc A y (ρ + 1)).card : ℝ) ≤ ((core A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨⟨d, hd, hL, hyd, hlen'⟩, ha, h2, h3, by linarith⟩
theorem IsNormalForm.separation_law_outer {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hz₁ : Erdos99.toC z₁ ∈ outerFace (core A))
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    (∃ d ∈ uDarts (core A), uLeft (core A) d = outerFace (core A) ∧
        Erdos99.toC y ∈ segment ℝ d.1 d.2 ∧ 2 * ρ ≤ ((walkOf (core A) d).card : ℝ)) ∧
      (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 :=
  hA.isPinned.separation_law_outer hsep htf ρ hρ hB₁ hB₂ hz₁ hy
theorem IsPinned.separation_law_face {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hpoly : Bornology.IsBounded F → ∃ P : Finset ℂ, IsFacePolygon A F P)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) (hz₁ : Erdos99.toC z₁ ∈ F)
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    Erdos99.toC y ∈ frontier F ∧
      (∃ d ∈ uDarts (core A), uLeft (core A) d = F ∧ Erdos99.toC y ∈ segment ℝ d.1 d.2) ∧
      (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  have hsC := isSeparated_of_subset hsep (core_subset A)
  have hfr := hy.mem_frontier hF hz₁
  have hdart := hy.exists_dart hsep hF hz₁
  by_cases hb : Bornology.IsBounded F
  · obtain ⟨P, hP⟩ := hpoly hb
    obtain ⟨-, -, h3, h4, h5, h6⟩ :=
      hA.separation_law hsep htf hF hb hP ρ hρ hB₁ hB₂ hG₁ hz₁ hy
    exact ⟨hfr, hdart, h3, h4, h5, h6⟩
  · have hFO : F = outerFace (core A) := eq_outerFace (core A) hsC hF hb
    rw [hFO] at hz₁
    obtain ⟨-, h3, h4, h5, h6⟩ := hA.separation_law_outer hsep htf ρ hρ hB₁ hB₂ hz₁ hy
    exact ⟨hfr, hdart, h3, h4, h5, h6⟩
theorem IsNormalForm.separation_law_face {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ y : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hG₁ : ∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) (hz₁ : Erdos99.toC z₁ ∈ F)
    (hy : IsFirstHit (coreDrawingR A) z₁ z₂ y) :
    Erdos99.toC y ∈ frontier F ∧
      (∃ d ∈ uDarts (core A), uLeft (core A) d = F ∧ Erdos99.toC y ∈ segment ℝ d.1 d.2) ∧
      (∀ t ∈ diamPoints A, ρ ≤ dist y t) ∧
      ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) ∧
      ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 :=
  hA.isPinned.separation_law_face hsep htf hF (fun hb => hA.exists_facePolygon hsep hF hb) ρ hρ
    hB₁ hB₂ hG₁ hz₁ hy
theorem IsPinned.separation_bound_any {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hpoly : ∀ F ∈ coreFaces A, Bornology.IsBounded F → ∃ P : Finset ℂ, IsFacePolygon A F P)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty)
    (hend : (∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) ∨
      (∀ x ∈ Metric.ball z₂ ρ, x ∉ coreDrawingR A)) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  have hρ0 : 0 < ρ := by linarith
  rcases hend with hG | hG
  · obtain ⟨F, hF, hz⟩ := exists_mem_coreFace (hG z₁ (Metric.mem_ball_self hρ0))
    obtain ⟨y, hy⟩ := exists_isFirstHit (isClosed_coreDrawingR A) hmeet
    exact (hA.separation_law_face hsep htf hF (hpoly F hF) ρ hρ hB₁ hB₂ hG hz hy).2.2.2.2.2
  · obtain ⟨F, hF, hz⟩ := exists_mem_coreFace (hG z₂ (Metric.mem_ball_self hρ0))
    rw [segment_symm] at hmeet
    obtain ⟨y, hy⟩ := exists_isFirstHit (isClosed_coreDrawingR A) hmeet
    exact (hA.separation_law_face hsep htf hF (hpoly F hF) ρ hρ hB₂ hB₁ hG hz hy).2.2.2.2.2
theorem IsNormalForm.separation_bound_any {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty)
    (hend : (∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) ∨
      (∀ x ∈ Metric.ball z₂ ρ, x ∉ coreDrawingR A)) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 :=
  hA.isPinned.separation_bound_any hsep htf (fun _ hF hb => hA.exists_facePolygon hsep hF hb) ρ hρ
    hB₁ hB₂ hmeet hend
theorem IsPinned.separation_bound_outer {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) {z₁ z₂ : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hz₁ : Erdos99.toC z₁ ∈ outerFace (core A))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty) :
    ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4 := by
  obtain ⟨y, hy⟩ := exists_isFirstHit (isClosed_coreDrawingR A) hmeet
  exact (hA.separation_law_outer hsep htf ρ hρ hB₁ hB₂ hz₁ hy).2.2.2.2
theorem core_nonempty_of_mem_coreDrawingR {A : Finset R2d} {x : R2d} (hx : x ∈ coreDrawingR A) :
    (core A).Nonempty := by
  rcases (mem_coreDrawingR A x).1 hx with h | ⟨p, hp, -⟩
  · exact ⟨x, h⟩
  · exact ⟨p, hp⟩
theorem lt_two_sqrt_of_bound {A : Finset R2d} (hC : (core A).Nonempty) (ρ : ℝ)
    (h : 1 / 2 < ρ → ρ ^ 2 ≤ 4 * ((core A).card : ℝ) - 31 / 4) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  have hC1 : (1 : ℝ) ≤ ((core A).card : ℝ) := by exact_mod_cast Finset.card_pos.2 hC
  have hs1 : 1 ≤ Real.sqrt ((core A).card : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hC1
  rcases le_or_gt ρ (1 / 2) with hρ | hρ
  · linarith
  · have hb := h hρ
    have hkey : (ρ / 2) ^ 2 < ((core A).card : ℝ) := by nlinarith
    have hsq : Real.sqrt ((ρ / 2) ^ 2) < Real.sqrt ((core A).card : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) hkey
    rw [Real.sqrt_sq (by linarith)] at hsq
    linarith
theorem IsNormalForm.separation_lt {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) {z₁ z₂ : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty)
    (hend : (∀ x ∈ Metric.ball z₁ ρ, x ∉ coreDrawingR A) ∨
      (∀ x ∈ Metric.ball z₂ ρ, x ∉ coreDrawingR A)) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  obtain ⟨x, hxs, hx⟩ := hmeet
  exact lt_two_sqrt_of_bound (core_nonempty_of_mem_coreDrawingR hx) ρ
    (fun hρ => hA.separation_bound_any hsep htf ρ hρ hB₁ hB₂ ⟨x, hxs, hx⟩ hend)
theorem IsPinned.two_outer_discs_lt {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) {z₁ z₂ : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ outerFace (core A))
    (_hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ outerFace (core A))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  obtain ⟨x, hxs, hx⟩ := hmeet
  refine lt_two_sqrt_of_bound (core_nonempty_of_mem_coreDrawingR hx) ρ fun hρ => ?_
  exact hA.separation_bound_outer hsep htf ρ hρ hB₁ hB₂
    (hd₁ z₁ (Metric.mem_ball_self (by linarith))) ⟨x, hxs, hx⟩
theorem IsNormalForm.two_outer_discs_lt {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) {z₁ z₂ : R2d}
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ outerFace (core A))
    (hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ outerFace (core A))
    (hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) :=
  hA.isPinned.two_outer_discs_lt hsep htf ρ hB₁ hB₂ hd₁ hd₂ hmeet
theorem IsNormalForm.two_discs_lt {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 0 < ρ) {z₁ z₂ : R2d} {F₁ F₂ : Set ℂ} (hF₁ : F₁ ∈ coreFaces A)
    (hF₂ : F₂ ∈ coreFaces A)
    (hB₁ : Metric.ball z₁ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hB₂ : Metric.ball z₂ ρ ⊆ convexHull ℝ (A : Set R2d))
    (hd₁ : ∀ x ∈ Metric.ball z₁ ρ, Erdos99.toC x ∈ F₁)
    (hd₂ : ∀ x ∈ Metric.ball z₂ ρ, Erdos99.toC x ∈ F₂)
    (hsepd : F₁ ≠ F₂ ∨ (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty) :
    ρ < 2 * Real.sqrt ((core A).card : ℝ) := by
  have hmeet : (segment ℝ z₁ z₂ ∩ coreDrawingR A).Nonempty := by
    rcases hsepd with hne | h
    · by_contra hno
      have hsub := subset_coreFace hF₁ (convex_segment z₁ z₂).isPreconnected
        (fun w hw hwD => hno ⟨w, hw, hwD⟩) (left_mem_segment ℝ z₁ z₂)
        (hd₁ z₁ (Metric.mem_ball_self hρ))
      exact hne (coreFace_eq hF₁ hF₂ (hsub z₂ (right_mem_segment ℝ z₁ z₂))
        (hd₂ z₂ (Metric.mem_ball_self hρ)))
    · exact h
  exact hA.separation_lt hsep htf ρ hB₁ hB₂ hmeet
    (Or.inl fun x hx => not_mem_coreDrawingR_of_mem_face hF₁ (hd₁ x hx))
theorem card_unitEdges_le_choose (A : Finset R2d) :
    (unitEdges A).card ≤ Nat.choose ((core A).card + 1) 2 := by
  rw [← Finset.card_sym2]
  apply Finset.card_le_card
  intro e he
  obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e he
  rw [Finset.mem_sym2_iff]
  intro x hx
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact (mem_core A x).2 ⟨hp, q, hq, hpq⟩
  · exact (mem_core A x).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
theorem rho0_lt_of_two_le {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hC : 2 ≤ (core A).card) :
    Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) := by
  rcases (show 3 ≤ (core A).card ∨ (core A).card = 2 by omega) with h3 | h2
  · exact rho0_lt hsep htf h3
  · have hu := card_unitEdges_le_choose A
    rw [h2] at hu
    have hu3 : ((unitEdges A).card : ℝ) ≤ 3 := by
      have hc : Nat.choose (2 + 1) 2 = 3 := by decide
      rw [hc] at hu
      exact_mod_cast hu
    have hC2 : ((core A).card : ℝ) = 2 := by exact_mod_cast h2
    rw [hC2]
    have e : (2 * Real.sqrt 2) ^ 2 = (8 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    calc Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4)
        < Real.sqrt ((2 * Real.sqrt 2) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by rw [e]; linarith)
      _ = 2 * Real.sqrt 2 := Real.sqrt_sq (by positivity)
theorem two_le_card_core_of_dart {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) : 2 ≤ (core A).card := by
  have hsC := isSeparated_of_subset hsep (core_subset A)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have he := (mem_darts hPC).1 hd
  obtain ⟨h1C, h2C, h12⟩ := (mk_mem_cUnitEdges' (core A) d.1 d.2).1 he
  have hne : Erdos99.toC.symm d.1 ≠ Erdos99.toC.symm d.2 := by
    intro h
    have h' := congrArg Erdos99.toC h
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at h'
    rw [h', dist_self] at h12
    exact zero_ne_one h12
  have h1 := Finset.one_lt_card.2 ⟨_, h1C, _, h2C, hne⟩
  omega
theorem IsPinned.depth_bound_outer_lt {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A))
    {y : R2d} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2) :
    Metric.infDist y (diamPoints A : Set R2d) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) ∧
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) :=
  ⟨hA.depth_bound_outer hsep htf hd hO hy,
    rho0_lt_of_two_le hsep htf (two_le_card_core_of_dart hsep hd)⟩
theorem IsNormalForm.depth_bound_outer_lt {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A))
    {y : R2d} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2) :
    Metric.infDist y (diamPoints A : Set R2d) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) ∧
      Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) < 2 * Real.sqrt ((core A).card : ℝ) :=
  hA.isPinned.depth_bound_outer_lt hsep htf hd hO hy
theorem IsPinned.outer_vertex_bound_lt {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A)) :
    Metric.infDist (Erdos99.toC.symm d.1) (diamPoints A : Set R2d) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) ∧
      Metric.infDist (Erdos99.toC.symm d.2) (diamPoints A : Set R2d) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) := by
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have he := (mem_darts hPC).1 hd
  obtain ⟨h1C, h2C, h12⟩ := (mk_mem_cUnitEdges' (core A) d.1 d.2).1 he
  have hU : s(Erdos99.toC.symm d.1, Erdos99.toC.symm d.2) ∈ unitEdges A := by
    rw [mk_mem_unitEdges]
    refine ⟨hCA h1C, hCA h2C, ?_⟩
    rw [dist_toC_symm, LinearIsometryEquiv.apply_symm_apply]
    exact h12
  have hu1 : (1 : ℝ) ≤ ((unitEdges A).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨_, hU⟩
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ ((unitEdges A).card : ℝ) by positivity)
  have hs0 : 0 < Real.sqrt ((unitEdges A).card : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hlt : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      2 * Real.sqrt ((unitEdges A).card : ℝ) := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hy1 : Erdos99.toC (Erdos99.toC.symm d.1) ∈ segment ℝ d.1 d.2 := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact left_mem_segment ℝ d.1 d.2
  have hy2 : Erdos99.toC (Erdos99.toC.symm d.2) ∈ segment ℝ d.1 d.2 := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact right_mem_segment ℝ d.1 d.2
  exact ⟨(hA.depth_bound_outer hsep htf hd hO hy1).trans_lt hlt,
    (hA.depth_bound_outer hsep htf hd hO hy2).trans_lt hlt⟩
theorem IsNormalForm.outer_vertex_bound_lt {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A)) :
    Metric.infDist (Erdos99.toC.symm d.1) (diamPoints A : Set R2d) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) ∧
      Metric.infDist (Erdos99.toC.symm d.2) (diamPoints A : Set R2d) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) :=
  hA.isPinned.outer_vertex_bound_lt hsep htf hd hO
theorem IsLexMinimalOptimum.outer_vertex_bound_lt {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) {d : ℂ × ℂ} (hd : d ∈ uDarts (core A))
    (hO : uLeft (core A) d = outerFace (core A)) :
    Metric.infDist (Erdos99.toC.symm d.1) (diamPoints A : Set R2d) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) ∧
      Metric.infDist (Erdos99.toC.symm d.2) (diamPoints A : Set R2d) <
        2 * Real.sqrt ((unitEdges A).card : ℝ) :=
  h.isPinned.outer_vertex_bound_lt h.isMinimalOptimum.isOptimal.sep
    h.isMinimalOptimum.triangleFree hd hO
end Erdos99Lean
end

section -- Erdos99Lean.PocketEdges
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def IsEdgeT (A : Finset R2d) (v w : R2d) : Prop :=
  v ∈ diamPoints A ∧ w ∈ diamPoints A ∧ v ≠ w ∧
    ∀ y ∈ diamPoints A, 0 ≤ Erdos99.det2 (w - v) (y - v)
def PocketSidesUnit (A : Finset R2d) (v w : R2d) : Prop :=
  ∀ e ∈ EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w),
    e ≠ s(Erdos99.toC v, Erdos99.toC w) →
      ∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)
theorem IsNormalForm.isCcwHullSide_core_iff_edgeT {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (v w : R2d) :
    Erdos99.IsCcwHullSide (core A) v w ↔ IsEdgeT A v w :=
  hA.isCcwHullSide_core_iff hTC v w
theorem IsLexMinimalOptimum.isCcwHullSide_core_iff_edgeT {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) (v w : R2d) :
    Erdos99.IsCcwHullSide (core A) v w ↔ IsEdgeT A v w :=
  h.isNormalForm.isCcwHullSide_core_iff_edgeT (diamPoints_subset_core n A h) v w
theorem IsNormalForm.edgeT_not_mem_openSegment {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) {v w : R2d} (hs : IsEdgeT A v w) {p : R2d} (hp : p ∈ core A) :
    p ∉ openSegment ℝ v w :=
  hA.not_mem_openSegment_hullSide ((hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs) hp
theorem IsNormalForm.pocket_spec_T {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    pocket A v w ∈ primeFaces A ∧ Bornology.IsBounded (pocket A v w) ∧
    pocket A v w ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∧
    pocket A v w ⊆ outerFace (core A) ∧
    (∀ p ∈ core A, Erdos99.toC p ∉ pocket A v w) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ pocket A v w) ∧
    ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
      (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S ∧
      ∀ e ∈ Erdos99.cSides S,
        (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
          ∃ v' w', IsEdgeT A v' w' ∧ e = s(Erdos99.toC v', Erdos99.toC w') := by
  have hiff := hA.isCcwHullSide_core_iff_edgeT hTC
  obtain ⟨h1, h2, h3, h4, h5, h6, S, hS, hext, hFS, hbd, hside, hsides⟩ :=
    hA.pocket_spec hsep ((hiff v w).2 hs) hlong
  refine ⟨h1, h2, h3, h4, h5, h6, S, hS, hext, hFS, hbd, hside, fun e he => ?_⟩
  rcases hsides e he with hu | ⟨v', w', hs', he'⟩
  · exact Or.inl hu
  · exact Or.inr ⟨v', w', (hiff v' w').1 hs', he'⟩
theorem IsLexMinimalOptimum.pocket_spec_T {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    pocket A v w ∈ primeFaces A ∧ Bornology.IsBounded (pocket A v w) ∧
    pocket A v w ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∧
    pocket A v w ⊆ outerFace (core A) ∧
    (∀ p ∈ core A, Erdos99.toC p ∉ pocket A v w) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ pocket A v w) ∧
    ∃ S : Finset ℂ, S ⊆ Erdos99.cVerts (core A) ∧
      (∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ))) ∧
      pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S ∧
      ∀ e ∈ Erdos99.cSides S,
        (∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∨
          ∃ v' w', IsEdgeT A v' w' ∧ e = s(Erdos99.toC v', Erdos99.toC w') :=
  h.isNormalForm.pocket_spec_T (diamPoints_subset_core n A h) h.1.1.2.1.1 hs hlong
theorem pocketSidesUnit_iff {A : Finset R2d} {v w : R2d} {S : Finset ℂ}
    (hbd : EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S) :
    PocketSidesUnit A v w ↔ ∀ e ∈ Erdos99.cSides S, e ≠ s(Erdos99.toC v, Erdos99.toC w) →
      ∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b) := by
  unfold PocketSidesUnit
  rw [hbd]
end Erdos99Lean
end

section -- E99Hoop.Slim.S03.CornerW
namespace E99Hoop.Slim.S03
open E99Hoop.PairCert
noncomputable section
theorem divmod_aux (a r n : ℕ) (hr : r < n) : (a * n + r) / n = a ∧ (a * n + r) % n = r := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.mul_comm a n, Nat.mul_add_div hn, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_comm a n, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
theorem rot_idx (n j t0 rot s : ℕ) (ht : t0 < n) (hr : rot < n) :
    ((j + (t0 + n - rot) % n) % n + (s + n - t0) % n) % n = ((j + n - rot) % n + s) % n := by
  have a1 : (j + (t0 + n - rot) % n) % n ≡ j + (t0 + n - rot) [MOD n] := (Nat.mod_modEq _ _).trans ((Nat.ModEq.refl j).add (Nat.mod_modEq _ _))
  have a2 : (j + (t0 + n - rot) % n) % n + (s + n - t0) % n ≡ j + (t0 + n - rot) + (s + n - t0) [MOD n] := a1.add (Nat.mod_modEq _ _)
  have b1 : (j + n - rot) % n + s ≡ j + n - rot + s [MOD n] := (Nat.mod_modEq _ _).add (Nat.ModEq.refl s)
  have e : j + (t0 + n - rot) + (s + n - t0) = (j + n - rot + s) + n := by omega
  have c : (j + n - rot + s) + n ≡ j + n - rot + s [MOD n] := by
    unfold Nat.ModEq
    exact Nat.add_mod_right _ _
  rw [e] at a2
  have d := (a2.trans c).trans b1.symm
  unfold Nat.ModEq at d
  exact d
theorem part_abs (im : Bool) (z : ℤ × ℤ) : |part im z| ≤ |z.1| + |z.2| := by
  cases im
  · have e : part false z = z.1 := by simp [part]
    rw [e]
    linarith [abs_nonneg z.2]
  · have e : part true z = z.2 := by simp [part]
    rw [e]
    linarith [abs_nonneg z.1]
theorem part_gint (P : Par) (td : Dig) (C : Corner) (im : Bool) (p i j : ℕ) :
    part im (Gint P td C p i j) = (ndSum P (fun r j => part im (td r p i j)) C.pos j - ndSum P (fun r j => part im (td r p i j)) C.neg j + 2 ^ (P.sw - 1)) / 2 ^ P.sw := by
  cases im
  · rfl
  · rfl
def hh (P : Par) (groups : List (List PairCert.Wave)) (td : Dig) (D r j : ℕ) : ℤ :=
  part (decide (kwOf groups ≤ D / P.n)) (td r (waveAt2 groups (D / P.n % kwOf groups)).1 (waveAt2 groups (D / P.n % kwOf groups)).2 j)
theorem hh_div (P : Par) (groups : List (List PairCert.Wave)) (td : Dig) {E D : ℕ} (h : E / P.n = D / P.n) : hh P groups td E = hh P groups td D := by
  funext r j
  unfold hh
  rw [h]
theorem hh_bd (h0 : SlotStmt) {P : Par} {groups : List (List PairCert.Wave)} {td : Dig} (hg : groups.length = 5) (hB : CircBd P groups td) {D : ℕ}
    (hD : D < 2 * kwOf groups * P.n) : ∀ r < P.mm, ∀ j < P.n, 2 * |hh P groups td D r j| ≤ 2 ^ P.sm := by
  intro r hr j hj
  have hk : 0 < kwOf groups := by
    rcases Nat.eq_zero_or_pos (kwOf groups) with h | h
    · rw [h] at hD
      simp at hD
    · exact h
  obtain ⟨-, hs, -⟩ := h0 groups
  obtain ⟨s1, s2, -⟩ := hs (D / P.n % kwOf groups) (Nat.mod_lt _ hk)
  rw [hg] at s1
  have b := td_bd hB s1 s2 r hr j hj
  have a := part_abs (decide (kwOf groups ≤ D / P.n)) (td r (waveAt2 groups (D / P.n % kwOf groups)).1 (waveAt2 groups (D / P.n % kwOf groups)).2 j)
  unfold hh
  linarith
theorem tab_bd (h0 : SlotStmt) {P : Par} (hG : P.Good) {groups : List (List PairCert.Wave)} {td : Dig} (hg : groups.length = 5) (hB : CircBd P groups td) {D : ℕ}
    (hD : D < 2 * kwOf groups * P.n) {r j : ℕ} (hr : r < P.mm) (hj : j < P.n) :
    0 ≤ hh P groups td D r j + 2 ^ P.sm ∧ 2 * (hh P groups td D r j + 2 ^ P.sm) ≤ 3 * 2 ^ P.sm ∧ hh P groups td D r j + 2 ^ P.sm < 2 ^ P.F := by
  have b := hh_bd h0 hg hB hD r hr j hj
  have u1 := le_abs_self (hh P groups td D r j)
  have u2 := neg_abs_le (hh P groups td D r j)
  have hp : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hF2 : (2 : ℤ) ^ P.sm * 2 ≤ 2 ^ P.F := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by have := hG.smsw; omega)
  refine ⟨by linarith, by linarith, by linarith⟩
theorem d2_eq (P : Par) (kw : ℕ) : (conW P kw).d2 = rep P.F (2 * kw * P.n) := repS_eq P.F (2 * kw * P.n)
theorem cc_eq (P : Par) (kw : ℕ) : (conW P kw).cc = 2 ^ (P.sm + 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => 2 ^ (P.sm + 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem mG_eq (P : Par) (kw : ℕ) : (conW P kw).mG = (2 ^ (P.sm + 3) - 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => (2 ^ (P.sm + 3) - 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem rowOf_zero (W : ConW) (x : ℕ) : rowOf W (varOf W x) 0 = x := rfl
theorem rowOf_pos (W : ConW) (x : ℕ) : ∀ δ : ℕ, δ ≠ 0 → rowOf W (varOf W x) δ = rotW W x δ
  | 0, h => absurd rfl h
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, _ => rfl
theorem cmpOf_var (W : ConW) (x : ℕ) : ∀ δ : ℕ, cmpOf W (varOf W x) δ = W.cc - rowOf W (varOf W x) δ
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl
theorem tv_nth {P : Par} {groups : List (List PairCert.Wave)} {T : Circ} {td : Dig} (hT : CircHolds P groups T td) {r : ℕ} (hr : r < P.mm) :
    nthL (Var.mk 0 List.nil List.nil) (tvOf P groups T) r = varOf (conW P (kwOf groups)) (wideT (conW P (kwOf groups)) (T.getD r [])) := by
  unfold tvOf
  rw [nthL_eq, mapL_eq, getD_mapX _ T r [] _ (by rw [hT.1]; exact hr)]
theorem row_pack (h2 : RotWStmt) {P : Par} (hG : P.Good) {kw x : ℕ} {f : ℕ → ℤ} (hx : IsPack P.F (2 * kw * P.n) x f)
    (hb : ∀ D < 2 * kw * P.n, 0 ≤ f D ∧ f D < 2 ^ P.F) {δ : ℕ} (hδ : δ ≤ P.n) :
    IsPack P.F (2 * kw * P.n) (rowOf (conW P kw) (varOf (conW P kw) x) δ) (fun D => f (D / P.n * P.n + (D % P.n + δ) % P.n)) := by
  rcases Nat.eq_zero_or_pos δ with h | h
  · subst h
    rw [rowOf_zero]
    refine hx.congr fun D _ => ?_
    rw [Nat.add_zero, Nat.mod_mod, Nat.div_add_mod']
  · rw [rowOf_pos _ _ _ (by omega)]
    exact h2 P kw x δ f hG hx hb hδ
theorem tab_pack (h1 : WideTStmt) {P : Par} (hG : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig}
    (hT : CircHolds P groups T td) {r : ℕ} (hr : r < P.mm) :
    IsPack P.F (2 * kwOf groups * P.n) (wideT (conW P (kwOf groups)) (T.getD r [])) (fun D => hh P groups td D r (D % P.n) + 2 ^ P.sm) :=
  (h1 P groups T td hG hg hT r hr).congr fun _ _ => rfl
theorem node_packs (h0 : SlotStmt) (h1 : WideTStmt) (h2 : RotWStmt) {P : Par} (hG : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ}
    {td : Dig} (hT : CircHolds P groups T td) (hB : CircBd P groups td) {r : ℕ} (hr : r < P.mm) {δ : ℕ} (hδ : δ ≤ P.n) :
    IsPack P.F (2 * kwOf groups * P.n) (rowOf (conW P (kwOf groups)) (nthL (Var.mk 0 List.nil List.nil) (tvOf P groups T) r) δ)
        (fun D => hh P groups td D r ((D % P.n + δ) % P.n) + 2 ^ P.sm) ∧
      IsPack P.F (2 * kwOf groups * P.n) (cmpOf (conW P (kwOf groups)) (nthL (Var.mk 0 List.nil List.nil) (tvOf P groups T) r) δ)
        (fun D => 2 ^ P.sm - hh P groups td D r ((D % P.n + δ) % P.n)) := by
  have hn := hG.n_pos
  have hF := hG.F_pos
  have hx := tab_pack h1 hG hg hT hr
  have hb : ∀ D < 2 * kwOf groups * P.n, 0 ≤ hh P groups td D r (D % P.n) + 2 ^ P.sm ∧ hh P groups td D r (D % P.n) + 2 ^ P.sm < 2 ^ P.F :=
    fun D hD => ⟨(tab_bd h0 hG hg hB hD hr (Nat.mod_lt _ hn)).1, (tab_bd h0 hG hg hB hD hr (Nat.mod_lt _ hn)).2.2⟩
  have hrow := (row_pack h2 hG hx hb hδ).congr (g := fun D => hh P groups td D r ((D % P.n + δ) % P.n) + 2 ^ P.sm) fun D _ => by
    have e := divmod_aux (D / P.n) ((D % P.n + δ) % P.n) P.n (Nat.mod_lt _ hn)
    show hh P groups td (D / P.n * P.n + (D % P.n + δ) % P.n) r ((D / P.n * P.n + (D % P.n + δ) % P.n) % P.n) + 2 ^ P.sm =
      hh P groups td D r ((D % P.n + δ) % P.n) + 2 ^ P.sm
    rw [e.2, hh_div P groups td e.1]
  rw [tv_nth hT hr]
  refine ⟨hrow, ?_⟩
  rw [cmpOf_var, cc_eq]
  have hc := const_pack hF (2 * kwOf groups * P.n) (2 ^ (P.sm + 1))
  have hs := hc.sub hrow fun D hD => by
    have b := (tab_bd h0 hG hg hB hD (j := (D % P.n + δ) % P.n) hr (Nat.mod_lt _ hn)).2.1
    have hp : (0 : ℤ) < 2 ^ P.sm := by positivity
    show hh P groups td D r ((D % P.n + δ) % P.n) + 2 ^ P.sm ≤ ((2 ^ (P.sm + 1) : ℕ) : ℤ)
    push_cast
    rw [pow_succ]
    linarith
  refine hs.congr fun D _ => ?_
  show ((2 ^ (P.sm + 1) : ℕ) : ℤ) - (hh P groups td D r ((D % P.n + δ) % P.n) + 2 ^ P.sm) = 2 ^ P.sm - hh P groups td D r ((D % P.n + δ) % P.n)
  push_cast
  ring
theorem ndSum_append (P : Par) (f : ℕ → ℕ → ℤ) (l m : List Node) (j : ℕ) : ndSum P f (l ++ m) j = ndSum P f l j + ndSum P f m j := by
  unfold ndSum
  rw [List.map_append, List.sum_append]
theorem ndSum_bd {P : Par} (hn : 0 < P.n) {f : ℕ → ℕ → ℤ} {M : ℤ} (hf : ∀ r < P.mm, ∀ j < P.n, 2 * |f r j| ≤ M) (j : ℕ) (l : List Node)
    (hl : ∀ nd ∈ l, NodeOK P nd) : 2 * |ndSum P f l j| ≤ M * ((l.map Node.w).sum : ℕ) := by
  induction l with
  | nil => simp [ndSum]
  | cons nd l ih =>
    have i1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have e : ndSum P f (nd :: l) j = nd.w * f nd.r ((j + nd.s / P.F) % P.n) + ndSum P f l j := by simp [ndSum]
    have b := hf nd.r (hl nd List.mem_cons_self).1 ((j + nd.s / P.F) % P.n) (Nat.mod_lt _ hn)
    have hw : (0 : ℤ) ≤ nd.w := by positivity
    have a := abs_add_le ((nd.w : ℤ) * f nd.r ((j + nd.s / P.F) % P.n)) (ndSum P f l j)
    rw [abs_mul, abs_of_nonneg hw] at a
    have b' := mul_le_mul_of_nonneg_left b hw
    rw [e, List.map_cons, List.sum_cons]
    push_cast at i1 ⊢
    linarith
theorem term_bd {w h M : ℤ} (hw : 0 ≤ w) (hb : 2 * |h| ≤ M) :
    0 ≤ w * (h + M) ∧ 2 * (w * (h + M)) ≤ 3 * (w * M) ∧ 0 ≤ w * (M - h) ∧ 2 * (w * (M - h)) ≤ 3 * (w * M) := by
  have u1 := le_abs_self h
  have u2 := neg_abs_le h
  have u3 := abs_nonneg h
  have a1 : 0 ≤ w * (h + M) := mul_nonneg hw (by linarith)
  have a2 : 0 ≤ w * (3 * M - 2 * (h + M)) := mul_nonneg hw (by linarith)
  have a3 : 0 ≤ w * (M - h) := mul_nonneg hw (by linarith)
  have a4 : 0 ≤ w * (3 * M - 2 * (M - h)) := mul_nonneg hw (by linarith)
  refine ⟨a1, by linarith, a3, by linarith⟩
def sdig (P : Par) (groups : List (List PairCert.Wave)) (td : Dig) (a0 a1 b0 b1 : Node) (D j0 j1 j2 j3 : ℕ) : ℤ :=
  (a0.w : ℤ) * (hh P groups td D a0.r j0 + 2 ^ P.sm) + (a1.w : ℤ) * (hh P groups td D a1.r j1 + 2 ^ P.sm) +
    ((b0.w : ℤ) * (2 ^ P.sm - hh P groups td D b0.r j2) + (b1.w : ℤ) * (2 ^ P.sm - hh P groups td D b1.r j3))
theorem sdig_div (P : Par) (groups : List (List PairCert.Wave)) (td : Dig) (a0 a1 b0 b1 : Node) {E D : ℕ} (h : E / P.n = D / P.n) :
    sdig P groups td a0 a1 b0 b1 E = sdig P groups td a0 a1 b0 b1 D := by
  funext j0 j1 j2 j3
  unfold sdig
  rw [hh_div P groups td h]
theorem sdig_bd {P : Par} {groups : List (List PairCert.Wave)} {td : Dig} {D : ℕ} (hb : ∀ r < P.mm, ∀ j < P.n, 2 * |hh P groups td D r j| ≤ 2 ^ P.sm)
    {a0 a1 b0 b1 : Node} (r0 : a0.r < P.mm) (r1 : a1.r < P.mm) (r2 : b0.r < P.mm) (r3 : b1.r < P.mm) {j0 j1 j2 j3 : ℕ} (hj0 : j0 < P.n) (hj1 : j1 < P.n)
    (hj2 : j2 < P.n) (hj3 : j3 < P.n) :
    0 ≤ sdig P groups td a0 a1 b0 b1 D j0 j1 j2 j3 ∧
      2 * sdig P groups td a0 a1 b0 b1 D j0 j1 j2 j3 ≤ 3 * 2 ^ P.sm * ((a0.w : ℤ) + a1.w + (b0.w + b1.w)) := by
  obtain ⟨p1, p2, -, -⟩ := term_bd (w := (a0.w : ℤ)) (by positivity) (hb a0.r r0 j0 hj0)
  obtain ⟨q1, q2, -, -⟩ := term_bd (w := (a1.w : ℤ)) (by positivity) (hb a1.r r1 j1 hj1)
  obtain ⟨-, -, s1, s2⟩ := term_bd (w := (b0.w : ℤ)) (by positivity) (hb b0.r r2 j2 hj2)
  obtain ⟨-, -, t1, t2⟩ := term_bd (w := (b1.w : ℤ)) (by positivity) (hb b1.r r3 j3 hj3)
  unfold sdig
  constructor <;> linarith
theorem sdig_rot {P : Par} (hn : 0 < P.n) (groups : List (List PairCert.Wave)) (td : Dig) (a0 a1 b0 b1 : Node) (rot D : ℕ) (ht0 : b0.s / P.F < P.n)
    (hrot : rot < P.n) :
    sdig P groups td a0 a1 b0 b1 (D / P.n * P.n + (D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n)
        (((D / P.n * P.n + (D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n) % P.n + (a0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        (((D / P.n * P.n + (D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n) % P.n + (a1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        (((D / P.n * P.n + (D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n) % P.n + (b0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        (((D / P.n * P.n + (D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n) % P.n + (b1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) =
      ndSum P (hh P groups td D) [a0, a1] ((D % P.n + P.n - rot) % P.n) - ndSum P (hh P groups td D) [b0, b1] ((D % P.n + P.n - rot) % P.n) +
        2 ^ P.sm * ((a0.w + a1.w + (b0.w + b1.w) : ℕ) : ℤ) := by
  have e := divmod_aux (D / P.n) ((D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n) P.n (Nat.mod_lt _ hn)
  rw [e.2, sdig_div P groups td a0 a1 b0 b1 e.1, rot_idx P.n (D % P.n) (b0.s / P.F) rot (a0.s / P.F) ht0 hrot,
    rot_idx P.n (D % P.n) (b0.s / P.F) rot (a1.s / P.F) ht0 hrot, rot_idx P.n (D % P.n) (b0.s / P.F) rot (b0.s / P.F) ht0 hrot,
    rot_idx P.n (D % P.n) (b0.s / P.F) rot (b1.s / P.F) ht0 hrot]
  unfold sdig
  simp only [ndSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring
theorem dirOf_eq (W : ConW) (K : Con) (TV : List Var) (rot β : ℕ) (a0 a1 b0 b1 : Node) (hk : interp K β = ([a0, a1], [b0, b1])) :
    dirOf W K TV rot β = Dir.mk (rotW W (a0.w * rowOf W (nthL (Var.mk 0 List.nil List.nil) TV a0.r) ((a0.s / W.F + W.n - b0.s / W.F) % W.n) +
          a1.w * rowOf W (nthL (Var.mk 0 List.nil List.nil) TV a1.r) ((a1.s / W.F + W.n - b0.s / W.F) % W.n) +
          (b0.w * cmpOf W (nthL (Var.mk 0 List.nil List.nil) TV b0.r) ((b0.s / W.F + W.n - b0.s / W.F) % W.n) +
            b1.w * cmpOf W (nthL (Var.mk 0 List.nil List.nil) TV b1.r) ((b1.s / W.F + W.n - b0.s / W.F) % W.n)))
        ((b0.s / W.F + W.n - rot) % W.n)) (a0.w + a1.w + (b0.w + b1.w)) := by
  unfold dirOf
  rw [hk]
  rfl
def DirHolds (P : Par) (N x w : ℕ) (A B : ℕ → ℤ) : Prop :=
  ∃ p q : ℕ, p = 2 ^ P.sw + q ∧ 8 * q ≤ 2 ^ P.sw + 16 ∧ IsPack P.F N x (fun D => A D - B D + 2 ^ P.sm * (w : ℤ)) ∧
    ∀ D < N, 2 * |A D| ≤ 2 ^ P.sm * (p : ℤ) ∧ 2 * |B D| ≤ 2 ^ P.sm * (q : ℤ)
theorem dir_holds (h0 : SlotStmt) (h1 : WideTStmt) (h2 : RotWStmt) {P : Par} (hG : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ}
    {td : Dig} (hT : CircHolds P groups T td) (hB : CircBd P groups td) (β : ℕ) {rot : ℕ} (hrot : rot < P.n) :
    DirHolds P (2 * kwOf groups * P.n) (dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot β).d (dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot β).w
      (fun D => ndSum P (hh P groups td D) (interp P.con β).1 ((D % P.n + P.n - rot) % P.n))
      (fun D => ndSum P (hh P groups td D) (interp P.con β).2 ((D % P.n + P.n - rot) % P.n)) := by
  have hn := hG.n_pos
  have hF := hG.F_pos
  obtain ⟨ok1, ok2, ws, w8⟩ := interp_ok hG β
  obtain ⟨a0, a1, b0, b1, hk⟩ : ∃ a0 a1 b0 b1 : Node, interp P.con β = ([a0, a1], [b0, b1]) := ⟨_, _, _, _, rfl⟩
  have e1 : (interp P.con β).1 = [a0, a1] := congrArg Prod.fst hk
  have e2 : (interp P.con β).2 = [b0, b1] := congrArg Prod.snd hk
  rw [e1] at ok1
  rw [e2] at ok2 w8
  rw [e1, e2] at ws
  rw [e1, e2, dirOf_eq _ _ _ _ _ a0 a1 b0 b1 hk]
  have ha0 : NodeOK P a0 := ok1 a0 (by simp)
  have ha1 : NodeOK P a1 := ok1 a1 (by simp)
  have hb0 : NodeOK P b0 := ok2 b0 (by simp)
  have hb1 : NodeOK P b1 := ok2 b1 (by simp)
  have ht0 : b0.s / P.F < P.n := by
    obtain ⟨-, s, hs, e⟩ := hb0
    rw [e, Nat.mul_div_cancel_left _ hF]
    exact hs
  have ws' := ws
  have w8' := w8
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ws' w8'
  have h16 : 16 ≤ 2 ^ P.sw := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ P.sw := Nat.pow_le_pow_right (by norm_num) (by have := hG.sw_lo; omega)
  have hw4n : 4 * (a0.w + a1.w + (b0.w + b1.w)) ≤ 6 * 2 ^ P.sw := by omega
  have hw4 : 4 * ((a0.w : ℤ) + a1.w + (b0.w + b1.w)) ≤ 6 * 2 ^ P.sw := by exact_mod_cast hw4n
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hS : (0 : ℤ) < 2 ^ P.sw := by positivity
  have hMw := mul_le_mul_of_nonneg_left hw4 hM.le
  have hMS := mul_pos hM hS
  have hFF : (2 : ℤ) ^ P.sm * 2 ^ P.sw * 4 ≤ 2 ^ P.F := by
    calc (2 : ℤ) ^ P.sm * 2 ^ P.sw * 4 = 2 ^ (P.sm + P.sw + 2) := by rw [pow_add, pow_add]; norm_num
      _ ≤ 2 ^ P.F := pow_le_pow_right₀ (by norm_num) (by have := hG.smsw; omega)
  have R0 := (node_packs h0 h1 h2 hG hg hT hB ha0.1 (δ := (a0.s / P.F + P.n - b0.s / P.F) % P.n) (Nat.mod_lt _ hn).le).1
  have R1 := (node_packs h0 h1 h2 hG hg hT hB ha1.1 (δ := (a1.s / P.F + P.n - b0.s / P.F) % P.n) (Nat.mod_lt _ hn).le).1
  have C0 := (node_packs h0 h1 h2 hG hg hT hB hb0.1 (δ := (b0.s / P.F + P.n - b0.s / P.F) % P.n) (Nat.mod_lt _ hn).le).2
  have C1 := (node_packs h0 h1 h2 hG hg hT hB hb1.1 (δ := (b1.s / P.F + P.n - b0.s / P.F) % P.n) (Nat.mod_lt _ hn).le).2
  have hS4 := (((R0.smul a0.w).add (R1.smul a1.w)).add ((C0.smul b0.w).add (C1.smul b1.w))).congr
    (g := fun D => sdig P groups td a0 a1 b0 b1 D ((D % P.n + (a0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
      ((D % P.n + (a1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) ((D % P.n + (b0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
      ((D % P.n + (b1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)) (fun _ _ => rfl)
  have hSb : ∀ D < 2 * kwOf groups * P.n, 0 ≤ sdig P groups td a0 a1 b0 b1 D ((D % P.n + (a0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        ((D % P.n + (a1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) ((D % P.n + (b0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        ((D % P.n + (b1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) ∧
      sdig P groups td a0 a1 b0 b1 D ((D % P.n + (a0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        ((D % P.n + (a1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) ((D % P.n + (b0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        ((D % P.n + (b1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) < 2 ^ P.F := by
    intro D hD
    obtain ⟨z1, z2⟩ := sdig_bd (hh_bd h0 hg hB hD) (a0 := a0) (a1 := a1) (b0 := b0) (b1 := b1) ha0.1 ha1.1 hb0.1 hb1.1
      (Nat.mod_lt (D % P.n + (a0.s / P.F + P.n - b0.s / P.F) % P.n) hn) (Nat.mod_lt (D % P.n + (a1.s / P.F + P.n - b0.s / P.F) % P.n) hn)
      (Nat.mod_lt (D % P.n + (b0.s / P.F + P.n - b0.s / P.F) % P.n) hn) (Nat.mod_lt (D % P.n + (b1.s / P.F + P.n - b0.s / P.F) % P.n) hn)
    refine ⟨z1, ?_⟩
    linarith
  have hR := h2 P (kwOf groups) _ ((b0.s / P.F + P.n - rot) % P.n) _ hG hS4 hSb (Nat.mod_lt _ hn).le
  unfold DirHolds
  refine ⟨([a0, a1].map Node.w).sum, ([b0, b1].map Node.w).sum, ws, w8, ?_, ?_⟩
  · refine hR.congr fun D _ => ?_
    exact sdig_rot hn groups td a0 a1 b0 b1 rot D ht0 hrot
  · intro D hD
    exact ⟨ndSum_bd hn (hh_bd h0 hg hB hD) _ _ ok1, ndSum_bd hn (hh_bd h0 hg hB hD) _ _ ok2⟩
theorem corner_core {P : Par} (hG : P.Good) {N xa xb xc xd va vb vc vd : ℕ} {Ai Ao Bi Bo Ci Co Di Do : ℕ → ℤ}
    (ha : DirHolds P N xa va Ai Ao) (hb : DirHolds P N xb vb Bi Bo) (hc : DirHolds P N xc vc Ci Co) (hd : DirHolds P N xd vd Di Do) :
    IsPack P.F N (((xa + xb + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) + 2 ^ P.sm * (vc + vd)) * rep P.F N -
        (xc + xd + 2 ^ P.sm * (va + vb) * rep P.F N)) >>> P.sw) &&& ((2 ^ (P.sm + 3) - 1) * rep P.F N))
      (fun D => (Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + 2 ^ (P.sw - 1)) / 2 ^ P.sw + 3 * 2 ^ P.sm) := by
  have hF := hG.F_pos
  unfold DirHolds at ha hb hc hd
  obtain ⟨pa, qa, fa, ga, ka, ba⟩ := ha
  obtain ⟨pb, qb, fb, gb, kb, bb⟩ := hb
  obtain ⟨pc, qc, fc, gc, kc, bc⟩ := hc
  obtain ⟨pd, qd, fd, gd, kd, bd⟩ := hd
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hM1 : (1 : ℤ) ≤ 2 ^ P.sm := hM
  have hS' : (0 : ℤ) < 2 ^ (P.sw - 1) := by positivity
  have eS : (2 : ℤ) ^ P.sw = 2 * 2 ^ (P.sw - 1) := pow_pred (by have := hG.sw_lo; omega)
  have hS16 : (16 : ℤ) ≤ 2 ^ (P.sw - 1) := by
    calc (16 : ℤ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (P.sw - 1) := pow_le_pow_right₀ (by norm_num) (by have := hG.sw_lo; omega)
  have hFF : (2 : ℤ) ^ (P.sw + (P.sm + 3)) ≤ 2 ^ P.F := pow_le_pow_right₀ (by norm_num) (by have := hG.smsw; omega)
  have hbig : (2 : ℤ) ^ (P.sw + (P.sm + 3)) = 2 ^ P.sm * 2 ^ (P.sw - 1) * 16 := by
    rw [pow_add, pow_add, eS]
    ring
  have eMS : (2 : ℤ) ^ P.sm * 2 ^ P.sw = 2 * (2 ^ P.sm * 2 ^ (P.sw - 1)) := by
    rw [eS]
    ring
  have hMS0 : (0 : ℤ) < 2 ^ P.sm * 2 ^ (P.sw - 1) := mul_pos hM hS'
  have hMS1 : (2 : ℤ) ^ (P.sw - 1) ≤ 2 ^ P.sm * 2 ^ (P.sw - 1) := le_mul_of_one_le_left hS'.le hM1
  have fa' : (pa : ℤ) = 2 * 2 ^ (P.sw - 1) + qa := by rw [← eS]; exact_mod_cast fa
  have fb' : (pb : ℤ) = 2 * 2 ^ (P.sw - 1) + qb := by rw [← eS]; exact_mod_cast fb
  have fc' : (pc : ℤ) = 2 * 2 ^ (P.sw - 1) + qc := by rw [← eS]; exact_mod_cast fc
  have fd' : (pd : ℤ) = 2 * 2 ^ (P.sw - 1) + qd := by rw [← eS]; exact_mod_cast fd
  have ga' : 8 * (qa : ℤ) ≤ 2 * 2 ^ (P.sw - 1) + 16 := by rw [← eS]; exact_mod_cast ga
  have gb' : 8 * (qb : ℤ) ≤ 2 * 2 ^ (P.sw - 1) + 16 := by rw [← eS]; exact_mod_cast gb
  have gc' : 8 * (qc : ℤ) ≤ 2 * 2 ^ (P.sw - 1) + 16 := by rw [← eS]; exact_mod_cast gc
  have gd' : 8 * (qd : ℤ) ≤ 2 * 2 ^ (P.sw - 1) + 16 := by rw [← eS]; exact_mod_cast gd
  have hW : (pa : ℤ) + qa + pb + qb + pc + qc + pd + qd ≤ 11 * 2 ^ (P.sw - 1) := by linarith
  have hMW := mul_le_mul_of_nonneg_left hW hM.le
  have key : ∀ D < N, -(6 * (2 ^ P.sm * 2 ^ (P.sw - 1))) ≤ Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) ∧
      Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) ≤ 6 * (2 ^ P.sm * 2 ^ (P.sw - 1)) := by
    intro D hD
    obtain ⟨a1, a2⟩ := ba D hD
    obtain ⟨b1, b2⟩ := bb D hD
    obtain ⟨c1, c2⟩ := bc D hD
    obtain ⟨d1, d2⟩ := bd D hD
    have u1 : Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) ≤
        |Ai D| + |Bi D| + |Co D| + |Do D| + |Ao D| + |Bo D| + |Ci D| + |Di D| := by
      linarith [le_abs_self (Ai D), le_abs_self (Bi D), le_abs_self (Co D), le_abs_self (Do D), neg_abs_le (Ao D), neg_abs_le (Bo D), neg_abs_le (Ci D),
        neg_abs_le (Di D)]
    have u2 : -(|Ai D| + |Bi D| + |Co D| + |Do D| + |Ao D| + |Bo D| + |Ci D| + |Di D|) ≤
        Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) := by
      linarith [neg_abs_le (Ai D), neg_abs_le (Bi D), neg_abs_le (Co D), neg_abs_le (Do D), le_abs_self (Ao D), le_abs_self (Bo D), le_abs_self (Ci D),
        le_abs_self (Di D)]
    have u3 : 2 * (|Ai D| + |Bi D| + |Co D| + |Do D| + |Ao D| + |Bo D| + |Ci D| + |Di D|) ≤ 11 * (2 ^ P.sm * 2 ^ (P.sw - 1)) := by linarith
    constructor <;> linarith
  have hk1 := const_pack hF N (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) + 2 ^ P.sm * (vc + vd))
  have hk2 := const_pack hF N (2 ^ P.sm * (va + vb))
  have hsub := ((ka.add kb).add hk1).sub ((kc.add kd).add hk2) (fun D hD => by
    obtain ⟨l1, l2⟩ := key D hD
    show Ci D - Co D + 2 ^ P.sm * (vc : ℤ) + (Di D - Do D + 2 ^ P.sm * (vd : ℤ)) + ((2 ^ P.sm * (va + vb) : ℕ) : ℤ) ≤
      Ai D - Ao D + 2 ^ P.sm * (va : ℤ) + (Bi D - Bo D + 2 ^ P.sm * (vb : ℤ)) + ((3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) + 2 ^ P.sm * (vc + vd) : ℕ) : ℤ)
    push_cast
    linarith)
  have hnum := hsub.congr (g := fun D => Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)))
    (fun D _ => by
      show Ai D - Ao D + 2 ^ P.sm * (va : ℤ) + (Bi D - Bo D + 2 ^ P.sm * (vb : ℤ)) + ((3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) + 2 ^ P.sm * (vc + vd) : ℕ) : ℤ) -
        (Ci D - Co D + 2 ^ P.sm * (vc : ℤ) + (Di D - Do D + 2 ^ P.sm * (vd : ℤ)) + ((2 ^ P.sm * (va + vb) : ℕ) : ℤ)) =
        Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1))
      push_cast
      ring)
  have up : ∀ D < N, Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)) <
      2 ^ (P.sw + (P.sm + 3)) := by
    intro D hD
    obtain ⟨l1, l2⟩ := key D hD
    rw [hbig]
    linarith
  have hm := hnum.mask hF (s := P.sw) (m := P.sm + 3)
    (fun D hD => by
      obtain ⟨l1, l2⟩ := key D hD
      show 0 ≤ Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1))
      linarith)
    (fun D hD => lt_of_lt_of_le (up D hD) hFF)
    (by have := hG.smsw; omega)
    (fun D hD => up D hD)
  refine hm.congr fun D _ => ?_
  show (Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1))) / 2 ^ P.sw =
    (Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + 2 ^ (P.sw - 1)) / 2 ^ P.sw + 3 * 2 ^ P.sm
  have e : Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)) =
      Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + 2 ^ (P.sw - 1) + 3 * 2 ^ P.sm * 2 ^ P.sw := by ring
  have hne : (2 : ℤ) ^ P.sw ≠ 0 := by positivity
  rw [e, Int.add_mul_ediv_right _ _ hne]
def lOf (K : Con) (c : CornerA) : ℕ := Nat.shiftLeft (Nat.add (Nat.add c.pos c.Al) 3145728) K.ff
def rOf (K : Con) (c : CornerA) : ℕ := Nat.shiftLeft (Nat.sub (Nat.add c.pos 9437184) c.Ac) K.ff
theorem cornerW_eq (W : ConW) (K : Con) (TV : List Var) (c : CornerA) :
    cornerW W K TV c = (((dirOf W K TV (c.pos / K.st) (lOf K c + c.Bl)).d + (dirOf W K TV (c.pos / K.st) (lOf K c - c.Bl)).d +
        (W.kg + W.bm * ((dirOf W K TV (c.pos / K.st) (rOf K c + c.Bc)).w + (dirOf W K TV (c.pos / K.st) (rOf K c - c.Bc)).w)) * W.d2 -
        ((dirOf W K TV (c.pos / K.st) (rOf K c + c.Bc)).d + (dirOf W K TV (c.pos / K.st) (rOf K c - c.Bc)).d +
          W.bm * ((dirOf W K TV (c.pos / K.st) (lOf K c + c.Bl)).w + (dirOf W K TV (c.pos / K.st) (lOf K c - c.Bl)).w) * W.d2)) >>> K.sw) &&& W.mG := rfl
theorem ndSum_cpos (P : Par) (f : ℕ → ℕ → ℤ) (K : Con) (c : CornerA) (j : ℕ) :
    ndSum P f (cornerOf K c.pos c.Al c.Bl c.Ac c.Bc c.e).pos j = ndSum P f (interp K (lOf K c + c.Bl)).1 j + (ndSum P f (interp K (lOf K c - c.Bl)).1 j +
      (ndSum P f (interp K (rOf K c + c.Bc)).2 j + ndSum P f (interp K (rOf K c - c.Bc)).2 j)) := by
  show ndSum P f (appL (interp K (lOf K c + c.Bl)).1 (appL (interp K (lOf K c - c.Bl)).1 (appL (interp K (rOf K c + c.Bc)).2 (interp K (rOf K c - c.Bc)).2))) j = _
  rw [appL_eq, appL_eq, appL_eq, ndSum_append, ndSum_append, ndSum_append]
theorem ndSum_cneg (P : Par) (f : ℕ → ℕ → ℤ) (K : Con) (c : CornerA) (j : ℕ) :
    ndSum P f (cornerOf K c.pos c.Al c.Bl c.Ac c.Bc c.e).neg j = ndSum P f (interp K (lOf K c + c.Bl)).2 j + (ndSum P f (interp K (lOf K c - c.Bl)).2 j +
      (ndSum P f (interp K (rOf K c + c.Bc)).1 j + ndSum P f (interp K (rOf K c - c.Bc)).1 j)) := by
  show ndSum P f (appL (interp K (lOf K c + c.Bl)).2 (appL (interp K (lOf K c - c.Bl)).2 (appL (interp K (rOf K c + c.Bc)).1 (interp K (rOf K c - c.Bc)).1))) j = _
  rw [appL_eq, appL_eq, appL_eq, ndSum_append, ndSum_append, ndSum_append]
theorem target_digit (P : Par) (groups : List (List PairCert.Wave)) (td : Dig) (C : Corner) (rot D : ℕ) :
    wd groups P.n (fun im p i j => part im (Gint P td C p i ((j + P.n - rot) % P.n)) + 3 * 2 ^ P.sm) D =
      (ndSum P (hh P groups td D) C.pos ((D % P.n + P.n - rot) % P.n) - ndSum P (hh P groups td D) C.neg ((D % P.n + P.n - rot) % P.n) + 2 ^ (P.sw - 1)) / 2 ^ P.sw +
        3 * 2 ^ P.sm :=
  congrArg (fun z : ℤ => z + 3 * 2 ^ P.sm)
    (part_gint P td C (decide (kwOf groups ≤ D / P.n)) (waveAt2 groups (D / P.n % kwOf groups)).1 (waveAt2 groups (D / P.n % kwOf groups)).2 ((D % P.n + P.n - rot) % P.n))
theorem cornerWStmt (h0 : SlotStmt) (h1 : WideTStmt) (h2 : RotWStmt) : CornerWStmt := by
  intro P groups T td c hG hg _ hT hB hpos
  have hrot : c.pos / P.st < P.n := by
    apply Nat.div_lt_of_lt_mul
    rw [hG.st_eq]
    exact hpos
  have da := dir_holds h0 h1 h2 hG hg hT hB (lOf P.con c + c.Bl) hrot
  have db := dir_holds h0 h1 h2 hG hg hT hB (lOf P.con c - c.Bl) hrot
  have dc := dir_holds h0 h1 h2 hG hg hT hB (rOf P.con c + c.Bc) hrot
  have dd := dir_holds h0 h1 h2 hG hg hT hB (rOf P.con c - c.Bc) hrot
  have key := corner_core hG da db dc dd
  rw [cornerW_eq, mG_eq, d2_eq]
  refine key.congr ?_
  intro D _
  rw [target_digit P groups td _ (c.pos / P.st) D, ndSum_cpos, ndSum_cneg]
end
end E99Hoop.Slim.S03
end

section -- E99Hoop.Slim.S03.MulW
namespace E99Hoop.Slim.S03
open E99Hoop.PairCert
namespace MulW
theorem two_le_pow {F : ℕ} (hF : 0 < F) : 2 ≤ 2 ^ F := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) hF
theorem natsum_and {F : ℕ} (hF : 0 < F) (N : ℕ) (d e : ℕ → ℕ) (hd : ∀ i < N, d i < 2 ^ F) (he : ∀ i < N, e i < 2 ^ F) :
    (∑ i ∈ Finset.range N, d i * 2 ^ (F * i)) &&& (∑ i ∈ Finset.range N, e i * 2 ^ (F * i)) = ∑ i ∈ Finset.range N, (d i &&& e i) * 2 ^ (F * i) := by
  have hand : ∀ i < N, d i &&& e i < 2 ^ F := fun i hi => lt_of_le_of_lt Nat.and_le_left (hd i hi)
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, natsum_bit hF d N hd, natsum_bit hF e N he, natsum_bit hF (fun i => d i &&& e i) N hand]
  by_cases h : b / F < N <;> simp [h, Nat.testBit_and]
theorem natsum_bitpick {F : ℕ} (hF : 0 < F) (N : ℕ) (d : ℕ → ℕ) (hd : ∀ i < N, d i < 2 ^ F) (b : ℕ) (hb : b < F) :
    ((∑ i ∈ Finset.range N, d i * 2 ^ (F * i)) >>> b) &&& rep F N = ∑ i ∈ Finset.range N, (d i / 2 ^ b % 2) * 2 ^ (F * i) := by
  have h2F := two_le_pow hF
  have hr : rep F N = ∑ i ∈ Finset.range N, (fun _ : ℕ => 1) i * 2 ^ (F * i) :=
    (rep_pack hF N).unique ((natsum_pack F N fun _ => 1).congr fun i _ => by norm_num)
  have h1 : ∀ i < N, (fun _ : ℕ => 1) i < 2 ^ F := fun i _ => by show 1 < 2 ^ F; omega
  have hbit : ∀ i < N, d i / 2 ^ b % 2 < 2 ^ F := fun i _ => lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) h2F
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_shiftRight, natsum_bit hF d N hd, hr, natsum_bit hF (fun _ : ℕ => 1) N h1, natsum_bit hF (fun i => d i / 2 ^ b % 2) N hbit]
  have h4 := Nat.div_add_mod t F
  by_cases hr0 : t % F = 0
  · have e0 : b + t = F * (t / F) + b := by omega
    have e1 : (b + t) / F = t / F := by rw [e0, Nat.mul_add_div hF, Nat.div_eq_of_lt hb, add_zero]
    have e2 : (b + t) % F = b := by rw [e0, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have e3 : (d (t / F) / 2 ^ b % 2).testBit 0 = (d (t / F)).testBit b := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Nat.mod_mod]
    rw [e1, e2, hr0, e3]
    by_cases h : t / F < N <;> simp [h]
  · have hle : 2 ≤ 2 ^ (t % F) := two_le_pow (by omega)
    have e3 : (d (t / F) / 2 ^ b % 2).testBit (t % F) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hle)
    have e4 : (1 : ℕ).testBit (t % F) = false := Nat.testBit_lt_two_pow (by omega)
    rw [e3, e4]
    simp
theorem and_bitmask {F a c : ℕ} (ha : a < 2 ^ F) (hc : c < 2) : a &&& ((2 ^ F - 1) * c) = a * c := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · simp
  · rw [mul_one, mul_one, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
theorem maskOf_eq (P : Par) (kw y b : ℕ) : maskOf (conW P kw) y b = (2 ^ P.F - 1) * ((y >>> b) &&& rep P.F (2 * kw * P.n)) := by
  show (2 ^ P.F - 1) * ((y >>> b) &&& repS P.F (2 * kw * P.n)) = _
  rw [repS_eq]
theorem and_mask_sum (P : Par) (hF : 0 < P.F) (kw : ℕ) (a d : ℕ → ℕ) (ha : ∀ i < 2 * kw * P.n, a i < 2 ^ P.F) (hd : ∀ i < 2 * kw * P.n, d i < 2 ^ P.F)
    (b : ℕ) (hb : b < P.F) :
    (∑ i ∈ Finset.range (2 * kw * P.n), a i * 2 ^ (P.F * i)) &&& maskOf (conW P kw) (∑ i ∈ Finset.range (2 * kw * P.n), d i * 2 ^ (P.F * i)) b =
      ∑ i ∈ Finset.range (2 * kw * P.n), a i * (d i / 2 ^ b % 2) * 2 ^ (P.F * i) := by
  have hm : maskOf (conW P kw) (∑ i ∈ Finset.range (2 * kw * P.n), d i * 2 ^ (P.F * i)) b =
      ∑ i ∈ Finset.range (2 * kw * P.n), ((2 ^ P.F - 1) * (d i / 2 ^ b % 2)) * 2 ^ (P.F * i) := by
    rw [maskOf_eq, natsum_bitpick hF (2 * kw * P.n) d hd b hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmask : ∀ i < 2 * kw * P.n, (2 ^ P.F - 1) * (d i / 2 ^ b % 2) < 2 ^ P.F := fun i _ => by
    have h1 : d i / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have h2 : 0 < 2 ^ P.F := by positivity
    calc (2 ^ P.F - 1) * (d i / 2 ^ b % 2) ≤ (2 ^ P.F - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ P.F := by omega
  rw [hm, natsum_and hF (2 * kw * P.n) a (fun i => (2 ^ P.F - 1) * (d i / 2 ^ b % 2)) ha hmask]
  refine Finset.sum_congr rfl fun i hi => ?_
  show (a i &&& ((2 ^ P.F - 1) * (d i / 2 ^ b % 2))) * 2 ^ (P.F * i) = _
  rw [and_bitmask (F := P.F) (a := a i) (c := d i / 2 ^ b % 2) (ha i (Finset.mem_range.1 hi)) (Nat.mod_lt _ (by norm_num))]
theorem bitsum (m v : ℕ) : ∑ b ∈ Finset.range m, 2 ^ b * (v / 2 ^ b % 2) = v % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul]
theorem mul_bits (m a v : ℕ) (hv : v < 2 ^ m) : ∑ b ∈ Finset.range m, 2 ^ b * (a * (v / 2 ^ b % 2)) = a * v := by
  have h := bitsum m v
  rw [Nat.mod_eq_of_lt hv] at h
  calc ∑ b ∈ Finset.range m, 2 ^ b * (a * (v / 2 ^ b % 2)) = a * ∑ b ∈ Finset.range m, 2 ^ b * (v / 2 ^ b % 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = a * v := by rw [h]
def mulA (x x' : ℕ) (ms : List Pr) (acc : ℕ) : ℕ :=
  @List.rec Pr (fun _ => ℕ → ℕ) (fun acc => acc) (fun m _ ih acc => ih (Nat.add (Nat.add (Nat.add acc acc) (Nat.land x m.re)) (Nat.land x' m.im))) ms acc
theorem mulW_eq (x x' : ℕ) (ms : List Pr) : mulW x x' ms = mulA x x' ms 0 := rfl
theorem mulA_cons (x x' : ℕ) (m : Pr) (ms : List Pr) (acc : ℕ) : mulA x x' (m :: ms) acc = mulA x x' ms (acc + acc + (x &&& m.re) + (x' &&& m.im)) := rfl
theorem mulA_down (x x' : ℕ) (f : ℕ → Pr) (j acc : ℕ) :
    mulA x x' (mapL f (downL j)) acc = acc * 2 ^ j + ∑ b ∈ Finset.range j, 2 ^ b * ((x &&& (f b).re) + (x' &&& (f b).im)) := by
  induction j generalizing acc with
  | zero =>
    show acc = _
    simp
  | succ j ih =>
    have e : mapL f (downL (j + 1)) = f j :: mapL f (downL j) := rfl
    rw [e, mulA_cons, ih, Finset.sum_range_succ, pow_succ]
    ring
theorem flatL_eq {α : Type} (l : List (List α)) : flatL l = l.flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show appL a (flatL l) = a ++ l.flatten
    rw [appL_eq, ih]
theorem getD_mapW {α β : Type} (f : α → β) (d : α) (d' : β) : ∀ (l : List α) (i : ℕ), i < l.length → (l.map f).getD i d' = f (l.getD i d)
  | [], i, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => by
    show (l.map f).getD i d' = f (l.getD i d)
    exact getD_mapW f d d' l i (by simpa using h)
theorem map_takeW {α β : Type} (f : α → β) : ∀ (l : List α) (i : ℕ), (l.take i).map f = (l.map f).take i
  | _, 0 => by simp
  | [], _ + 1 => rfl
  | a :: l, i + 1 => by
    show f a :: (l.take i).map f = f a :: (l.map f).take i
    rw [map_takeW f l i]
theorem flatten_length {α : Type} (L : List (List α)) : L.flatten.length = (L.map List.length).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    show (a ++ L.flatten).length = a.length + (L.map List.length).sum
    rw [List.length_append, ih]
theorem flatten_getD {α : Type} (d : α) (L : List (List α)) (p i : ℕ) (hi : i < (L.getD p []).length) :
    L.flatten.getD (((L.take p).map List.length).sum + i) d = (L.getD p []).getD i d := by
  induction L generalizing p with
  | nil => simp at hi
  | cons a L ih =>
    cases p with
    | zero =>
      have hi' : i < a.length := hi
      show (a ++ L.flatten).getD (0 + i) d = a.getD i d
      rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append, if_pos hi']
    | succ p =>
      have hi' : i < (L.getD p []).length := hi
      have e : a.length + ((L.take p).map List.length).sum + i - a.length = ((L.take p).map List.length).sum + i := by omega
      show (a ++ L.flatten).getD (a.length + ((L.take p).map List.length).sum + i) d = (L.getD p []).getD i d
      rw [List.getD_eq_getElem?_getD, List.getElem?_append, if_neg (by omega), e, ← List.getD_eq_getElem?_getD]
      exact ih p hi'
theorem map_len_eq {α β : Type} : ∀ (A : List (List α)) (B : List (List β)), A.length = B.length →
    (∀ p < A.length, (A.getD p []).length = (B.getD p []).length) → A.map List.length = B.map List.length
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: A, b :: B, hl, h => by
    have h0 : a.length = b.length := h 0 (by simp)
    have ih := map_len_eq A B (by simpa using hl) fun p hp => h (p + 1) (by simpa using hp)
    show a.length :: A.map List.length = b.length :: B.map List.length
    rw [h0, ih]
theorem take_sum_const {α : Type} (c : ℕ) : ∀ (L : List (List α)), (∀ s < L.length, (L.getD s []).length = c) → ∀ s, s ≤ L.length →
    ((L.take s).map List.length).sum = c * s
  | [], _, s, hs => by
    have h : s = 0 := by simpa using hs
    subst h
    simp
  | _ :: _, _, 0, _ => by simp
  | a :: L, h, s + 1, hs => by
    have h0 : a.length = c := h 0 (by simp)
    have ih := take_sum_const c L (fun t ht => h (t + 1) (by simpa using ht)) s (by simpa using hs)
    show a.length + ((L.take s).map List.length).sum = c * (s + 1)
    rw [ih, h0]
    ring
theorem flatten_len_const {α : Type} (c : ℕ) : ∀ (L : List (List α)), (∀ s < L.length, (L.getD s []).length = c) → L.flatten.length = c * L.length
  | [], _ => by simp
  | a :: L, h => by
    have h0 : a.length = c := h 0 (by simp)
    have ih := flatten_len_const c L (fun t ht => h (t + 1) (by simpa using ht))
    show (a ++ L.flatten).length = c * (L.length + 1)
    rw [List.length_append, ih, h0]
    ring
theorem denseE_re (P : Par) (kw : ℕ) (e : List (List (List Pr))) :
    (denseE (conW P kw) P.con e).re = catL (P.F * P.c) ((e.flatten.flatten).map fun x : Pr => Pr.re x % (2 ^ (46 * P.F) - 1)) := by
  show catL (P.F * P.c) (mapL (fun x : Pr => Pr.re x % (2 ^ (46 * P.F) - 1)) (flatL (flatL e))) = _
  rw [mapL_eq, flatL_eq, flatL_eq]
theorem denseE_im (P : Par) (kw : ℕ) (e : List (List (List Pr))) :
    (denseE (conW P kw) P.con e).im = catL (P.F * P.c) ((e.flatten.flatten).map fun x : Pr => Pr.im x % (2 ^ (46 * P.F) - 1)) := by
  show catL (P.F * P.c) (mapL (fun x : Pr => Pr.im x % (2 ^ (46 * P.F) - 1)) (flatL (flatL e))) = _
  rw [mapL_eq, flatL_eq, flatL_eq]
theorem ebd_digit {se F : ℕ} (hse : se + 2 ≤ F) {z : ℤ} (h : 16 * |z| ≤ 17 * 2 ^ se) : 0 ≤ z + 2 ^ (se + 1) ∧ z + 2 ^ (se + 1) < 2 ^ F := by
  have h1 := neg_abs_le z
  have h2 := le_abs_self z
  have hA : (0 : ℤ) < 2 ^ se := by positivity
  have e1 : (2 : ℤ) ^ (se + 1) = 2 * 2 ^ se := by rw [pow_succ]; ring
  have e2 : (4 : ℤ) * 2 ^ se ≤ 2 ^ F := by
    calc (4 : ℤ) * 2 ^ se = 2 ^ (se + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ F := pow_le_pow_right₀ (by norm_num) hse
  rw [e1]
  constructor <;> linarith
theorem dense_pack (h0 : SlotStmt) {P : Par} (hP : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) (e : List (List (List Pr)))
    (pr : Pr → ℕ) (dg : ℕ → ℕ → ℕ → ℤ) (heL : e.length = 5)
    (hlen : ∀ p < 5, (e.getD p []).length = waveNum groups p ∧ ∀ i < waveNum groups p, ((e.getD p []).getD i []).length = P.nc)
    (hpk : ∀ p < 5, ∀ i < waveNum groups p, ∀ z < P.nc,
      IsPack (47 * P.F) P.c (pr (((e.getD p []).getD i []).getD z ⟨0, 0⟩)) (fun t => dg p i (P.c * z + t)))
    (hbd : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, 0 ≤ dg p i j ∧ dg p i j < 2 ^ P.F) :
    IsPack P.F (kwOf groups * P.n) (catL (P.F * P.c) ((e.flatten.flatten).map fun x : Pr => pr x % (2 ^ (46 * P.F) - 1)))
      (fun D => dg (waveAt2 groups (D / P.n)).1 (waveAt2 groups (D / P.n)).2 (D % P.n)) := by
  obtain ⟨-, hB, -⟩ := h0 groups
  have hF := hP.F_pos
  have hc := hP.c_pos
  have hnc := hP.nc_pos
  have hmap : e.map List.length = groups.map List.length :=
    map_len_eq e groups (heL.trans hg.symm) fun p hp => (hlen p (by omega)).1
  have hws : e.flatten.length = kwOf groups := by
    show e.flatten.length = (groups.map List.length).sum
    rw [flatten_length, hmap]
  have hslot : ∀ p, ((e.take p).map List.length).sum = slot0 groups p := fun p => by
    show ((e.take p).map List.length).sum = ((groups.take p).map List.length).sum
    rw [map_takeW, map_takeW, hmap]
  have hwave : ∀ σ < kwOf groups, e.flatten.getD σ [] = (e.getD (waveAt2 groups σ).1 []).getD (waveAt2 groups σ).2 [] := by
    intro σ hσ
    obtain ⟨h1, h2, h3⟩ := hB σ hσ
    have hp5 : (waveAt2 groups σ).1 < 5 := by omega
    have h4 : (waveAt2 groups σ).2 < (e.getD (waveAt2 groups σ).1 []).length := by
      rw [(hlen (waveAt2 groups σ).1 hp5).1]
      exact h2
    have h5 := flatten_getD ([] : List Pr) e (waveAt2 groups σ).1 (waveAt2 groups σ).2 h4
    rw [hslot, h3] at h5
    exact h5
  have hwl : ∀ σ < e.flatten.length, (e.flatten.getD σ []).length = P.nc := by
    intro σ hσ
    rw [hws] at hσ
    obtain ⟨h1, h2, h3⟩ := hB σ hσ
    have hp5 : (waveAt2 groups σ).1 < 5 := by omega
    rw [hwave σ hσ]
    exact (hlen (waveAt2 groups σ).1 hp5).2 (waveAt2 groups σ).2 h2
  have hchunk : ∀ σ < kwOf groups, ∀ z < P.nc, e.flatten.flatten.getD (P.nc * σ + z) (⟨0, 0⟩ : Pr) =
      ((e.getD (waveAt2 groups σ).1 []).getD (waveAt2 groups σ).2 []).getD z ⟨0, 0⟩ := by
    intro σ hσ z hz
    have hσ' : σ < e.flatten.length := by rw [hws]; exact hσ
    have h4 : z < (e.flatten.getD σ []).length := by rw [hwl σ hσ']; exact hz
    have h5 := flatten_getD (⟨0, 0⟩ : Pr) e.flatten σ z h4
    rw [take_sum_const P.nc e.flatten hwl σ hσ'.le, hwave σ hσ] at h5
    exact h5
  have hfl : e.flatten.flatten.length = P.nc * kwOf groups := by rw [flatten_len_const P.nc e.flatten hwl, hws]
  obtain ⟨cl, hcl⟩ : ∃ cl : List ℕ, cl = (e.flatten.flatten).map fun x : Pr => pr x % (2 ^ (46 * P.F) - 1) := ⟨_, rfl⟩
  rw [← hcl]
  have hll : cl.length = P.nc * kwOf groups := by rw [hcl, List.length_map, hfl]
  have H : ∀ t < cl.length, IsPack P.F P.c (cl.getD t 0)
      (fun s => dg (waveAt2 groups ((P.c * t + s) / P.n)).1 (waveAt2 groups ((P.c * t + s) / P.n)).2 ((P.c * t + s) % P.n)) := by
    intro t ht
    rw [hll] at ht
    have hσ : t / P.nc < kwOf groups := (Nat.div_lt_iff_lt_mul hnc).2 (by rw [mul_comm]; exact ht)
    have hz : t % P.nc < P.nc := Nat.mod_lt _ hnc
    have ht' : t = P.nc * (t / P.nc) + t % P.nc := (Nat.div_add_mod t P.nc).symm
    obtain ⟨h1, h2, h3⟩ := hB (t / P.nc) hσ
    have hp5 : (waveAt2 groups (t / P.nc)).1 < 5 := by omega
    have h6 := hchunk (t / P.nc) hσ (t % P.nc) hz
    rw [← ht'] at h6
    have e1 : cl.getD t 0 =
        pr (((e.getD (waveAt2 groups (t / P.nc)).1 []).getD (waveAt2 groups (t / P.nc)).2 []).getD (t % P.nc) ⟨0, 0⟩) % (2 ^ (46 * P.F) - 1) := by
      rw [hcl, getD_mapW (fun x : Pr => pr x % (2 ^ (46 * P.F) - 1)) (⟨0, 0⟩ : Pr) 0 e.flatten.flatten t (by rw [hfl]; exact ht), h6]
    rw [e1]
    have hj : ∀ i < P.c, P.c * (t % P.nc) + i < P.n := fun i hi => by
      have a1 : P.c * (t % P.nc) + P.c ≤ P.c * P.nc := by
        calc P.c * (t % P.nc) + P.c = P.c * (t % P.nc + 1) := by ring
          _ ≤ P.c * P.nc := Nat.mul_le_mul_left _ hz
      show _ < P.c * P.nc
      omega
    have hpk' := hpk (waveAt2 groups (t / P.nc)).1 hp5 (waveAt2 groups (t / P.nc)).2 h2 (t % P.nc) hz
    have hc1 := IsPack.compress (F := P.F) (c := P.c) (s := 46) hF hpk'
      (fun i hi => (hbd (waveAt2 groups (t / P.nc)).1 hp5 (waveAt2 groups (t / P.nc)).2 h2 (P.c * (t % P.nc) + i) (hj i hi)).1)
      (fun i hi => (hbd (waveAt2 groups (t / P.nc)).1 hp5 (waveAt2 groups (t / P.nc)).2 h2 (P.c * (t % P.nc) + i) (hj i hi)).2)
      (by have := hP.c_hi; omega)
    refine hc1.congr fun s hs => ?_
    have d0 : (P.c * t + s) / P.c = t := by rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hs, add_zero]
    have d1 : (P.c * t + s) / P.n = t / P.nc := by
      show (P.c * t + s) / (P.c * P.nc) = t / P.nc
      rw [← Nat.div_div_eq_div_mul, d0]
    have d2 : (P.c * t + s) % P.n = P.c * (t % P.nc) + s := by
      have a1 := Nat.div_add_mod (P.c * t + s) P.n
      rw [d1] at a1
      have a2 : P.n * (t / P.nc) = P.c * (P.nc * (t / P.nc)) := by
        show P.c * P.nc * (t / P.nc) = _
        ring
      have a3 : P.c * t = P.c * (P.nc * (t / P.nc)) + P.c * (t % P.nc) := by rw [← mul_add, Nat.div_add_mod]
      omega
    show dg _ _ _ = dg _ _ _
    rw [d1, d2]
  have fin := catL_pack (w := P.F) (c := P.c)
    (f := fun D => dg (waveAt2 groups (D / P.n)).1 (waveAt2 groups (D / P.n)).2 (D % P.n)) cl H
  rw [hll] at fin
  have en : kwOf groups * P.n = P.c * (P.nc * kwOf groups) := by
    show kwOf groups * (P.c * P.nc) = _
    ring
  rw [en]
  exact fin
end MulW
theorem mulWStmt : MulWStmt := by
  intro P kw m x x' y y' u u' v v' hP hm hx hx' hy hy' hbd
  have hF := hP.F_pos
  have hmF : (2 : ℕ) ^ m ≤ 2 ^ P.F := Nat.pow_le_pow_right (by norm_num) hm
  have hx1 : x = ∑ i ∈ Finset.range (2 * kw * P.n), (u i).toNat * 2 ^ (P.F * i) := hx.nat_form fun i hi => (hbd i hi).1
  have hx1' : x' = ∑ i ∈ Finset.range (2 * kw * P.n), (u' i).toNat * 2 ^ (P.F * i) := hx'.nat_form fun i hi => (hbd i hi).2.2.1
  have hy1 : y = ∑ i ∈ Finset.range (2 * kw * P.n), (v i).toNat * 2 ^ (P.F * i) := hy.nat_form fun i hi => (hbd i hi).2.2.2.2.1
  have hy1' : y' = ∑ i ∈ Finset.range (2 * kw * P.n), (v' i).toNat * 2 ^ (P.F * i) := hy'.nat_form fun i hi => (hbd i hi).2.2.2.2.2.2.1
  have ha : ∀ i < 2 * kw * P.n, (u i).toNat < 2 ^ P.F := fun i hi => IsPack.toNat_lt (hbd i hi).2.1
  have ha' : ∀ i < 2 * kw * P.n, (u' i).toNat < 2 ^ P.F := fun i hi => IsPack.toNat_lt (hbd i hi).2.2.2.1
  have hd : ∀ i < 2 * kw * P.n, (v i).toNat < 2 ^ m := fun i hi => IsPack.toNat_lt (hbd i hi).2.2.2.2.2.1
  have hd' : ∀ i < 2 * kw * P.n, (v' i).toNat < 2 ^ m := fun i hi => IsPack.toNat_lt (hbd i hi).2.2.2.2.2.2.2.1
  have hdF : ∀ i < 2 * kw * P.n, (v i).toNat < 2 ^ P.F := fun i hi => lt_of_lt_of_le (hd i hi) hmF
  have hdF' : ∀ i < 2 * kw * P.n, (v' i).toNat < 2 ^ P.F := fun i hi => lt_of_lt_of_le (hd' i hi) hmF
  have e0 : mulW x x' (mapL (fun b : ℕ => Pr.mk (maskOf (conW P kw) y b) (maskOf (conW P kw) y' b)) (downL m)) =
      ∑ b ∈ Finset.range m, 2 ^ b * ((x &&& maskOf (conW P kw) y b) + (x' &&& maskOf (conW P kw) y' b)) :=
    (MulW.mulA_down x x' (fun b : ℕ => Pr.mk (maskOf (conW P kw) y b) (maskOf (conW P kw) y' b)) m 0).trans (by simp only [zero_mul, zero_add])
  have key : ∑ b ∈ Finset.range m, 2 ^ b * ((x &&& maskOf (conW P kw) y b) + (x' &&& maskOf (conW P kw) y' b)) =
      ∑ i ∈ Finset.range (2 * kw * P.n), ((u i).toNat * (v i).toNat + (u' i).toNat * (v' i).toNat) * 2 ^ (P.F * i) := by
    calc ∑ b ∈ Finset.range m, 2 ^ b * ((x &&& maskOf (conW P kw) y b) + (x' &&& maskOf (conW P kw) y' b))
        = ∑ b ∈ Finset.range m, ∑ i ∈ Finset.range (2 * kw * P.n),
            (2 ^ b * ((u i).toNat * ((v i).toNat / 2 ^ b % 2)) + 2 ^ b * ((u' i).toNat * ((v' i).toNat / 2 ^ b % 2))) * 2 ^ (P.F * i) := by
          refine Finset.sum_congr rfl fun b hb' => ?_
          have hbF : b < P.F := lt_of_lt_of_le (Finset.mem_range.1 hb') hm
          have e1 : x &&& maskOf (conW P kw) y b =
              ∑ i ∈ Finset.range (2 * kw * P.n), (u i).toNat * ((v i).toNat / 2 ^ b % 2) * 2 ^ (P.F * i) := by
            rw [hx1, hy1]
            exact MulW.and_mask_sum P hF kw (fun i => (u i).toNat) (fun i => (v i).toNat) ha hdF b hbF
          have e2 : x' &&& maskOf (conW P kw) y' b =
              ∑ i ∈ Finset.range (2 * kw * P.n), (u' i).toNat * ((v' i).toNat / 2 ^ b % 2) * 2 ^ (P.F * i) := by
            rw [hx1', hy1']
            exact MulW.and_mask_sum P hF kw (fun i => (u' i).toNat) (fun i => (v' i).toNat) ha' hdF' b hbF
          rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ Finset.range (2 * kw * P.n), ∑ b ∈ Finset.range m,
            (2 ^ b * ((u i).toNat * ((v i).toNat / 2 ^ b % 2)) + 2 ^ b * ((u' i).toNat * ((v' i).toNat / 2 ^ b % 2))) * 2 ^ (P.F * i) := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (2 * kw * P.n), ((u i).toNat * (v i).toNat + (u' i).toNat * (v' i).toNat) * 2 ^ (P.F * i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          rw [← Finset.sum_mul, Finset.sum_add_distrib, MulW.mul_bits m _ _ (hd i hi'), MulW.mul_bits m _ _ (hd' i hi')]
  rw [e0, key]
  refine (natsum_pack P.F (2 * kw * P.n) (fun i => (u i).toNat * (v i).toNat + (u' i).toNat * (v' i).toNat)).congr fun i hi => ?_
  obtain ⟨a1, -, a3, -, a5, -, a7, -, -⟩ := hbd i hi
  show (((u i).toNat * (v i).toNat + (u' i).toNat * (v' i).toNat : ℕ) : ℤ) = u i * v i + u' i * v' i
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg a1, Int.toNat_of_nonneg a3, Int.toNat_of_nonneg a5, Int.toNat_of_nonneg a7]
theorem denseEStmt (h0 : SlotStmt) : DenseEStmt := by
  intro P groups e ed hP hg hT hBd
  obtain ⟨heL, hE⟩ := hT
  have hse : P.se + 2 ≤ P.F := by have := hP.smse; omega
  constructor
  · rw [MulW.denseE_re]
    exact MulW.dense_pack h0 hP hg e Pr.re (fun p i j => (ed p i j).1 + 2 ^ (P.se + 1)) heL
      (fun p hp => ⟨(hE p hp).1, fun i hi => ((hE p hp).2 i hi).1⟩)
      (fun p hp i hi z hz => (((hE p hp).2 i hi).2 z hz).1)
      (fun p hp i hi j hj => MulW.ebd_digit hse (hBd p hp i hi j hj).1)
  · rw [MulW.denseE_im]
    exact MulW.dense_pack h0 hP hg e Pr.im (fun p i j => (ed p i j).2 + 2 ^ (P.se + 1)) heL
      (fun p hp => ⟨(hE p hp).1, fun i hi => ((hE p hp).2 i hi).1⟩)
      (fun p hp i hi z hz => (((hE p hp).2 i hi).2 z hz).2)
      (fun p hp i hi j hj => MulW.ebd_digit hse (hBd p hp i hi j hj).2)
end E99Hoop.Slim.S03
end

section -- E99Hoop.Slim.S03.PackW
namespace E99Hoop.Slim.S03
open E99Hoop.PairCert
theorem conW_F (P : Par) (kw : ℕ) : (conW P kw).F = P.F := rfl
theorem conW_n (P : Par) (kw : ℕ) : (conW P kw).n = P.n := rfl
theorem conW_kw (P : Par) (kw : ℕ) : (conW P kw).kw = kw := rfl
theorem conW_fn (P : Par) (kw : ℕ) : (conW P kw).fn = P.F * P.n := rfl
theorem conW_hk (P : Par) (kw : ℕ) : (conW P kw).hk = P.F * P.n * kw := rfl
theorem conW_r2 (P : Par) (kw : ℕ) : (conW P kw).r2 = rep (P.F * P.n) (2 * kw) := repS_eq (P.F * P.n) (2 * kw)
theorem conW_d2 (P : Par) (kw : ℕ) : (conW P kw).d2 = rep P.F (2 * kw * P.n) := repS_eq P.F (2 * kw * P.n)
theorem conW_ones (P : Par) (kw : ℕ) : (conW P kw).ones = 2 ^ P.F - 1 := rfl
theorem conW_lowK_shl (P : Par) (kw : ℕ) : (conW P kw).lowK = 1 <<< (P.F * P.n * kw) - 1 := rfl
theorem conW_cc (P : Par) (kw : ℕ) : (conW P kw).cc = 2 ^ (P.sm + 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => 2 ^ (P.sm + 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem conW_bm (P : Par) (kw : ℕ) : (conW P kw).bm = 2 ^ P.sm := rfl
theorem conW_kg (P : Par) (kw : ℕ) : (conW P kw).kg = 3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) := rfl
theorem conW_mG (P : Par) (kw : ℕ) : (conW P kw).mG = (2 ^ (P.sm + 3) - 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => (2 ^ (P.sm + 3) - 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem conW_cg (P : Par) (kw : ℕ) : (conW P kw).cg = 6 * 2 ^ P.sm * rep P.F (kw * P.n) :=
  congrArg (fun z : ℕ => 6 * 2 ^ P.sm * z) (repS_eq P.F (kw * P.n))
theorem conW_g3 (P : Par) (kw : ℕ) : (conW P kw).g3 = 3 * 2 ^ P.sm := rfl
theorem conW_se1 (P : Par) (kw : ℕ) : (conW P kw).se1 = P.se + 1 := rfl
theorem conW_nb (P : Par) (kw : ℕ) : (conW P kw).nb = P.se + 2 := rfl
theorem conW_kP (P : Par) (kw : ℕ) : (conW P kw).kP = 2 ^ (P.sm + P.se + 4) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => 2 ^ (P.sm + P.se + 4) * z) (repS_eq P.F (2 * kw * P.n))
theorem conW_sX (P : Par) (kw : ℕ) : (conW P kw).sX = P.sX := rfl
theorem conW_rnd (P : Par) (kw : ℕ) : (conW P kw).rnd = 2 ^ (P.sX - 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => 2 ^ (P.sX - 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem conW_mX (P : Par) (kw : ℕ) : (conW P kw).mX = (2 ^ (P.sx + 4) - 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => (2 ^ (P.sx + 4) - 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem conW_q46 (P : Par) (kw : ℕ) : (conW P kw).q46 = 2 ^ (46 * P.F) - 1 := rfl
theorem conW_fL (P : Par) (kw : ℕ) : (conW P kw).fL = P.F * (P.n + 3) := rfl
theorem conW_fL8 (P : Par) (kw : ℕ) : (conW P kw).fL8 = 8 * (P.F * (P.n + 3)) := rfl
theorem conW_repL (P : Par) (kw : ℕ) : (conW P kw).repL = rep P.F (P.n + 3) := repS_eq P.F (P.n + 3)
theorem conW_lown_shl (P : Par) (kw : ℕ) : (conW P kw).lown = 1 <<< (P.F * P.n) - 1 := rfl
theorem conW_low3 (P : Par) (kw : ℕ) : (conW P kw).low3 = 2 ^ (3 * P.F) - 1 := rfl
theorem conW_lowL_shl (P : Par) (kw : ℕ) : (conW P kw).lowL = 1 <<< (P.F * (P.n + 3)) - 1 := rfl
theorem conW_cXL (P : Par) (kw : ℕ) : (conW P kw).cXL = 2 ^ (P.sx + 4) * rep P.F (P.n + 3) :=
  congrArg (fun z : ℕ => 2 ^ (P.sx + 4) * z) (repS_eq P.F (P.n + 3))
theorem conW_bX (P : Par) (kw : ℕ) : (conW P kw).bX = 6 * 2 ^ P.sx := rfl
theorem conW_cXb (P : Par) (kw : ℕ) : (conW P kw).cXb = 10 * 2 ^ P.sx := rfl
theorem conW_tt (P : Par) (kw : ℕ) : (conW P kw).tt = P.tt := rfl
theorem conW_kY (P : Par) (kw : ℕ) : (conW P kw).kY = P.kY := rfl
theorem conW_kYL (P : Par) (kw : ℕ) : (conW P kw).kYL = P.kY * rep P.F (P.n + 3) :=
  congrArg (fun z : ℕ => P.kY * z) (repS_eq P.F (P.n + 3))
theorem conW_tb2 (P : Par) (kw : ℕ) : (conW P kw).tb2 = 2 * P.tt * (6 * 2 ^ P.sx) := rfl
theorem conW_ok (P : Par) (kw : ℕ) : (conW P kw).ok = Nat.ble (2 ^ (P.sx + 10) * P.tt) (2 ^ P.F) := rfl
theorem one_shl (k : ℕ) : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
theorem conW_lowK (P : Par) (kw : ℕ) : (conW P kw).lowK = 2 ^ (P.F * P.n * kw) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * P.n * kw))
theorem conW_lown (P : Par) (kw : ℕ) : (conW P kw).lown = 2 ^ (P.F * P.n) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * P.n))
theorem conW_lowL (P : Par) (kw : ℕ) : (conW P kw).lowL = 2 ^ (P.F * (P.n + 3)) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * (P.n + 3)))
namespace PackW
theorem flatL_eq {α : Type} (l : List (List α)) : flatL l = l.flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show appL a (flatL l) = (a :: l).flatten
    rw [ih, appL_eq, List.flatten_cons]
theorem lenL_eq {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show lenL l + 1 = (a :: l).length
    rw [ih, List.length_cons]
theorem part_false (z : ℤ × ℤ) : part false z = z.1 := rfl
theorem part_true (z : ℤ × ℤ) : part true z = z.2 := rfl
theorem getD_app {α : Type} (l m : List α) (d : α) (k : ℕ) : (l ++ m).getD k d = if k < l.length then l.getD k d else m.getD (k - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases hk : k < l.length
  · rw [if_pos hk, if_pos hk, List.getD_eq_getElem?_getD]
  · rw [if_neg hk, if_neg hk, List.getD_eq_getElem?_getD]
theorem getD_map' {α β : Type} (g : α → β) (l : List α) (d : α) (z : ℕ) : (l.map g).getD z (g d) = g (l.getD z d) := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    cases z with
    | zero => rw [List.map_cons, List.getD_cons_zero, List.getD_cons_zero]
    | succ z =>
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
      exact ih z
theorem getD_range_map {α : Type} (g : ℕ → α) (d : α) (k i : ℕ) (hi : i < k) : ((List.range k).map g).getD i d = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl
theorem take_sum_succ {α : Type} (l : List (List α)) (p : ℕ) :
    ((l.take (p + 1)).map List.length).sum = ((l.take p).map List.length).sum + (l.getD p []).length := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    cases p with
    | zero => simp
    | succ q =>
      have h := ih q
      rw [List.take_succ_cons, List.take_succ_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.getD_cons_succ, h]
      omega
theorem slot0_succ (groups : List (List PairCert.Wave)) (p : ℕ) : slot0 groups (p + 1) = slot0 groups p + (groups.getD p []).length :=
  take_sum_succ groups p
theorem slot0_zero (groups : List (List PairCert.Wave)) : slot0 groups 0 = 0 := by simp [slot0]
theorem slot0_length (groups : List (List PairCert.Wave)) : slot0 groups groups.length = kwOf groups := by
  show ((groups.take groups.length).map List.length).sum = (groups.map List.length).sum
  rw [List.take_length]
theorem flat_getD {α : Type} (f : ℕ → List α) (L T : ℕ → ℕ) (d : α) (m : ℕ) (hL : ∀ p, (f p).length = L p) (h0 : T 0 = 0)
    (hT : ∀ p < m, T (p + 1) = T p + L p) :
    ((List.range m).flatMap f).length = T m ∧
      ∀ p < m, ∀ i < L p, T p + i < T m ∧ ((List.range m).flatMap f).getD (T p + i) d = (f p).getD i d := by
  induction m with
  | zero => exact ⟨by simp [h0], fun p hp => absurd hp (Nat.not_lt_zero p)⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih fun p hp => hT p (by omega)
    have h3 := hT m (by omega)
    have e : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
      simp [List.range_succ, List.flatMap_append]
    rw [e]
    refine ⟨by rw [List.length_append, h1, hL, h3], fun p hp i hi => ?_⟩
    rw [getD_app, h1]
    by_cases hpm : p < m
    · obtain ⟨h4, h5⟩ := h2 p hpm i hi
      exact ⟨by omega, by rw [if_pos h4]; exact h5⟩
    · have hpe : p = m := by omega
      subst hpe
      exact ⟨by omega, by rw [if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]⟩
theorem flat_surj (L T : ℕ → ℕ) (m : ℕ) (h0 : T 0 = 0) (hT : ∀ p < m, T (p + 1) = T p + L p) (σ : ℕ) (hσ : σ < T m) :
    ∃ p < m, ∃ i < L p, T p + i = σ := by
  induction m with
  | zero => rw [h0] at hσ; exact absurd hσ (Nat.not_lt_zero σ)
  | succ m ih =>
    by_cases h : σ < T m
    · obtain ⟨p, hp, i, hi, e⟩ := ih (fun p hp => hT p (by omega)) h
      exact ⟨p, by omega, i, hi, e⟩
    · have h3 := hT m (by omega)
      exact ⟨m, by omega, σ - T m, by omega, by omega⟩
theorem flatten_getD {α : Type} (d : α) (l : List (List α)) (p i : ℕ) (hi : i < (l.getD p []).length) :
    l.flatten.getD (((l.take p).map List.length).sum + i) d = (l.getD p []).getD i d := by
  induction l generalizing p with
  | nil => simp at hi
  | cons a l ih =>
    cases p with
    | zero =>
      rw [List.getD_cons_zero] at hi
      rw [List.getD_cons_zero, List.flatten_cons, getD_app, List.take_zero]
      simp [hi]
    | succ q =>
      rw [List.getD_cons_succ] at hi
      have hlt : ¬ (a.length + ((l.take q).map List.length).sum + i < a.length) := by omega
      rw [List.getD_cons_succ, List.flatten_cons, getD_app, List.take_succ_cons, List.map_cons, List.sum_cons, if_neg hlt,
        show a.length + ((l.take q).map List.length).sum + i - a.length = ((l.take q).map List.length).sum + i by omega]
      exact ih q hi
theorem divmod_unique {n D q j : ℕ} (hj : j < n) (h : D = n * q + j) : D / n = q ∧ D % n = j := by
  subst h
  have hn : 0 < n := by omega
  exact ⟨by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
theorem slot_top {n K D : ℕ} (hD : D < K * n) : n * (D / n) + n ≤ K * n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; omega
    · exact h
  have h := (Nat.div_lt_iff_lt_mul hn).2 hD
  calc n * (D / n) + n = (D / n + 1) * n := by ring
    _ ≤ K * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
theorem shift_mod {n s i : ℕ} (hs : s ≤ n) (hi : n - s ≤ i) (hn : 0 < n) :
    (i - (n - s)) % n = if i % n + s < n then i % n + s else i % n + s - n := by
  have h1 := Nat.div_add_mod i n
  have h2 := Nat.mod_lt i hn
  by_cases hc : i % n + s < n
  · rw [if_pos hc]
    have hq : 0 < i / n := by
      rcases Nat.eq_zero_or_pos (i / n) with h0 | h0
      · rw [h0] at h1; omega
      · exact h0
    obtain ⟨q, hq'⟩ := Nat.exists_eq_add_of_lt hq
    have h3 : n * (i / n) = n * q + n := by rw [hq']; ring
    exact (divmod_unique (n := n) (D := i - (n - s)) (q := q) (j := i % n + s) hc (by omega)).2
  · rw [if_neg hc]
    exact (divmod_unique (n := n) (D := i - (n - s)) (q := i / n) (j := i % n + s - n) (by omega) (by omega)).2
theorem toNat_ones (F : ℕ) : ((2 : ℤ) ^ F - 1).toNat = 2 ^ F - 1 := by
  have h1 : 1 ≤ 2 ^ F := Nat.one_le_two_pow
  have h : ((2 ^ F - 1 : ℕ) : ℤ) = 2 ^ F - 1 := by rw [Nat.cast_sub h1]; simp
  rw [← h, Int.toNat_natCast]
theorem ones_pack (F m : ℕ) : IsPack F m (2 ^ (F * m) - 1) (fun _ => 2 ^ F - 1) := by
  have h : ∀ k : ℕ, ∑ i ∈ Finset.range k, ((2 : ℤ) ^ F - 1) * 2 ^ (F * i) = 2 ^ (F * k) - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, pow_add]; ring
  have h1 : 1 ≤ 2 ^ (F * m) := Nat.one_le_two_pow
  have h2 : ((2 ^ (F * m) - 1 : ℕ) : ℤ) = 2 ^ (F * m) - 1 := by rw [Nat.cast_sub h1]; simp
  unfold IsPack
  rw [h2]
  exact (h m).symm
theorem lowm_pack {F n K m : ℕ} (hF : 0 < F) (hn : 0 < n) (hm : m ≤ n) :
    IsPack F (K * n) ((2 ^ (F * m) - 1) * rep (F * n) K) (fun D => if D % n < m then 2 ^ F - 1 else 0) := by
  have h1 : IsPack (n * F) K (rep (n * F) K) (fun _ => 1) := rep_pack (Nat.mul_pos hn hF) K
  have h2 : IsPack F n (2 ^ (F * m) - 1) (fun j => if j < m then 2 ^ F - 1 else 0) := (ones_pack F m).pad hm
  have h3 := h1.nest h2
  rw [Nat.mul_comm K n, Nat.mul_comm (2 ^ (F * m) - 1) (rep (F * n) K), Nat.mul_comm F n]
  exact h3.congr fun D _ => by simp only [one_mul]
theorem pack_sel {F N x M : ℕ} {f : ℕ → ℤ} (c : ℕ → Prop) [DecidablePred c] (hF : 0 < F) (h : IsPack F N x f) (h0 : ∀ i < N, 0 ≤ f i)
    (h1 : ∀ i < N, f i < 2 ^ F) (hM : IsPack F N M (fun D => if c D then 2 ^ F - 1 else 0)) :
    IsPack F N (x &&& M) (fun D => if c D then f D else 0) := by
  have hp : (0 : ℤ) < 2 ^ F := by positivity
  have hm0 : ∀ i < N, (0 : ℤ) ≤ (if c i then 2 ^ F - 1 else 0) := fun i _ => by split_ifs <;> omega
  have hm1 : ∀ i < N, (if c i then 2 ^ F - 1 else 0) < (2 : ℤ) ^ F := fun i _ => by split_ifs <;> omega
  have hg0 : ∀ i < N, (0 : ℤ) ≤ (if c i then f i else 0) := fun i hi => by
    have := h0 i hi
    split_ifs <;> omega
  have hg1 : ∀ i < N, (if c i then f i else 0) < (2 : ℤ) ^ F := fun i hi => by
    have := h1 i hi
    split_ifs <;> omega
  have hE : x &&& M = ∑ i ∈ Finset.range N, (if c i then f i else 0).toNat * 2 ^ (F * i) := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, h.testBit hF h0 h1, hM.testBit hF hm0 hm1, natsum_bit hF _ N (fun i hi => IsPack.toNat_lt (hg1 i hi))]
    by_cases hb : b / F < N
    · have hd : decide (b / F < N) = true := decide_eq_true hb
      by_cases hc : c (b / F)
      · have e1 : ((if c (b / F) then (2 : ℤ) ^ F - 1 else 0).toNat).testBit (b % F) = true := by
          rw [if_pos hc, toNat_ones, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (Nat.mod_lt _ hF)
        have e2 : (if c (b / F) then f (b / F) else 0) = f (b / F) := if_pos hc
        simp only [e1, e2, hd, Bool.and_true, Bool.true_and]
      · have e1 : ((if c (b / F) then (2 : ℤ) ^ F - 1 else 0).toNat).testBit (b % F) = false := by
          rw [if_neg hc]; simp
        have e2 : (if c (b / F) then f (b / F) else 0) = 0 := if_neg hc
        simp only [e1, e2, hd, Bool.and_false, Bool.true_and]
        simp
    · have hd : decide (b / F < N) = false := decide_eq_false hb
      simp only [hd, Bool.false_and]
  rw [hE]
  exact (natsum_pack F N _).congr fun i hi => Int.toNat_of_nonneg (hg0 i hi)
theorem rot_pack {F n K x s : ℕ} {f : ℕ → ℤ} (hF : 0 < F) (hn : 0 < n) (hx : IsPack F (K * n) x f) (h0 : ∀ D < K * n, 0 ≤ f D)
    (h1 : ∀ D < K * n, f D < 2 ^ F) (hs : s ≤ n) :
    IsPack F (K * n) (((x >>> (F * s)) &&& ((2 ^ (F * (n - s)) - 1) * rep (F * n) K)) + ((x &&& ((2 ^ (F * s) - 1) * rep (F * n) K)) <<< (F * (n - s))))
      (fun D => f (D / n * n + (D % n + s) % n)) := by
  have hp : (0 : ℤ) < 2 ^ F := by positivity
  have hdz := hx.dropz h0 h1 s
  have hdz0 : ∀ i < K * n, (0 : ℤ) ≤ (if s + i < K * n then f (s + i) else 0) := fun i _ => by
    split_ifs with h
    · exact h0 _ h
    · exact le_rfl
  have hdz1 : ∀ i < K * n, (if s + i < K * n then f (s + i) else 0) < (2 : ℤ) ^ F := fun i _ => by
    split_ifs with h
    · exact h1 _ h
    · exact hp
  have hA := (pack_sel (fun D => D % n < n - s) hF hdz hdz0 hdz1 (lowm_pack hF hn (Nat.sub_le n s))).congr
    (g := fun D => if D % n + s < n then f (D + s) else 0) fun D hD => by
      by_cases hc : D % n + s < n
      · have c1 : D % n < n - s := by omega
        have c2 : s + D < K * n := by
          have h2 := slot_top hD
          have h3 := Nat.div_add_mod D n
          omega
        simp only [if_pos c1, if_pos c2, if_pos hc]
        rw [Nat.add_comm]
      · have c1 : ¬ D % n < n - s := by omega
        simp only [if_neg c1, if_neg hc]
  have hlo := pack_sel (fun D => D % n < s) hF hx h0 h1 (lowm_pack hF hn hs)
  have hB := (((zero_pack F (n - s)).append hlo).trunc (Nat.le_add_left (K * n) (n - s)) (fun i hi1 hi2 => by
      by_cases h3 : i < n - s
      · simp only [if_pos h3]
      · have h4 : i - (n - s) < K * n := by omega
        have h5 := slot_top h4
        have h6 := Nat.div_add_mod (i - (n - s)) n
        have h7 : ¬ (i - (n - s)) % n < s := by omega
        simp only [if_neg h3, if_neg h7])).congr
    (g := fun D => if D % n + s < n then 0 else f (D + s - n)) fun i hi => by
      by_cases h3 : i < n - s
      · have h4 : i % n + s < n := by rw [Nat.mod_eq_of_lt (show i < n by omega)]; omega
        simp only [if_pos h3, if_pos h4]
      · have h8 := shift_mod hs (Nat.le_of_not_lt h3) hn
        by_cases hc : i % n + s < n
        · rw [if_pos hc] at h8
          have h7 : ¬ (i - (n - s)) % n < s := by omega
          simp only [if_neg h3, if_neg h7, if_pos hc]
        · rw [if_neg hc] at h8
          have h9 := Nat.mod_lt i hn
          have h7 : (i - (n - s)) % n < s := by omega
          simp only [if_neg h3, if_pos h7, if_neg hc]
          rw [show i - (n - s) = i + s - n by omega]
  have e : (x &&& ((2 ^ (F * s) - 1) * rep (F * n) K)) <<< (F * (n - s)) = 0 + (x &&& ((2 ^ (F * s) - 1) * rep (F * n) K)) * 2 ^ (F * (n - s)) := by
    rw [Nat.shiftLeft_eq, Nat.zero_add]
  rw [e]
  refine (hA.add hB).congr fun D hD => ?_
  have h3 := Nat.div_add_mod D n
  have h4 := Nat.mod_lt D hn
  by_cases hc : D % n + s < n
  · simp only [if_pos hc, add_zero]
    rw [Nat.mod_eq_of_lt hc, Nat.mul_comm (D / n) n]
    congr 1
    omega
  · simp only [if_neg hc, zero_add]
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hc), Nat.mod_eq_of_lt (show D % n + s - n < n by omega), Nat.mul_comm (D / n) n]
    congr 1
    omega
theorem lowm_eq (P : Par) (kw m : ℕ) : lowm (conW P kw) m = (2 ^ (P.F * m) - 1) * rep (P.F * P.n) (2 * kw) := by
  show (repS (P.F * P.n) (2 * kw)) <<< (P.F * m) - repS (P.F * P.n) (2 * kw) = (2 ^ (P.F * m) - 1) * rep (P.F * P.n) (2 * kw)
  rw [repS_eq, Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (rep (P.F * P.n) (2 * kw)) (2 ^ (P.F * m))]
theorem wide_pack {F n : ℕ} (groups : List (List PairCert.Wave)) (fl : List Pr) (hlen : fl.length = kwOf groups) (v : Bool → ℕ → ℕ → ℕ → ℤ)
    (h : ∀ σ < kwOf groups, IsPack F n (fl.getD σ ⟨0, 0⟩).re (fun j => v false (waveAt2 groups σ).1 (waveAt2 groups σ).2 j) ∧
      IsPack F n (fl.getD σ ⟨0, 0⟩).im (fun j => v true (waveAt2 groups σ).1 (waveAt2 groups σ).2 j)) :
    IsPack F (2 * kwOf groups * n) (catL (F * n) (fl.map Pr.re ++ fl.map Pr.im)) (wd groups n v) := by
  have hl : (fl.map Pr.re ++ fl.map Pr.im).length = 2 * kwOf groups := by
    rw [List.length_append, List.length_map, List.length_map, hlen]; omega
  have hp : IsPack F (n * (fl.map Pr.re ++ fl.map Pr.im).length) (catL (F * n) (fl.map Pr.re ++ fl.map Pr.im)) (wd groups n v) := by
    apply catL_pack
    intro z hz
    rw [hl] at hz
    rw [getD_app, List.length_map, hlen]
    by_cases hzk : z < kwOf groups
    · rw [if_pos hzk, show (fl.map Pr.re).getD z 0 = (fl.getD z ⟨0, 0⟩).re from getD_map' Pr.re fl ⟨0, 0⟩ z]
      refine (h z hzk).1.congr fun t ht => ?_
      obtain ⟨hq, hm⟩ := divmod_unique (n := n) (D := n * z + t) (q := z) (j := t) ht rfl
      have hd : decide (kwOf groups ≤ z) = false := decide_eq_false (by omega)
      unfold wd
      simp only [hq, hm, Nat.mod_eq_of_lt hzk, hd]
    · have hz' : z - kwOf groups < kwOf groups := by omega
      rw [if_neg hzk, show (fl.map Pr.im).getD (z - kwOf groups) 0 = (fl.getD (z - kwOf groups) ⟨0, 0⟩).im from getD_map' Pr.im fl ⟨0, 0⟩ _]
      refine (h _ hz').2.congr fun t ht => ?_
      obtain ⟨hq, hm⟩ := divmod_unique (n := n) (D := n * z + t) (q := z) (j := t) ht rfl
      have hd : decide (kwOf groups ≤ z) = true := decide_eq_true (by omega)
      have hmod : z % kwOf groups = z - kwOf groups := by rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hzk), Nat.mod_eq_of_lt hz']
      unfold wd
      simp only [hq, hm, hmod, hd]
  rw [hl, Nat.mul_comm n (2 * kwOf groups)] at hp
  exact hp
end PackW
open PackW
theorem slotStmt : SlotStmt := by
  unfold SlotStmt
  intro groups
  have h0 := slot0_zero groups
  have hk := slot0_length groups
  obtain ⟨-, hA⟩ := flat_getD (fun p : ℕ => (List.range (groups.getD p []).length).map fun i : ℕ => (p, i)) (fun p : ℕ => (groups.getD p []).length)
    (slot0 groups) ((0, 0) : ℕ × ℕ) groups.length (fun p => by simp) h0 (fun p _ => slot0_succ groups p)
  have hW : ∀ p < groups.length, ∀ i < (groups.getD p []).length, slot0 groups p + i < kwOf groups ∧ waveAt2 groups (slot0 groups p + i) = (p, i) := by
    intro p hp i hi
    obtain ⟨h1, h2⟩ := hA p hp i hi
    exact ⟨by rw [← hk]; exact h1, h2.trans (getD_range_map (fun i : ℕ => (p, i)) ((0, 0) : ℕ × ℕ) _ i hi)⟩
  refine ⟨hW, fun σ hσ => ?_, ?_⟩
  · obtain ⟨p, hp, i, hi, rfl⟩ := flat_surj (fun p : ℕ => (groups.getD p []).length) (slot0 groups) groups.length h0 (fun p _ => slot0_succ groups p) σ
      (by rw [hk]; exact hσ)
    rw [(hW p hp i hi).2]
    exact ⟨hp, hi, rfl⟩
  · show lenL (flatL groups) = (groups.map List.length).sum
    rw [PackW.lenL_eq, flatL_eq, List.length_flatten]
theorem wideTStmt (h0 : SlotStmt) : WideTStmt := by
  unfold WideTStmt
  intro P groups T td hG h5 hC r hr
  obtain ⟨-, hS2, -⟩ := h0 groups
  obtain ⟨hc5, hcp⟩ := hC.2 r hr
  have hpre : ∀ p ≤ 5, (((T.getD r []).take p).map List.length).sum = slot0 groups p := by
    intro p
    induction p with
    | zero => intro _; simp [slot0]
    | succ p ih =>
      intro hp
      rw [take_sum_succ, slot0_succ, ih (by omega), (hcp p (by omega)).1]
      rfl
  have hkw : slot0 groups 5 = kwOf groups := by rw [← h5]; exact slot0_length groups
  have hfl : (T.getD r []).flatten.length = kwOf groups := by
    rw [List.length_flatten, ← hkw, ← hpre 5 le_rfl, ← hc5, List.take_length]
  have hw : wideT (conW P (kwOf groups)) (T.getD r []) =
      catL (P.F * P.n) ((T.getD r []).flatten.map Pr.re ++ (T.getD r []).flatten.map Pr.im) := by
    show catL (P.F * P.n) (appL (mapL Pr.re (flatL (T.getD r []))) (mapL Pr.im (flatL (T.getD r [])))) = _
    rw [appL_eq, mapL_eq, mapL_eq, flatL_eq]
  rw [hw]
  refine wide_pack groups _ hfl (fun im p i j => part im (td r p i j) + 2 ^ P.sm) fun σ hσ => ?_
  obtain ⟨hp, hi, hsum⟩ := hS2 σ hσ
  have hp5 : (waveAt2 groups σ).1 < 5 := by omega
  obtain ⟨hlen, hpk⟩ := hcp _ hp5
  have hi' : (waveAt2 groups σ).2 < ((T.getD r []).getD (waveAt2 groups σ).1 []).length := by rw [hlen]; exact hi
  have e := flatten_getD (⟨0, 0⟩ : Pr) (T.getD r []) _ _ hi'
  rw [hpre _ hp5.le, hsum] at e
  rw [e]
  obtain ⟨a, b⟩ := hpk _ hi
  exact ⟨a.congr fun j _ => by simp only [part_false], b.congr fun j _ => by simp only [part_true]⟩
theorem rotWStmt : RotWStmt := by
  unfold RotWStmt
  intro P kw x s f hG hx hf hs
  have e : rotW (conW P kw) x s =
      ((x >>> (P.F * s)) &&& lowm (conW P kw) (P.n - s)) + ((x &&& lowm (conW P kw) s) <<< (P.F * (P.n - s))) := rfl
  rw [e, lowm_eq, lowm_eq]
  exact rot_pack hG.F_pos hG.n_pos hx (fun D hD => (hf D hD).1) (fun D hD => (hf D hD).2) hs
end E99Hoop.Slim.S03
end
