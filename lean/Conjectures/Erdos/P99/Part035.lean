import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part016
import Conjectures.Erdos.P99.Part020
import Conjectures.Erdos.P99.Part027
import Conjectures.Erdos.P99.Part033
import Conjectures.Erdos.P99.Part034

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

section -- Erdos99Lean.Faces
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def IsFacePolygon (A : Finset R2d) (F : Set ℂ) (P : Finset ℂ) : Prop :=
  P ⊆ Erdos99.cVerts (core A) ∧
    (∀ s ∈ P, s ∈ Set.extremePoints ℝ (convexHull ℝ (P : Set ℂ))) ∧
    F = interior (convexHull ℝ (P : Set ℂ)) ∧
    EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F = Erdos99.cSides P
noncomputable def sidesIn (P : Finset ℂ) (S : Finset R2d) : Finset (Sym2 ℂ) :=
  (Erdos99.cSides P).filter (fun e => ∀ z ∈ e, Erdos99.toC.symm z ∈ S)
theorem diamPoint_extreme_core (A : Finset R2d) (t : R2d) (htC : t ∈ core A)
    (htd : t ∈ diamPoints A) :
    t ∈ Set.extremePoints ℝ (convexHull ℝ (core A : Set R2d)) := by
  obtain ⟨htA, q, hq, htq⟩ := (mem_core A t).1 htC
  obtain ⟨-, b, hb, htb⟩ := (mem_diamPoints A t).1 htd
  have hne : t ≠ b := by
    intro h
    have h1 := dist_le_diam A t q htA hq
    rw [h, dist_self] at htb
    rw [htq, ← htb] at h1
    exact absurd h1 (by norm_num)
  have hextA : t ∈ Set.extremePoints ℝ (convexHull ℝ (A : Set R2d)) :=
    E99.Skeleton.mem_extremePoints_of_dist_eq_diam htA hb htb hne
  have hsub : convexHull ℝ (core A : Set R2d) ⊆ convexHull ℝ (A : Set R2d) :=
    convexHull_mono (fun y hy => core_subset A (Finset.mem_coe.1 hy))
  exact inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 htC), hextA⟩
theorem toC_extreme_core {A : Finset R2d} {t : R2d} (htC : t ∈ core A)
    (hext : t ∈ Set.extremePoints ℝ (convexHull ℝ (core A : Set R2d))) :
    Erdos99.toC t ∈ Set.extremePoints ℝ (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :=
  Erdos99.isHV_toC (X := core A) (Finset.mem_filter.2 ⟨htC, hext⟩)
theorem IsNormalForm.fanCondition {A : Finset R2d} (hA : IsNormalForm A) :
    Erdos99.FanCondition (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) := by
  intro y hy hext ν hν
  have hpC : Erdos99.toC.symm y ∈ core A := Erdos99.mem_cVerts.1 hy
  have hyp : Erdos99.toC (Erdos99.toC.symm y) = y := Erdos99.toC.apply_symm_apply y
  have hpd : Erdos99.toC.symm y ∉ diamPoints A := by
    intro hpT
    apply hext
    rw [← hyp]
    exact toC_extreme_core hpC (diamPoint_extreme_core A _ hpC hpT)
  have hw : Erdos99.toC.symm (Complex.I * ν) ≠ 0 := by
    rw [ne_eq, LinearIsometryEquiv.map_eq_zero_iff]
    exact mul_ne_zero Complex.I_ne_zero hν
  obtain ⟨q, hqA, hpq, hpos⟩ := hA.not_in_closed_half_plane _ hpC hpd _ hw
  have hqC : q ∈ core A :=
    (mem_core A q).2 ⟨hqA, _, core_subset A hpC, by rw [dist_comm]; exact hpq⟩
  refine ⟨Erdos99.toC q, ?_, ?_⟩
  · have h := (mk_mem_cUnitEdges (core A) (Erdos99.toC.symm y) q).2 ⟨hpC, hqC, hpq⟩
    rwa [hyp] at h
  · rw [Erdos99.div_im_pos_iff hν, ← Erdos99.inner_I_mul_eq]
    have h3 : inner ℝ (q - Erdos99.toC.symm y) (Erdos99.toC.symm (Complex.I * ν)) =
        inner ℝ (Erdos99.toC q - y) (Complex.I * ν) := by
      rw [← Erdos99.toC.inner_map_map, map_sub, hyp, LinearIsometryEquiv.apply_symm_apply]
    rw [← h3]
    exact hpos
theorem IsNormalForm.exists_facePolygon {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) :
    ∃ P : Finset ℂ, IsFacePolygon A F P :=
  Erdos99.boundedFace_polygon
    (Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A)))
    hA.fanCondition hF hb
theorem IsFacePolygon.nonempty_interior {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) :
    (interior (convexHull ℝ (P : Set ℂ))).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hF
  rw [← hP.2.2.1]
  exact ⟨x, mem_connectedComponentIn hx⟩
theorem IsFacePolygon.card_bdryEdges {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hF : F ∈ coreFaces A) :
    (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F).card = P.card := by
  rw [hP.2.2.2]
  exact Erdos99.card_cSides hP.2.1 (hP.nonempty_interior hF)
theorem IsFacePolygon.side_unit {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (a b : ℂ) (h : s(a, b) ∈ Erdos99.cSides P) :
    a ∈ P ∧ b ∈ P ∧ s(a, b) ∈ Erdos99.cUnitEdges (core A) ∧ dist a b = 1 := by
  have hE : s(a, b) ∈ Erdos99.cUnitEdges (core A) := by
    rw [← hP.2.2.2] at h
    exact bdryEdges_subset _ F h
  obtain ⟨⟨a', b'⟩, hab, he⟩ := Finset.mem_image.1 h
  have hs : Erdos99.IsCSide P a' b' := (Finset.mem_filter.1 hab).2
  have hmem : a ∈ P ∧ b ∈ P := by
    rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1 ▸ hs.1, e2 ▸ hs.2.1⟩
    · exact ⟨e2 ▸ hs.2.1, e1 ▸ hs.1⟩
  have hE' := hE
  unfold Erdos99.cUnitEdges at hE'
  rw [EstablishedExternalResults.mem_unitPairs] at hE'
  exact ⟨hmem.1, hmem.2, hE, hE'.2.2⟩
theorem IsFacePolygon.corner_not_mem_convexHull {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (s : ℂ) (hs : s ∈ P) :
    s ∉ convexHull ℝ ((P.erase s : Finset ℂ) : Set ℂ) := by
  intro hmem
  have hsub : convexHull ℝ ((P.erase s : Finset ℂ) : Set ℂ) ⊆ convexHull ℝ (P : Set ℂ) :=
    convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset s P))
  have hext : s ∈ Set.extremePoints ℝ (convexHull ℝ ((P.erase s : Finset ℂ) : Set ℂ)) :=
    inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hmem, hP.2.1 s hs⟩
  have h2 := extremePoints_convexHull_subset hext
  exact (Finset.mem_erase.1 (Finset.mem_coe.1 h2)).1 rfl
theorem IsFacePolygon.four_le_card {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) :
    4 ≤ P.card := by
  have hCA : core A ⊆ A := core_subset A
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  obtain ⟨f0, hf0, hf0b⟩ := exists_unbounded_unitFace (core A) hS
  have hne : F ≠ f0 := fun h => hf0b (h ▸ hb)
  have h4 := four_le_bdryEdges_of_ne (Erdos99.cVerts (core A)) (Erdos99.cVerts_sep hS)
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hCA)) hf0 hF hne
  have hc : (EstablishedExternalResults.bdryEdges
      (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))) F).card = P.card :=
    hP.card_bdryEdges hF
  omega
theorem IsFacePolygon.one_side {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (e : Sym2 ℂ)
    (he : e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F) :
    ∃ a b : ℂ, e = s(a, b) ∧ Erdos99.IsCSide P a b ∧
      ∀ z ∈ F, 0 < (EstablishedExternalResults.wc a b z).im := by
  rw [hP.2.2.2] at he
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 he
  have hs : Erdos99.IsCSide P a b := (Finset.mem_filter.1 hab).2
  refine ⟨a, b, rfl, hs, fun z hz => ?_⟩
  rw [hP.2.2.1] at hz
  exact Erdos99.side_pos hs hz
theorem faceLenIn_eq_sidesIn {A : Finset R2d} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (S : Finset R2d) :
    faceLenIn A S F = (sidesIn P S).card := by
  unfold faceLenIn sidesIn
  rw [hP.2.2.2]
theorem IsPinned.cut_ineq_polygon {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) {P : Finset ℂ} (hP : IsFacePolygon A F P) :
    6 + ((sidesIn P S).card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
  rw [← faceLenIn_eq_sidesIn hP S]
  exact hA.cut_ineq_one_face hsep htf S hne hSC hST F hF
theorem IsPinned.cut_ineq_polygon_registry {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) {P : Finset ℂ} (hP : IsFacePolygon A F P) :
    (sidesIn P S).card + 2 ≤ 2 * (edgesLeaving A S).card := by
  have h := hA.cut_ineq_polygon hsep htf S hne hSC hST hF hP
  omega
theorem IsNormalForm.cut_ineq_polygon {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (S : Finset R2d) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) {P : Finset ℂ} (hP : IsFacePolygon A F P) :
    6 + ((sidesIn P S).card : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) :=
  hA.isPinned.cut_ineq_polygon hsep htf S hne hSC hST hF hP
theorem IsPinned.kcount_polygon {A : Finset R2d} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (I : Finset R2d) (hI : I.Nonempty) (hIC : I ⊆ core A) (d : ℝ) (hd : 0 ≤ d)
    (hD : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set R2d))
    {F : Set ℂ} (hF : F ∈ coreFaces A) {P : Finset ℂ} (hP : IsFacePolygon A F P) :
    (6 + ((sidesIn P I).card : ℝ)) * d ≤
      2 * ((touchedEdges A (fun v => Metric.infDist v (I : Set R2d)) 0 d).card : ℝ) := by
  rw [← faceLenIn_eq_sidesIn hP I]
  exact hA.kcount_dist hsep htf I hI hIC d hd hD F hF
end Erdos99Lean
end

section -- Erdos99Lean.PCBPlusMore
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def IsLocked (A : Finset R2d) : Prop :=
  ∀ v : R2d → R2d,
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ inner ℝ (p - q) (v p - v q)) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set R2d) →
      inner ℝ (p - q) (v p - v q) ≤ 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → inner ℝ (p - q) (v p - v q) = 0) ∧
    ∀ p ∈ A, ∀ q ∈ A, dist p q = Metric.diam (A : Set R2d) →
      inner ℝ (p - q) (v p - v q) = 0
noncomputable def unitWeight (x y : R2d) : ℝ := if dist x y = 1 then 1 else 0
theorem unitWeight_pos {x y : R2d} (h : dist x y = 1) : unitWeight x y = 1 := if_pos h
theorem unitWeight_neg {x y : R2d} (h : dist x y ≠ 1) : unitWeight x y = 0 := if_neg h
theorem unitWeight_nonneg (x y : R2d) : 0 ≤ unitWeight x y := by
  by_cases h : dist x y = 1
  · rw [unitWeight_pos h]
    exact zero_le_one
  · rw [unitWeight_neg h]
theorem unitWeight_comm (x y : R2d) : unitWeight x y = unitWeight y x := by
  unfold unitWeight
  rw [dist_comm x y]
theorem isStrictStress_of_diam_eq_one (A : Finset R2d) (hD : Metric.diam (A : Set R2d) = 1) :
    IsStrictStress A unitWeight unitWeight :=
  ⟨⟨fun x _ y _ => unitWeight_nonneg x y, fun x _ y _ => unitWeight_nonneg x y,
    fun x _ y _ => unitWeight_comm x y, fun x _ y _ => unitWeight_comm x y,
    fun _ _ _ _ h => unitWeight_neg h,
    fun _ _ _ _ h => unitWeight_neg (fun e => h (e.trans hD.symm)), fun _ _ => rfl⟩,
    fun _ _ _ _ h => by rw [unitWeight_pos h]; exact one_pos,
    fun _ _ _ _ h => by rw [unitWeight_pos (h.trans hD)]; exact one_pos⟩
theorem isLocked_of_diam_eq_one (A : Finset R2d) (hD : Metric.diam (A : Set R2d) = 1) :
    IsLocked A := fun _ hU hT =>
  ⟨fun p hp q hq h => le_antisymm (hT p hp q hq (h.trans hD.symm)) (hU p hp q hq h),
    fun p hp q hq h => le_antisymm (hT p hp q hq h) (hU p hp q hq (h.trans hD))⟩
theorem diam_eq_one_of_card_two (A : Finset R2d) (hc : A.card = 2)
    (hm : Erdos99.HasMinDist1 A) : Metric.diam (A : Set R2d) = 1 := by
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.1 hc
  obtain ⟨p, hp, q, hq, hd⟩ := hm.2
  have hpq : p ≠ q := by
    intro h
    rw [h, dist_self] at hd
    exact zero_ne_one hd
  rw [Finset.mem_insert, Finset.mem_singleton] at hp hq
  have hdab : dist a b = 1 := by
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact absurd (hp.trans hq.symm) hpq
    · rw [← hp, ← hq]
      exact hd
    · rw [← hp, ← hq, dist_comm]
      exact hd
    · exact absurd (hp.trans hq.symm) hpq
  rw [Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair, hdab]
theorem IsLexMinimalOptimum.diam_eq_one_of_not_three_le {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) (hn : ¬ 3 ≤ n) : Metric.diam (A : Set R2d) = 1 := by
  have hc : A.card = n := hA.1.1.1
  have hm : Erdos99.HasMinDist1 A := hA.1.1.2.1
  have h2 : 2 ≤ A.card := two_le_card A hm
  have hc2 : A.card = 2 := by omega
  exact diam_eq_one_of_card_two A hc2 hm
theorem IsLexMinimalOptimum.exists_isStrictStress_all {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) : ∃ ω μ : R2d → R2d → ℝ, IsStrictStress A ω μ := by
  by_cases hn : 3 ≤ n
  · exact hA.exists_isStrictStress hn
  · exact ⟨unitWeight, unitWeight,
      isStrictStress_of_diam_eq_one A (hA.diam_eq_one_of_not_three_le hn)⟩
theorem IsLexMinimalOptimum.hasPointwiseStress_all {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) : E99.Skeleton.HasPointwiseStress A :=
  (hasPointwiseStress_iff A).2 hA.exists_isStrictStress_all
theorem IsLexMinimalOptimum.diam_pair_loaded_all {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set R2d) →
      ∃ ω μ : R2d → R2d → ℝ, IsProperStress A ω μ ∧ 0 < μ x y := by
  obtain ⟨ω, μ, h⟩ := hA.exists_isStrictStress_all
  intro x hx y hy hd
  exact ⟨ω, μ, h.loads hx hy hd⟩
theorem IsLexMinimalOptimum.isLocked {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    IsLocked A := by
  by_cases hn : 3 ≤ n
  · exact fun v hU hT => hA.firstOrder_locking hn v hU hT
  · exact isLocked_of_diam_eq_one A (hA.diam_eq_one_of_not_three_le hn)
theorem IsLocked.rigidPiece_strict {A : Finset R2d} (hA : IsLocked A) {S : Finset R2d}
    (hSA : S ⊆ A) (β : R2d) (ω : ℝ) (c : R2d)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) (β + ω • rot90 (p - c))) :
    (∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 < inner ℝ (t - t') (β + ω • rot90 (t - c))) ∨
    ((∀ t ∈ S, ∀ t' ∈ A, t' ∉ S → dist t t' = Metric.diam (A : Set R2d) →
        inner ℝ (t - t') (β + ω • rot90 (t - c)) = 0) ∧
      ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 →
        inner ℝ (p - q) (β + ω • rot90 (p - c)) = 0) := by
  by_cases hex : ∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set R2d) ∧
      0 < inner ℝ (t - t') (β + ω • rot90 (t - c))
  · exact Or.inl hex
  · right
    have hle : ∀ t ∈ S, ∀ t' ∈ A, t' ∉ S → dist t t' = Metric.diam (A : Set R2d) →
        inner ℝ (t - t') (β + ω • rot90 (t - c)) ≤ 0 := by
      intro t ht t' ht' ht'S hd
      by_contra hpos
      exact hex ⟨t, ht, t', ht', ht'S, hd, not_le.1 hpos⟩
    have hU : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
        0 ≤ inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) := by
      intro x hx y hy hxy
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · exact le_of_eq (pieceVel_inner_mem_mem hxS hyS).symm
      · rw [pieceVel_inner_mem_not hxS hyS]
        exact hb x hxS y hy hyS hxy
      · rw [pieceVel_inner_not_mem hxS hyS]
        exact hb y hyS x hx hxS (by rw [dist_comm]; exact hxy)
      · exact le_of_eq (pieceVel_inner_not_not hxS hyS).symm
    have hT : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set R2d) →
        inner ℝ (x - y) (pieceVel S β ω c x - pieceVel S β ω c y) ≤ 0 := by
      intro x hx y hy hxy
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · exact le_of_eq (pieceVel_inner_mem_mem hxS hyS)
      · rw [pieceVel_inner_mem_not hxS hyS]
        exact hle x hxS y hy hyS hxy
      · rw [pieceVel_inner_not_mem hxS hyS]
        exact hle y hyS x hx hxS (by rw [dist_comm]; exact hxy)
      · exact le_of_eq (pieceVel_inner_not_not hxS hyS)
    obtain ⟨hU0, hT0⟩ := hA (pieceVel S β ω c) hU hT
    constructor
    · intro t ht t' ht' ht'S hd
      rw [← pieceVel_inner_mem_not (β := β) (ω := ω) (c := c) ht ht'S]
      exact hT0 t (hSA ht) t' ht' hd
    · intro p hp q hq hqS hd
      rw [← pieceVel_inner_mem_not (β := β) (ω := ω) (c := c) hp hqS]
      exact hU0 p (hSA hp) q hq hd
theorem IsLocked.hinge_pm_strict {A : Finset R2d} (hA : IsLocked A) {H : Finset R2d}
    (hHA : H ⊆ A) {u : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u) :
    (∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set R2d) →
        inner ℝ (t - t') (rot90 u) = 0) ∨
    ((∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 < inner ℝ (t - t') (rot90 u)) ∧
      ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        inner ℝ (t - t') (rot90 u) < 0) := by
  have hperp : ∀ σ : ℝ, ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 →
      0 ≤ inner ℝ (p - q) (σ • rot90 u + (0 : ℝ) • rot90 (p - 0)) := by
    intro σ p hp q hq hqH hpq
    rw [zero_smul, add_zero]
    rcases hpm p hp q hq hqH hpq with h | h
    · rw [h, inner_smul_right, inner_rot90_self, mul_zero]
    · rw [h, inner_neg_left, inner_smul_right, inner_rot90_self, mul_zero, neg_zero]
  rcases hA.rigidPiece_strict hHA ((1 : ℝ) • rot90 u) 0 0 (hperp 1) with h1 | h1
  · rcases hA.rigidPiece_strict hHA ((-1 : ℝ) • rot90 u) 0 0 (hperp (-1)) with h2 | h2
    · right
      obtain ⟨t, ht, t', ht', ht'H, hd, hin⟩ := h1
      obtain ⟨s, hs, s', hs', hs'H, hd', hin'⟩ := h2
      rw [zero_smul, add_zero, one_smul] at hin
      rw [zero_smul, add_zero, neg_one_smul, inner_neg_right] at hin'
      exact ⟨⟨t, ht, t', ht', ht'H, hd, hin⟩, s, hs, s', hs', hs'H, hd', by linarith⟩
    · left
      intro t ht t' ht' ht'H hd
      have h := h2.1 t ht t' ht' ht'H hd
      rw [zero_smul, add_zero, neg_one_smul, inner_neg_right] at h
      linarith
  · left
    intro t ht t' ht' ht'H hd
    have h := h1.1 t ht t' ht' ht'H hd
    rw [zero_smul, add_zero, one_smul] at h
    exact h
theorem IsLexMinimalOptimum.rigidPiece_strict_all {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) {S : Finset R2d} (hSA : S ⊆ A) (β : R2d) (ω : ℝ) (c : R2d)
    (hb : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 → 0 ≤ inner ℝ (p - q) (β + ω • rot90 (p - c))) :
    (∃ t ∈ S, ∃ t' ∈ A, t' ∉ S ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 < inner ℝ (t - t') (β + ω • rot90 (t - c))) ∨
    ((∀ t ∈ S, ∀ t' ∈ A, t' ∉ S → dist t t' = Metric.diam (A : Set R2d) →
        inner ℝ (t - t') (β + ω • rot90 (t - c)) = 0) ∧
      ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 →
        inner ℝ (p - q) (β + ω • rot90 (p - c)) = 0) :=
  hA.isLocked.rigidPiece_strict hSA β ω c hb
theorem IsLexMinimalOptimum.hinge_pm_strict_all {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) {H : Finset R2d} (hHA : H ⊆ A) {u : R2d}
    (hpm : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u ∨ p - q = -u) :
    (∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set R2d) →
        inner ℝ (t - t') (rot90 u) = 0) ∨
    ((∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        0 < inner ℝ (t - t') (rot90 u)) ∧
      ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set R2d) ∧
        inner ℝ (t - t') (rot90 u) < 0) :=
  hA.isLocked.hinge_pm_strict hHA hpm
theorem gram_pos_aux (A B C x y z : ℝ) (hy : 0 < y) (hz : 0 < z) (hx : 0 < x)
    (hAy : y < A) (hBx : x < B) (hCx : x < C) (hCy : y < C) (hC : x + y < C + z)
    (hzx : z ≤ x) (hzy : z ≤ y) :
    0 < A * B * C + 2 * x * y * z - A * x ^ 2 - B * y ^ 2 - C * z ^ 2 := by
  have key : A * B * C + 2 * x * y * z - A * x ^ 2 - B * y ^ 2 - C * z ^ 2 =
      (A - y) * ((B - x) * (C - x) + x * (B - x) + x * (C - x)) + (B - x) * (y * (C - y)) +
        (C + z - x - y) * ((x - z) * (y - z) + z * (x - z) + z * (y - z)) +
        z * ((x - z) * (y - z)) := by ring
  rw [key]
  have t1 : 0 < (A - y) * ((B - x) * (C - x) + x * (B - x) + x * (C - x)) := by
    have a1 : 0 < (B - x) * (C - x) := mul_pos (by linarith) (by linarith)
    have a2 : 0 < x * (B - x) := mul_pos hx (by linarith)
    have a3 : 0 < x * (C - x) := mul_pos hx (by linarith)
    exact mul_pos (by linarith) (by linarith)
  have t2 : 0 ≤ (B - x) * (y * (C - y)) :=
    mul_nonneg (by linarith) (mul_nonneg hy.le (by linarith))
  have t3 : 0 ≤ (C + z - x - y) * ((x - z) * (y - z) + z * (x - z) + z * (y - z)) := by
    have b1 : 0 ≤ (x - z) * (y - z) := mul_nonneg (by linarith) (by linarith)
    have b2 : 0 ≤ z * (x - z) := mul_nonneg hz.le (by linarith)
    have b3 : 0 ≤ z * (y - z) := mul_nonneg hz.le (by linarith)
    exact mul_nonneg (by linarith) (by linarith)
  have t4 : 0 ≤ z * ((x - z) * (y - z)) :=
    mul_nonneg hz.le (mul_nonneg (by linarith) (by linarith))
  linarith
theorem gram_pos (A B C x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hAy : y < A) (hAz : z < A) (hBx : x < B) (hBz : z < B) (hCx : x < C) (hCy : y < C)
    (hA : y + z < A + x) (hB : x + z < B + y) (hC : x + y < C + z) :
    0 < A * B * C + 2 * x * y * z - A * x ^ 2 - B * y ^ 2 - C * z ^ 2 := by
  have e1 : A * B * C + 2 * x * y * z - A * x ^ 2 - B * y ^ 2 - C * z ^ 2 =
      A * C * B + 2 * x * z * y - A * x ^ 2 - C * z ^ 2 - B * y ^ 2 := by ring
  have e2 : A * B * C + 2 * x * y * z - A * x ^ 2 - B * y ^ 2 - C * z ^ 2 =
      C * B * A + 2 * z * y * x - C * z ^ 2 - B * y ^ 2 - A * x ^ 2 := by ring
  rcases le_total z x with hzx | hxz
  · rcases le_total z y with hzy | hyz
    · exact gram_pos_aux A B C x y z hy hz hx hAy hBx hCx hCy hC hzx hzy
    · rw [e1]
      exact gram_pos_aux A C B x z y hz hy hx hAz hCx hBx hBz hB (le_trans hyz hzx) hyz
  · rcases le_total x y with hxy | hyx
    · rw [e2]
      exact gram_pos_aux C B A z y x hy hx hz hCy hBz hAz hAy (by linarith) hxz hxy
    · rw [e1]
      exact gram_pos_aux A C B x z y hz hy hx hAz hCx hBx hBz hB hyx (le_trans hyx hxz)
theorem gram_det_zero (u1 u2 v1 v2 w1 w2 : ℝ) :
    (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) * (w1 ^ 2 + w2 ^ 2) +
        2 * (v1 * w1 + v2 * w2) * (u1 * w1 + u2 * w2) * (u1 * v1 + u2 * v2) -
        (u1 ^ 2 + u2 ^ 2) * (v1 * w1 + v2 * w2) ^ 2 -
        (v1 ^ 2 + v2 ^ 2) * (u1 * w1 + u2 * w2) ^ 2 -
        (w1 ^ 2 + w2 ^ 2) * (u1 * v1 + u2 * v2) ^ 2 = 0 := by
  ring
theorem no_three_vectors (u1 u2 v1 v2 w1 w2 : ℝ)
    (lu : 1 ≤ u1 ^ 2 + u2 ^ 2) (lv : 1 ≤ v1 ^ 2 + v2 ^ 2) (lw : 1 ≤ w1 ^ 2 + w2 ^ 2)
    (luv : 1 ≤ (u1 - v1) ^ 2 + (u2 - v2) ^ 2) (luw : 1 ≤ (u1 - w1) ^ 2 + (u2 - w2) ^ 2)
    (lvw : 1 ≤ (v1 - w1) ^ 2 + (v2 - w2) ^ 2)
    (uu : u1 ^ 2 + u2 ^ 2 < 2) (uv : v1 ^ 2 + v2 ^ 2 < 2) (uw : w1 ^ 2 + w2 ^ 2 < 2)
    (uuv : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 < 2) (uuw : (u1 - w1) ^ 2 + (u2 - w2) ^ 2 < 2)
    (uvw : (v1 - w1) ^ 2 + (v2 - w2) ^ 2 < 2) : False := by
  have euv : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2) - 2 * (u1 * v1 + u2 * v2) := by ring
  have euw : (u1 - w1) ^ 2 + (u2 - w2) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) + (w1 ^ 2 + w2 ^ 2) - 2 * (u1 * w1 + u2 * w2) := by ring
  have evw : (v1 - w1) ^ 2 + (v2 - w2) ^ 2 =
      (v1 ^ 2 + v2 ^ 2) + (w1 ^ 2 + w2 ^ 2) - 2 * (v1 * w1 + v2 * w2) := by ring
  rw [euv] at luv uuv
  rw [euw] at luw uuw
  rw [evw] at lvw uvw
  have hpos := gram_pos (u1 ^ 2 + u2 ^ 2) (v1 ^ 2 + v2 ^ 2) (w1 ^ 2 + w2 ^ 2)
    (v1 * w1 + v2 * w2) (u1 * w1 + u2 * w2) (u1 * v1 + u2 * v2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hzero := gram_det_zero u1 u2 v1 v2 w1 w2
  linarith
theorem dist_sq_coord (p q : R2d) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
theorem sqrt_two_le_diam_of_card_four (B : Finset R2d) (hc : B.card = 4)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) :
    Real.sqrt 2 ≤ Metric.diam (B : Set R2d) := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < B.card := by
    rw [hc]
    norm_num
  obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
  have hc3 : (B.erase d).card = 3 := by
    rw [Finset.card_erase_of_mem hd, hc]
  obtain ⟨a, b, c, hab, hac, hbc, hE⟩ := Finset.card_eq_three.1 hc3
  have ha' : a ∈ B.erase d := by
    rw [hE]
    simp
  have hb' : b ∈ B.erase d := by
    rw [hE]
    simp
  have hc' : c ∈ B.erase d := by
    rw [hE]
    simp
  obtain ⟨had, ha⟩ := Finset.mem_erase.1 ha'
  obtain ⟨hbd, hb⟩ := Finset.mem_erase.1 hb'
  obtain ⟨hcd, hcB⟩ := Finset.mem_erase.1 hc'
  have key : ∀ p ∈ B, ∀ q ∈ B, p ≠ q →
      1 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ∧ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 2 := by
    intro p hp q hq hpq
    have h1 := hsep p hp q hq hpq
    have h2 : dist p q < Real.sqrt 2 := lt_of_le_of_lt (dist_le_diam B p q hp hq) hlt
    have h0 : (0 : ℝ) ≤ dist p q := dist_nonneg
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 := mul_self_lt_mul_self h0 h2
    rw [← dist_sq_coord p q]
    constructor
    · nlinarith
    · nlinarith
  obtain ⟨l1, u1⟩ := key a ha d hd had
  obtain ⟨l2, u2⟩ := key b hb d hd hbd
  obtain ⟨l3, u3⟩ := key c hcB d hd hcd
  obtain ⟨l4, u4⟩ := key a ha b hb hab
  obtain ⟨l5, u5⟩ := key a ha c hcB hac
  obtain ⟨l6, u6⟩ := key b hb c hcB hbc
  have e4 : (a 0 - d 0 - (b 0 - d 0)) ^ 2 + (a 1 - d 1 - (b 1 - d 1)) ^ 2 =
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by ring
  have e5 : (a 0 - d 0 - (c 0 - d 0)) ^ 2 + (a 1 - d 1 - (c 1 - d 1)) ^ 2 =
      (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 := by ring
  have e6 : (b 0 - d 0 - (c 0 - d 0)) ^ 2 + (b 1 - d 1 - (c 1 - d 1)) ^ 2 =
      (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 := by ring
  exact no_three_vectors (a 0 - d 0) (a 1 - d 1) (b 0 - d 0) (b 1 - d 1) (c 0 - d 0) (c 1 - d 1)
    l1 l2 l3 (by rw [e4]; exact l4) (by rw [e5]; exact l5) (by rw [e6]; exact l6) u1 u2 u3
    (by rw [e4]; exact u4) (by rw [e5]; exact u5) (by rw [e6]; exact u6)
theorem isOptimal_of_card_four {A : Finset R2d} (hc : A.card = 4) (hm : Erdos99.HasMinDist1 A)
    (hD : Metric.diam (A : Set R2d) ≤ Real.sqrt 2) : IsOptimal 4 A := by
  rw [isOptimal_iff]
  exact ⟨hc, hm, fun B hB1 hB2 =>
    le_trans hD (sqrt_two_le_diam_of_card_four B hB1 hB2.1)⟩
end Erdos99Lean
end

section -- E99Hoop.Cert.CircRing
namespace E99Hoop.PairCert.CT
noncomputable section
theorem rX_eq : rX = 2 ^ 1800 := rfl
set_option maxRecDepth 20000 in
theorem rM_eq' : rM = 2 ^ 3600 + 1 := Nat.succ_eq_add_one (Nat.pow 2 3600)
theorem rM_eq : rM = rX * rX + 1 := by rw [rM_eq', rX_eq, ← pow_add]
theorem rX_pos : 0 < rX := by rw [rX_eq]; exact Nat.pow_pos (by norm_num)
theorem rX_lt_rM : rX < rM := by
  rw [rM_eq]
  have := rX_pos
  nlinarith
theorem rY_eq : rY = rM - rX := by unfold rY; generalize rM = M; generalize rX = X; rfl
theorem meq {n a b : ℤ} (h : a = b) : a ≡ b [ZMOD n] := by rw [h]
def Cx (x : ℕ) (z : ℂ) : Prop := ∃ a b : ℤ, (x : ℤ) ≡ a + b * (rX : ℤ) [ZMOD (rM : ℤ)] ∧ z = (a : ℂ) + (b : ℂ) * Complex.I
theorem sq_X : (rX : ℤ) * rX ≡ -1 [ZMOD (rM : ℤ)] := by
  rw [rM_eq]
  refine (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)
  push_cast
  ring
theorem Cx.nat (n : ℕ) : Cx n (n : ℂ) := ⟨n, 0, by simp only [zero_mul, add_zero]; rfl, by simp⟩
theorem Cx.X : Cx rX Complex.I := ⟨0, 1, by simp only [zero_add, one_mul]; rfl, by simp⟩
theorem Cx.add {x y : ℕ} {z w : ℂ} (h : Cx x z) (k : Cx y w) : Cx (x + y) (z + w) := by
  obtain ⟨a, b, h1, rfl⟩ := h
  obtain ⟨c, d, h2, rfl⟩ := k
  refine ⟨a + c, b + d, ?_, by push_cast; ring⟩
  have := h1.add h2
  push_cast
  refine this.trans (meq ?_)
  ring
theorem Cx.mul {x y : ℕ} {z w : ℂ} (h : Cx x z) (k : Cx y w) : Cx (x * y) (z * w) := by
  obtain ⟨a, b, h1, rfl⟩ := h
  obtain ⟨c, d, h2, rfl⟩ := k
  refine ⟨a * c - b * d, a * d + b * c, ?_, ?_⟩
  · have h3 := h1.mul h2
    push_cast
    refine h3.trans ?_
    have h4 : (a + b * (rX : ℤ)) * (c + d * rX) = a * c + (a * d + b * c) * rX + b * d * (rX * rX) := by ring
    rw [h4]
    refine (Int.ModEq.add_left _ (sq_X.mul_left (b * d))).trans (meq ?_)
    ring
  · push_cast
    have := Complex.I_mul_I
    linear_combination (b * d : ℂ) * this
theorem Cx.mod {x : ℕ} {z : ℂ} (h : Cx x z) : Cx (x % rM) z := by
  obtain ⟨a, b, h1, rfl⟩ := h
  refine ⟨a, b, ?_, rfl⟩
  push_cast
  exact (Int.mod_modEq _ _).trans h1
theorem Cx.mm {x y : ℕ} {z w : ℂ} (h : Cx x z) (k : Cx y w) : Cx (mm x y) (z * w) := (h.mul k).mod
theorem mm_lt (x y : ℕ) : PairCert.mm x y < rM := Nat.mod_lt _ (by rw [rM_eq]; omega)
theorem Cx.neg {x : ℕ} {z : ℂ} (h : Cx x z) (hx : x ≤ rM) : Cx (rM - x) (-z) := by
  obtain ⟨a, b, h1, rfl⟩ := h
  refine ⟨-a, -b, ?_, by push_cast; ring⟩
  rw [Nat.cast_sub hx]
  have h2 : (rM : ℤ) - x ≡ 0 - (a + b * rX) [ZMOD (rM : ℤ)] := (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩ : (rM : ℤ) ≡ 0 [ZMOD (rM : ℤ)]).sub h1
  refine h2.trans (meq ?_)
  ring
theorem Cx.Y : Cx rY (-Complex.I) := by rw [rY_eq]; exact Cx.X.neg rX_lt_rM.le
theorem Cx.pow {x : ℕ} {z : ℂ} (h : Cx x z) (n : ℕ) : Cx (x ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using Cx.nat 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem Cx.shl {x : ℕ} {z : ℂ} (h : Cx x z) (k : ℕ) : Cx (Nat.shiftLeft x k) (z * 2 ^ k) := by
  have h1 : Nat.shiftLeft x k = x * 2 ^ k := Nat.shiftLeft_eq x k
  rw [h1]
  have := h.mul (Cx.nat (2 ^ k))
  push_cast at this
  exact this
theorem Cx.congr {x : ℕ} {z w : ℂ} (h : Cx x z) (e : z = w) : Cx x w := e ▸ h
theorem int_parts {X t a b y0 y1 k : ℤ} (hX : 0 < X) (ht : 0 ≤ t) (hT : 8 * t ≤ X) (h1 : 4 * |a| ≤ X) (h2 : 4 * |b| ≤ X) (k1 : y0 ≤ 2 * t) (k2 : y1 ≤ 2 * t)
    (k3 : 0 ≤ y0) (k4 : 0 ≤ y1) (hk : (X * X + 1) * k = (a + t + (b + t) * X) - (y0 + y1 * X)) : |a| ≤ t ∧ |b| ≤ t := by
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = a + t - y0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = b + t - y1 := ⟨_, rfl⟩
  have hpq : p + q * X = (X * X + 1) * k := by rw [hp, hq, hk]; ring
  have p1 : 2 * p ≤ X ∧ -X ≤ 2 * p := by
    have := le_abs_self a
    have := neg_abs_le a
    constructor <;> linarith
  have q1 : 2 * q ≤ X ∧ -X ≤ 2 * q := by
    have := le_abs_self b
    have := neg_abs_le b
    constructor <;> linarith
  have hX8 : 1 ≤ X := hX
  have hk0 : k = 0 := by
    have u1 : 2 * (q * X) ≤ X * X := by nlinarith
    have u2 : -(X * X) ≤ 2 * (q * X) := by nlinarith
    have u3 : X ≤ X * X := by nlinarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  rw [hk0, mul_zero] at hpq
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : q ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q := by omega
      nlinarith
  have hp0 : p = 0 := by rw [hq0, zero_mul, add_zero] at hpq; exact hpq
  constructor <;> (rw [abs_le]; constructor <;> linarith)
theorem andB_true {a b : Bool} (h : andB a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all [andB]
theorem decR_eq (R T : ℕ) : decR R T = andB (Nat.ble ((R + T * (rX + 1)) % rM % rX) (2 * T)) (Nat.ble ((R + T * (rX + 1)) % rM / rX) (2 * T)) := by unfold decR; generalize rX = X; generalize rM = M; simp only [Nat.succ_eq_add_one]; rfl
theorem decR_sound {R T : ℕ} {z : ℂ} (h : Cx R z) (hT : 8 * T ≤ rX) (h1 : 4 * |z.re| ≤ rX) (h2 : 4 * |z.im| ≤ rX) (hd : decR R T = true) :
    |z.re| ≤ T ∧ |z.im| ≤ T := by
  obtain ⟨a, b, hab, rfl⟩ := h
  have e1 : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  have e2 : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  rw [e1] at h1 ⊢
  rw [e2] at h2 ⊢
  have h1' : 4 * |a| ≤ (rX : ℤ) := by exact_mod_cast h1
  have h2' : 4 * |b| ≤ (rX : ℤ) := by exact_mod_cast h2
  rw [decR_eq] at hd
  obtain ⟨d1, d2⟩ := andB_true hd
  have hd1 := Nat.le_of_ble_eq_true d1
  have hd2 := Nat.le_of_ble_eq_true d2
  have hy2 : (((R + T * (rX + 1)) % rM : ℕ) : ℤ) ≡ (a + T) + (b + T) * rX [ZMOD (rM : ℤ)] := by
    push_cast
    refine (Int.mod_modEq _ _).trans ((hab.add_right _).trans (meq ?_))
    ring
  generalize (R + T * (rX + 1)) % rM = y at *
  have hdm : (y : ℤ) = ((y % rX : ℕ) : ℤ) + ((y / rX : ℕ) : ℤ) * rX := by
    have := Nat.mod_add_div y rX
    rw [mul_comm] at this
    exact_mod_cast this.symm
  rw [hdm] at hy2
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hy2
  have hM : (rM : ℤ) = rX * rX + 1 := by exact_mod_cast rM_eq
  rw [hM] at hk
  have := int_parts (X := rX) (t := T) (a := a) (b := b) (by exact_mod_cast rX_pos) (Int.natCast_nonneg _) (by exact_mod_cast hT) h1' h2' (by exact_mod_cast hd1)
    (by exact_mod_cast hd2) (Int.natCast_nonneg _) (Int.natCast_nonneg _) hk.symm
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
def u100 : ℝ := 1 / 2 ^ 100
theorem u100_pos : 0 < u100 := by unfold u100; positivity
def Ax (x e : ℕ) (ζ : ℂ) (n : ℕ) : Prop := ∃ z : ℂ, Cx x z ∧ ‖z / 2 ^ e - ζ‖ ≤ n * u100
theorem Ax.mono {x e n m : ℕ} {ζ : ℂ} (h : Ax x e ζ n) (hn : n ≤ m) : Ax x e ζ m := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, h1, h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) u100_pos.le)⟩
theorem Ax.congr {x e n : ℕ} {ζ η : ℂ} (h : Ax x e ζ n) (he : ζ = η) : Ax x e η n := he ▸ h
set_option maxRecDepth 20000 in
theorem Ax.mul {x y e f n m : ℕ} {ζ η : ℂ} (h : Ax x e ζ n) (k : Ax y f η m) (hζ : ‖ζ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hn : n ≤ 2 ^ 50) (hm : m ≤ 2 ^ 50) :
    Ax (x * y) (e + f) (ζ * η) (n + m + 1) := by
  obtain ⟨z, h1, h2⟩ := h
  obtain ⟨w, k1, k2⟩ := k
  refine ⟨z * w, h1.mul k1, ?_⟩
  have e1 : z * w / 2 ^ (e + f) - ζ * η = (z / 2 ^ e - ζ) * (w / 2 ^ f - η) + (z / 2 ^ e - ζ) * η + ζ * (w / 2 ^ f - η) := by
    rw [pow_add]
    field_simp
    ring
  rw [e1]
  generalize z / 2 ^ e - ζ = a at *
  generalize w / 2 ^ f - η = b at *
  have hu := u100_pos
  have t1 : ‖a * b‖ ≤ (n * u100) * (m * u100) := by rw [norm_mul]; exact mul_le_mul h2 k2 (norm_nonneg _) (by positivity)
  have t2 : ‖a * η‖ ≤ n * u100 := by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hη).trans h2
  have t3 : ‖ζ * b‖ ≤ m * u100 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hζ).trans k2
  have t4 : (n : ℝ) * m * u100 ≤ 1 := by
    have h3 : (n : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hn
    have h4 : (m : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hm
    calc (n : ℝ) * m * u100 ≤ 2 ^ 50 * 2 ^ 50 * u100 := by gcongr
      _ = 1 := by unfold u100; norm_num
  have t5 : (n * u100) * (m * u100) ≤ u100 := by
    calc (n * u100) * (m * u100) = (n * m * u100) * u100 := by ring
      _ ≤ 1 * u100 := mul_le_mul_of_nonneg_right t4 hu.le
      _ = u100 := one_mul _
  push_cast
  calc _ ≤ ‖a * b‖ + ‖a * η‖ + ‖ζ * b‖ := norm_add₃_le
    _ ≤ _ := by linarith
theorem Ax.mod {x e n : ℕ} {ζ : ℂ} (h : Ax x e ζ n) : Ax (x % rM) e ζ n := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, h1.mod, h2⟩
theorem Ax.mm {x y e f n m : ℕ} {ζ η : ℂ} (h : Ax x e ζ n) (k : Ax y f η m) (hζ : ‖ζ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hn : n ≤ 2 ^ 50) (hm : m ≤ 2 ^ 50) :
    Ax (mm x y) (e + f) (ζ * η) (n + m + 1) := (h.mul k hζ hη hn hm).mod
theorem Ax.shl {x e n : ℕ} {ζ : ℂ} (h : Ax x e ζ n) (k : ℕ) : Ax (Nat.shiftLeft x k) (e + k) ζ n := by
  obtain ⟨z, h1, h2⟩ := h
  refine ⟨z * 2 ^ k, h1.shl k, ?_⟩
  rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero)]
  exact h2
theorem Ax.one (e : ℕ) : Ax (2 ^ e) e 1 0 := by
  refine ⟨((2 ^ e : ℕ) : ℂ), Cx.nat _, ?_⟩
  push_cast
  rw [div_self (pow_ne_zero _ two_ne_zero)]
  simp
end
end E99Hoop.PairCert.CT
end

section -- E99Hoop.Cert.EPack
namespace E99Hoop.PairCert.Tab
set_option maxRecDepth 10000 in
def Row (P : Par) (x : ℕ) (X : ℕ → ℤ) : Prop := IsPack P.F P.c x (fun l => X l + 2 ^ (P.su + 1))
set_option maxRecDepth 10000 in
theorem Row.congr {P : Par} {x : ℕ} {X Y : ℕ → ℤ} (h : Row P x X) (e : ∀ l < P.c, X l = Y l) : Row P x Y :=
  IsPack.congr h fun l hl => by rw [e l hl]
set_option maxRecDepth 10000 in
theorem sml_mul {su : ℕ} {x y : ℤ} (hx : Sml su x) (hy : Sml su y) : 25 * |x * y| ≤ 36 * (2 ^ su * 2 ^ su) := by
  unfold Sml at hx hy
  rw [abs_mul]
  have := mul_le_mul hx hy (by positivity) (by positivity)
  linarith
set_option maxRecDepth 10000 in
theorem sml_one {su : ℕ} : Sml su 1 := by
  unfold Sml
  have : (1 : ℤ) ≤ 2 ^ su := one_le_pow₀ (by norm_num)
  rw [abs_one]; linarith
set_option maxRecDepth 10000 in
theorem mI_bd {su : ℕ} (hs : 24 ≤ su) {x y : ℤ} (hx : Sml su x) (hy : Sml su y) : 2 * |mI su x y| ≤ 3 * 2 ^ su := by
  have h := sml_mul hx hy
  have m := mI_err (su := su) (by omega) x y
  have hS := S_big hs
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  have h' : (25 : ℝ) * |(x : ℝ) * y| ≤ 36 * (2 ^ su * 2 ^ su) := by exact_mod_cast h
  have k : |(x : ℝ) * y / 2 ^ su| ≤ 36 / 25 * 2 ^ su := by rw [abs_div, abs_of_pos S0, div_le_iff₀ S0]; linarith
  have : (2 : ℝ) * |(mI su x y : ℝ)| ≤ 3 * 2 ^ su := by
    have := abs_add_le ((mI su x y : ℝ) - (x : ℝ) * y / 2 ^ su) ((x : ℝ) * y / 2 ^ su)
    rw [sub_add_cancel] at this; linarith
  exact_mod_cast this
set_option maxRecDepth 10000 in
def sg1 (c : ℕ) (X : ℕ → ℤ) (t : ℕ) : ℤ := if t < c then X t else 1
set_option maxRecDepth 10000 in
theorem sg1_sml {su c : ℕ} {X : ℕ → ℤ} (h : ∀ l < c, Sml su (X l)) (t : ℕ) : Sml su (sg1 c X t) := by
  unfold sg1; split_ifs with ht
  · exact h t ht
  · exact sml_one
section
variable {P : Par}
set_option maxRecDepth 10000 in
theorem Good.pow_F (hP : P.Good) : (8 : ℤ) * (2 ^ P.su * 2 ^ P.su) ≤ 2 ^ P.F := by
  have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hP.su_hi
  calc (8 : ℤ) * (2 ^ P.su * 2 ^ P.su) = 2 ^ (2 * P.su + 3) := by rw [pow_add, two_mul, pow_add]; ring
    _ ≤ _ := this
set_option maxRecDepth 10000 in
theorem Good.b_lt (hP : P.Good) (k : ℕ) (hk : 0 < k) : 2 ^ (P.su + 1) < 2 ^ (k * P.F) := by
  apply Nat.pow_lt_pow_right (by norm_num)
  have := hP.su_hi
  have : P.F ≤ k * P.F := Nat.le_mul_of_pos_left _ hk
  omega
set_option maxRecDepth 10000 in
theorem Row.range (hP : P.Good) {X : ℕ → ℤ} (hX : ∀ l < P.c, Sml P.su (X l)) : ∀ l < P.c, 0 ≤ X l + 2 ^ (P.su + 1) ∧ X l + 2 ^ (P.su + 1) < 2 ^ P.F := by
  intro l hl
  have h := hX l hl
  have h2 := Good.pow_F hP
  have h3 : (2 : ℤ) ^ (P.su + 1) = 2 * 2 ^ P.su := by ring
  have h4 : (1 : ℤ) ≤ 2 ^ P.su := one_le_pow₀ (by norm_num)
  unfold Sml at h
  obtain ⟨a, b⟩ := abs_le.1 (le_refl |X l|)
  rw [h3]
  constructor
  · linarith
  · nlinarith
set_option maxRecDepth 10000 in
theorem Row.signedD (hP : P.Good) {x : ℕ} {X : ℕ → ℤ} (h : Row P x X) : IsPack P.F (P.c + 1) (x + P.con.topD) (sg1 P.c X) := by
  have := IsPack.signed (Par.Good.F_pos hP) (by simpa using Good.b_lt hP 1 one_pos) h
  refine IsPack.congr this fun t _ => ?_
  unfold sg1; split_ifs
  · push_cast; ring
  · rfl
set_option maxRecDepth 10000 in
theorem Row.spread (hP : P.Good) {k : ℕ} (hk : P.c ≤ k) {y : ℕ} {Y : ℕ → ℤ} (h : Row P y Y) (hY : ∀ l < P.c, Sml P.su (Y l)) :
    IsPack ((k + 1) * P.F) (P.c + 1) ((y * rep (k * P.F) P.c &&& (2 ^ P.F - 1) * rep ((k + 1) * P.F) P.c) +
      (2 ^ ((k + 1) * P.F * P.c) - 2 ^ (P.su + 1) * rep ((k + 1) * P.F) P.c)) (sg1 P.c Y) := by
  have hF := Par.Good.F_pos hP
  have hc := Par.Good.c_pos hP
  have k0 : 0 < k := lt_of_lt_of_le hc hk
  have r := Row.range hP hY
  have h1 := IsPack.mul h (rep_pack (Nat.mul_pos k0 hF) P.c) hk k0
  have h2 := IsPack.pick (k := k + 1) (c := P.c) (s := 0) (m := P.F) hF (Nat.succ_pos k) h1
    (by
      intro i _; split_ifs with hi
      · rw [mul_one]; exact (r _ hi).1
      · exact le_rfl)
    (by
      intro i _; split_ifs with hi
      · rw [mul_one]; exact (r _ hi).2
      · positivity)
    (by
      obtain ⟨d, hd⟩ : ∃ d : ℕ, P.c = d + 1 := ⟨P.c - 1, by omega⟩
      rw [hd] at hk ⊢
      simp only [Nat.add_sub_cancel]
      nlinarith)
    (by omega)
    (by
      intro i _; rw [zero_add]; split_ifs with hi
      · rw [mul_one]; exact (r _ hi).2
      · positivity)
  rw [Nat.shiftRight_zero] at h2
  have h3 : IsPack ((k + 1) * P.F) P.c (y * rep (k * P.F) P.c &&& (2 ^ P.F - 1) * rep ((k + 1) * P.F) P.c) (fun l => Y l + 2 ^ (P.su + 1)) := by
    refine IsPack.congr h2 fun i hi => ?_
    have e : (k + 1) * i % k = i := by
      rw [add_mul, one_mul, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le hi hk)
    simp only [e, if_pos hi, mul_one, pow_zero, Int.ediv_one]
  have h4 := IsPack.signed (Nat.mul_pos (Nat.succ_pos k) hF) (Good.b_lt hP (k + 1) (Nat.succ_pos k)) h3
  refine IsPack.congr h4 fun t _ => ?_
  unfold sg1; split_ifs
  · push_cast; ring
  · rfl
set_option maxRecDepth 10000 in
theorem mulD_eq (P : Par) (x y : ℕ) : mulD P.con x y =
    (((P.con.kpD + (x + P.con.topD) * ((y * P.con.r46 &&& P.con.m47) + P.con.topS)) >>> P.su) &&& P.con.m48D) % P.con.q47 := rfl
set_option maxRecDepth 10000 in
theorem mulD_row (hP : P.Good) {x y : ℕ} {X Y : ℕ → ℤ} (hx : Row P x X) (hy : Row P y Y) (sX : ∀ l < P.c, Sml P.su (X l)) (sY : ∀ l < P.c, Sml P.su (Y l)) :
    Row P (mulD P.con x y) (fun l => mI P.su (X l) (Y l)) := by
  have hF := Par.Good.F_pos hP
  have hc := Par.Good.c_pos hP
  have c45 := hP.c_hi
  have hs := hP.su_lo
  have hsu := hP.su_hi
  have h1 := Row.signedD hP hx
  have h2 := Row.spread hP (k := 46) (by omega) hy sY
  norm_num only at h2
  rw [mulD_eq, Par.con_r46, Par.con_m47, Par.con_topS, Par.con_kpD, Par.con_m48D, Par.con_q47]
  have h3 := IsPack.mulc h1 h2 (by omega : P.c < 47)
  norm_num only at h3
  have h4 := (const_pack hF (48 * P.c + 1) (2 ^ (P.su + 1) * 2 ^ P.su + 2 ^ (P.su - 1))).add h3
  set d : ℕ → ℤ := fun t => ((2 ^ (P.su + 1) * 2 ^ P.su + 2 ^ (P.su - 1) : ℕ) : ℤ) + (if t % 47 ≤ P.c then sg1 P.c X (t % 47) * sg1 P.c Y (t / 47) else 0) with hd
  have pF := Good.pow_F hP
  have S1 : (2 : ℤ) ^ 24 ≤ 2 ^ P.su := pow_le_pow_right₀ (by norm_num) hs
  have half : (2 : ℤ) ^ P.su = 2 * 2 ^ (P.su - 1) := by rw [← pow_succ']; congr 1; omega
  have rng : ∀ t : ℕ, 0 ≤ d t ∧ d t < 4 * (2 ^ P.su * 2 ^ P.su) := by
    intro t
    have : |(if t % 47 ≤ P.c then sg1 P.c X (t % 47) * sg1 P.c Y (t / 47) else 0 : ℤ)| * 25 ≤ 36 * (2 ^ P.su * 2 ^ P.su) := by
      split_ifs
      · have := sml_mul (sg1_sml sX (t % 47)) (sg1_sml sY (t / 47)); linarith
      · simp
    simp only [hd]
    push_cast
    rw [pow_succ]
    obtain ⟨a, b⟩ := abs_le.1 (le_refl |(if t % 47 ≤ P.c then sg1 P.c X (t % 47) * sg1 P.c Y (t / 47) else 0 : ℤ)|)
    have q0 : (0 : ℤ) < 2 ^ (P.su - 1) := by positivity
    constructor
    · nlinarith
    · nlinarith
  have p4 : (4 : ℤ) * (2 ^ P.su * 2 ^ P.su) = 2 ^ (P.su + (P.su + 2)) := by rw [pow_add, pow_add]; ring
  have h5 := IsPack.pick (k := 48) (c := P.c) (s := P.su) (m := P.su + 2) hF (by norm_num) h4 (fun i _ => (rng i).1)
    (fun i _ => lt_of_lt_of_le (rng i).2 (by nlinarith)) (by omega) (by omega) (fun i _ => by rw [← p4]; exact (rng _).2)
  have S0 : (0 : ℤ) < 2 ^ P.su := by positivity
  have val : ∀ i < P.c, d (48 * i) / 2 ^ P.su = mI P.su (X i) (Y i) + 2 ^ (P.su + 1) := by
    intro i hi
    have e1 : 48 * i % 47 = i := by omega
    have e2 : 48 * i / 47 = i := by omega
    simp only [hd, e1, e2, if_pos hi.le, sg1, if_pos hi]
    unfold mI
    rw [← Int.add_mul_ediv_right _ _ S0.ne']
    congr 1; push_cast; ring
  have h6 := IsPack.compress (F := P.F) (c := P.c) (s := 47) hF h5 (fun i _ => Int.ediv_nonneg (rng _).1 S0.le)
    (fun i _ => lt_of_le_of_lt (Int.ediv_le_self _ (rng _).1) (lt_of_lt_of_le (rng _).2 (by nlinarith))) (by omega)
  exact IsPack.congr h6 val
set_option maxRecDepth 10000 in
theorem subMul_row (hP : P.Good) {x y : ℕ} {X Y : ℕ → ℤ} (hx : Row P x X) (hy : Row P y Y) (sX : ∀ l < P.c, Sml P.su (X l)) (sY : ∀ l < P.c, Sml P.su (Y l)) (C : ℕ) :
    Row P (subMul P.con C x y) (fun l => (C : ℤ) - mI P.su (X l) (Y l)) := by
  have m := mulD_row hP hx hy sX sY
  have e : subMul P.con C x y = (C + 2 ^ (P.su + 2)) * rep P.F P.c - mulD P.con x y := rfl
  rw [e]
  have h := (const_pack (Par.Good.F_pos hP) P.c (C + 2 ^ (P.su + 2))).sub m (by
    intro l hl
    have b := mI_bd hP.su_lo (sX l hl) (sY l hl)
    have b' := le_abs_self (mI P.su (X l) (Y l))
    push_cast; rw [pow_succ, pow_add]
    have : (0 : ℤ) ≤ C := Int.natCast_nonneg C
    have : (0 : ℤ) < 2 ^ P.su := by positivity
    linarith)
  refine IsPack.congr h fun l _ => ?_
  push_cast; rw [pow_succ, pow_add]; ring
set_option maxRecDepth 10000 in
theorem dblC_row (hP : P.Good) {x : ℕ} {X : ℕ → ℤ} (hx : Row P x X) (sX : ∀ l < P.c, Sml P.su (X l)) : Row P (dblC P.con x) (fun l => dcI P.su (X l)) := by
  have m := (mulD_row hP hx hx sX sX).smul 2
  have e : dblC P.con x = 7 * 2 ^ P.su * rep P.F P.c - 2 * mulD P.con x x := rfl
  rw [e]
  have h := (const_pack (Par.Good.F_pos hP) P.c (7 * 2 ^ P.su)).sub m (by
    intro l hl
    have b := mI_bd hP.su_lo (sX l hl) (sX l hl)
    have b' := le_abs_self (mI P.su (X l) (X l))
    push_cast; rw [pow_succ]
    linarith)
  refine IsPack.congr h fun l _ => ?_
  unfold dcI; push_cast; rw [pow_succ]; ring
set_option maxRecDepth 10000 in
theorem dblS_row (hP : P.Good) {x y : ℕ} {X Y : ℕ → ℤ} (hx : Row P x X) (hy : Row P y Y) (sX : ∀ l < P.c, Sml P.su (X l)) (sY : ∀ l < P.c, Sml P.su (Y l))
    (sZ : ∀ l < P.c, Sml P.su (dsI P.su (X l) (Y l))) : Row P (dblS P.con x y) (fun l => dsI P.su (X l) (Y l)) := by
  have m := (mulD_row hP hx hy sX sY).smul 2
  have e : dblS P.con x y = 2 * mulD P.con x y - 2 ^ (P.su + 1) * rep P.F P.c := rfl
  rw [e]
  have h := m.sub (const_pack (Par.Good.F_pos hP) P.c (2 ^ (P.su + 1))) (by
    intro l hl
    have b := sZ l hl
    unfold Sml dsI at b
    have b' := neg_abs_le (2 * mI P.su (X l) (Y l))
    push_cast; rw [pow_succ]
    have : (0 : ℤ) < 2 ^ P.su := by positivity
    linarith)
  refine IsPack.congr h fun l _ => ?_
  unfold dsI; push_cast; rw [pow_succ]; ring
set_option maxRecDepth 10000 in
theorem cubC_row (hP : P.Good) {x y x' y' : ℕ} {X Y X' Y' : ℕ → ℤ} (h1 : Row P x X) (h2 : Row P y Y) (h3 : Row P x' X') (h4 : Row P y' Y')
    (s1 : ∀ l < P.c, Sml P.su (X l)) (s2 : ∀ l < P.c, Sml P.su (Y l)) (s3 : ∀ l < P.c, Sml P.su (X' l)) (s4 : ∀ l < P.c, Sml P.su (Y' l))
    (sZ : ∀ l < P.c, Sml P.su (mI P.su (X l) (Y l) - mI P.su (X' l) (Y' l))) :
    Row P (Nat.sub (Nat.add (mulD P.con x y) P.con.b1) (mulD P.con x' y')) (fun l => mI P.su (X l) (Y l) - mI P.su (X' l) (Y' l)) := by
  have h := ((mulD_row hP h1 h2 s1 s2).add (const_pack (Par.Good.F_pos hP) P.c (2 ^ (P.su + 1)))).sub (mulD_row hP h3 h4 s3 s4) (by
    intro l hl
    have b := sZ l hl
    unfold Sml at b
    have b' := neg_abs_le (mI P.su (X l) (Y l) - mI P.su (X' l) (Y' l))
    push_cast; rw [pow_succ]
    have : (0 : ℤ) < 2 ^ P.su := by positivity
    linarith)
  refine IsPack.congr h fun l _ => ?_
  push_cast; ring
set_option maxRecDepth 10000 in
theorem cubS_row (hP : P.Good) {x y x' y' : ℕ} {X Y X' Y' : ℕ → ℤ} (h1 : Row P x X) (h2 : Row P y Y) (h3 : Row P x' X') (h4 : Row P y' Y')
    (s1 : ∀ l < P.c, Sml P.su (X l)) (s2 : ∀ l < P.c, Sml P.su (Y l)) (s3 : ∀ l < P.c, Sml P.su (X' l)) (s4 : ∀ l < P.c, Sml P.su (Y' l))
    (sZ : ∀ l < P.c, Sml P.su (mI P.su (X l) (Y l) + mI P.su (X' l) (Y' l))) :
    Row P (Nat.sub (Nat.add (mulD P.con x y) (mulD P.con x' y')) P.con.b1) (fun l => mI P.su (X l) (Y l) + mI P.su (X' l) (Y' l)) := by
  have h := ((mulD_row hP h1 h2 s1 s2).add (mulD_row hP h3 h4 s3 s4)).sub (const_pack (Par.Good.F_pos hP) P.c (2 ^ (P.su + 1))) (by
    intro l hl
    have b := sZ l hl
    unfold Sml at b
    have b' := neg_abs_le (mI P.su (X l) (Y l) + mI P.su (X' l) (Y' l))
    push_cast; rw [pow_succ]
    have : (0 : ℤ) < 2 ^ P.su := by positivity
    linarith)
  refine IsPack.congr h fun l _ => ?_
  push_cast; ring
set_option maxRecDepth 10000 in
theorem horner_row (hP : P.Good) {t last : ℕ} {T : ℕ → ℤ} {v : ℤ} (ht : Row P t T) (sT : ∀ l < P.c, Sml P.su (T l)) (hl : Row P last (fun _ => v)) (cs : List ℕ)
    (hc : ∀ k ≤ cs.length, ∀ l < P.c, Sml P.su (hornerI P.su (T l) (cs.drop k) v)) :
    Row P (horner P.con t cs last) (fun l => hornerI P.su (T l) cs v) := by
  induction cs with
  | nil => exact hl
  | cons C cs ih =>
    have i := ih (fun k hk l hl' => by simpa using hc (k + 1) (by simpa using hk) l hl')
    exact subMul_row hP ht i sT (fun l hl' => by simpa using hc 1 (by simp) l hl') C
structure RowsOK (P : Par) (cs sn : List ℕ) (cl sl one zero : ℕ) (cv sv : ℤ) (M : ℕ) : Prop where
  coef : CoefOK P.su cs sn cv sv M
  cl : Row P cl (fun _ => cv)
  sl : Row P sl (fun _ => sv)
  one : Row P one (fun _ => 2 ^ P.su)
  zero : Row P zero (fun _ => 0)
set_option maxRecDepth 10000 in
theorem powers_row (hP : P.Good) {cs sn : List ℕ} {cl sl one zero : ℕ} {cv sv : ℤ} {M : ℕ} (h : RowsOK P cs sn cl sl one zero cv sv M) {w : ℕ} {W : ℕ → ℤ}
    (hw : Row P w W) (hW : ∀ l < P.c, |(W l : ℝ) / 2 ^ P.su| ≤ 907 / 1000) :
    ∀ k < 5, Row P ((powers P.con cs sn cl sl one zero w).re.getD k 0) (fun l => (powI P.su cs sn cv sv (W l) k).1) ∧
      Row P ((powers P.con cs sn cl sl one zero w).im.getD k 0) (fun l => (powI P.su cs sn cv sv (W l) k).2) := by
  have hs := hP.su_lo
  have co := h.coef
  have sw := fun l hl => (w_sml hs (hW l hl)).1
  have sT := fun l hl => (w_sml hs (hW l hl)).2
  have ht := mulD_row hP hw hw sw sw
  have c0 : Row P (horner P.con (mulD P.con w w) cs cl) (fun l => (lev P.su cs sn cv sv (W l) 0).1) :=
    horner_row hP ht sT h.cl cs fun k hk l hl => horner_sml aC_anti aC_nonneg aC_le hs (hW l hl) cs co.cs' co.cl' hk
  have g0 : Row P (horner P.con (mulD P.con w w) sn sl) (fun l => hornerI P.su (mI P.su (W l) (W l)) sn sv) :=
    horner_row hP ht sT h.sl sn fun k hk l hl => horner_sml aS_anti aS_nonneg aS_le hs (hW l hl) sn co.sn' co.sl' hk
  have s0 : Row P (mulD P.con w (horner P.con (mulD P.con w w) sn sl)) (fun l => (lev P.su cs sn cv sv (W l) 0).2) :=
    mulD_row hP hw g0 sw fun l hl => by simpa using horner_sml aS_anti aS_nonneg aS_le hs (hW l hl) sn co.sn' co.sl' (Nat.zero_le _)
  have step : ∀ {x y k : ℕ}, k < 5 → Row P x (fun l => (lev P.su cs sn cv sv (W l) k).1) → Row P y (fun l => (lev P.su cs sn cv sv (W l) k).2) →
      Row P (dblC P.con y) (fun l => (lev P.su cs sn cv sv (W l) (k + 1)).1) ∧ Row P (dblS P.con y x) (fun l => (lev P.su cs sn cv sv (W l) (k + 1)).2) := by
    intro x y k hk hx hy
    exact ⟨dblC_row hP hy fun l hl => (lev_sml co (hW l hl) hk.le).2,
      dblS_row hP hy hx (fun l hl => (lev_sml co (hW l hl) hk.le).2) (fun l hl => (lev_sml co (hW l hl) hk.le).1) fun l hl => (lev_sml co (hW l hl) (k := k + 1) hk).2⟩
  obtain ⟨c1, s1⟩ := step (by norm_num) c0 s0
  obtain ⟨c2, s2⟩ := step (by norm_num) c1 s1
  obtain ⟨c3, s3⟩ := step (by norm_num) c2 s2
  obtain ⟨c4, s4⟩ := step (by norm_num) c3 s3
  obtain ⟨c5, s5⟩ := step (by norm_num) c4 s4
  have b3 := fun l hl => lev_sml co (hW l hl) (k := 3) (by norm_num)
  have b4 := fun l hl => lev_sml co (hW l hl) (k := 4) (by norm_num)
  have b6 := fun l hl => pow_sml co (hW l hl) (k := 3) (by norm_num)
  intro k hk
  interval_cases k
  · exact ⟨h.one, h.zero⟩
  · exact ⟨c3, s3⟩
  · exact ⟨c4, s4⟩
  · exact ⟨cubC_row hP c4 c3 s4 s3 (fun l hl => (b4 l hl).1) (fun l hl => (b3 l hl).1) (fun l hl => (b4 l hl).2) (fun l hl => (b3 l hl).2) fun l hl => (b6 l hl).1,
      cubS_row hP c4 s3 s4 c3 (fun l hl => (b4 l hl).1) (fun l hl => (b3 l hl).2) (fun l hl => (b4 l hl).2) (fun l hl => (b3 l hl).1) fun l hl => (b6 l hl).2⟩
  · exact ⟨c5, s5⟩
end
end E99Hoop.PairCert.Tab
end

section -- E99Hoop.Cert.TestBase
namespace E99Hoop.PairCert
theorem sum_cast (l : List ℕ) : ((l.sum : ℕ) : ℤ) = ∑ p ∈ Finset.range l.length, ((l.getD p 0 : ℕ) : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [Nat.cast_add, ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
theorem getD_map' {α β : Type} (f : α → β) (l : List α) (p : ℕ) (d : α) (d' : β) (h : p < l.length) : (l.map f).getD p d' = f (l.getD p d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
theorem getD_zipWith' {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) (p : ℕ) (a : α) (b : β) (d : γ) (h : p < l.length) (h' : p < m.length) :
    (List.zipWith f l m).getD p d = f (l.getD p a) (m.getD p b) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h']
theorem sum_pack {w n k X : ℕ} {x : ℕ → ℕ} {G : ℕ → ℕ → ℤ} (hX : (X : ℤ) = ∑ i ∈ Finset.range k, (x i : ℤ)) (h : ∀ i < k, IsPack w n (x i) (G i)) :
    IsPack w n X (fun D => ∑ i ∈ Finset.range k, G i D) := by
  unfold IsPack at h ⊢
  rw [hX, Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi), Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => by rw [Finset.sum_mul]
theorem land_top {a b T : ℕ} (h : (a &&& b) &&& T = T) : a &&& T = T ∧ b &&& T = T := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;> have h1 := congrArg (fun z : ℕ => z.testBit i) h <;>
    simp only [Nat.testBit_and] at h1 ⊢ <;> revert h1 <;> cases a.testBit i <;> cases b.testBit i <;> cases T.testBit i <;> simp
theorem tested {F N M z : ℕ} {g e : ℕ → ℤ} (hF : 0 < F) (hM : M ≤ N) (h : IsPack F N z g) (hg : ∀ D < N, g D = 2 ^ (F - 1) + e D)
    (hb : ∀ D < N, -(2 ^ (F - 1)) ≤ e D ∧ e D < 2 ^ (F - 1)) (ht : z &&& (2 ^ (F - 1) * rep F M) = 2 ^ (F - 1) * rep F M) : ∀ D < M, 0 ≤ e D := by
  intro D hD
  have h2 : (2 : ℤ) ^ F = 2 * 2 ^ (F - 1) := by
    conv_lhs => rw [show F = (F - 1) + 1 by omega]
    rw [pow_succ]; ring
  have h3 := h.top_test hF (fun i hi => by rw [hg i hi]; have := hb i hi; linarith [this.1]) (fun i hi => by rw [hg i hi, h2]; have := hb i hi; linarith [this.2]) hM ht D hD
  rw [hg D (by omega)] at h3
  linarith
theorem test_or (K : Con) (t t1 t6 w : ℕ) (h : test K t t1 t6 w = true) : quick K t1 t6 w = true ∨ full K t w = true := by
  have h' : @Bool.rec (fun _ => Bool) (full K t w) true (quick K t1 t6 w) = true := h
  cases hq : quick K t1 t6 w
  · rw [hq] at h'; exact Or.inr h'
  · exact Or.inl rfl
section
variable {P : Par} (hP : P.Good) {t w : ℕ} {W : ℕ → ℤ} (hw : IsPack P.F (48 * (P.n + 3)) w W) (h0 : ∀ D < 48 * (P.n + 3), 0 ≤ W D)
  (h1 : ∀ D < 48 * (P.n + 3), W D ≤ 2 * (P.k0 : ℤ)) (ht : t ≤ 2 * P.k0)
include hP in
theorem room : 81 * (2 * (P.k0 : ℤ)) < 2 ^ (P.F - 1) := by exact_mod_cast hP.tests
include hP in
theorem room' : (2 : ℤ) ^ P.F = 2 * 2 ^ (P.F - 1) := by
  have := hP.F_pos
  conv_lhs => rw [show P.F = (P.F - 1) + 1 by omega]
  rw [pow_succ]; ring
include hP hw h0 h1 in
theorem moved (s : ℕ) : ∃ W' : ℕ → ℤ, IsPack P.F (48 * (P.n + 3)) (w >>> (P.F * s)) W' ∧ (∀ D < 48 * (P.n + 3), 0 ≤ W' D ∧ W' D ≤ 2 * (P.k0 : ℤ)) ∧
    ∀ D, D + s < 48 * (P.n + 3) → W' D = W (D + s) := by
  have hr := room hP
  have hr' := room' hP
  refine ⟨_, hw.dropz h0 (fun D hD => by have := h1 D hD; have := h0 D hD; linarith) s, fun D _ => ?_, fun D hD => ?_⟩
  · by_cases h : s + D < 48 * (P.n + 3)
    · simp only [if_pos h]; exact ⟨h0 _ h, h1 _ h⟩
    · simp only [if_neg h]; exact ⟨le_rfl, by positivity⟩
  · simp only [if_pos (show s + D < 48 * (P.n + 3) by omega)]; rw [add_comm]
include hP hw h0 h1 ht in
theorem quick_sound (h : quick P.con (P.con.topA + t * P.con.rA) (P.con.topA + 6 * t * P.con.rA) w = true) :
    ∀ D < 48 * P.n, W D ≤ t ∧ 8 * W (D + 48) - W D - W (D + 96) ≤ 6 * t := by
  have hF := hP.F_pos
  have hr := room hP
  have hr' := room' hP
  have ht' : (t : ℤ) ≤ 2 * (P.k0 : ℤ) := by exact_mod_cast ht
  have ht0 : (0 : ℤ) ≤ t := by positivity
  obtain ⟨W1, p1, b1, e1⟩ := moved hP hw h0 h1 48
  obtain ⟨W2, p2, b2, e2⟩ := moved hP hw h0 h1 96
  have h' : ((P.con.topA + t * P.con.rA - w) &&& (P.con.topA + 6 * t * P.con.rA + w + w >>> (2 * P.con.s48) - 8 * w >>> P.con.s48)) &&& P.con.top = P.con.top :=
    Nat.eq_of_beq_eq_true h
  rw [P.con_s48, show 2 * (48 * P.F) = P.F * 96 by ring, show 48 * P.F = P.F * 48 by ring, P.con_topA, P.con_rA, P.con_top] at h'
  obtain ⟨a1, a2⟩ := land_top h'
  have cA := const_pack hF (48 * (P.n + 3)) (2 ^ (P.F - 1))
  have ct := const_pack hF (48 * (P.n + 3)) t
  have c6 := const_pack hF (48 * (P.n + 3)) (6 * t)
  push_cast at cA ct c6
  have q1 := (cA.add ct).sub hw fun D hD => by have := h0 D hD; have := h1 D hD; linarith
  have q2 := (((cA.add c6).add hw).add p2).sub (p1.smul 8) fun D hD => by
    have := h0 D hD; have := b1 D hD; have := b2 D hD; push_cast; linarith
  have r1 := tested (e := fun D => t - W D) hF (by omega) q1 (fun D _ => by ring) (fun D hD => by have := h0 D hD; have := h1 D hD; constructor <;> linarith) a1
  have r2 := tested (e := fun D => 6 * t + W D + W2 D - 8 * W1 D) hF (by omega) q2 (fun D _ => by push_cast; ring) (fun D hD => by
    have := h0 D hD; have := h1 D hD; have := b1 D hD; have := b2 D hD; constructor <;> linarith) a2
  intro D hD
  have s1 := r1 D hD
  have s2 := r2 D hD
  rw [e1 D (by omega), e2 D (by omega)] at s2
  constructor <;> linarith
include hP hw h0 h1 ht in
theorem full_sound (h : full P.con t w = true) : ∀ D < 48 * P.n, Six t (W D) (W (D + 48)) (W (D + 96)) (W (D + 144)) := by
  have hF := hP.F_pos
  have hr := room hP
  have hr' := room' hP
  have ht' : (t : ℤ) ≤ 2 * (P.k0 : ℤ) := by exact_mod_cast ht
  have ht0 : (0 : ℤ) ≤ t := by positivity
  obtain ⟨W1, p1, b1, e1⟩ := moved hP hw h0 h1 48
  obtain ⟨W2, p2, b2, e2⟩ := moved hP hw h0 h1 96
  obtain ⟨W3, p3, b3, e3⟩ := moved hP hw h0 h1 144
  have h' : ∀ w1 w2 w3 : ℕ, w >>> P.con.s48 = w1 → w >>> (2 * P.con.s48) = w2 → w >>> (3 * P.con.s48) = w3 →
      (((P.con.topA + t * P.con.rA - w) &&& (P.con.topA + 36 * t * P.con.rA + (w + w3) + w - (6 * (w1 + w2) + 27 * w1))) &&&
        ((P.con.topA + 72 * t * P.con.rA + 4 * (w + w3) + w - (27 * (w1 + w2) + 27 * w1)) &&& (P.con.topA + 16 * t * P.con.rA + (w + w3) - 9 * (w1 + w2)))) &&&
      (((P.con.topA + 72 * t * P.con.rA + 4 * (w + w3) + w3 - (27 * (w1 + w2) + 27 * w2)) &&&
        (P.con.topA + 36 * t * P.con.rA + (w + w3) + w3 - (6 * (w1 + w2) + 27 * w2))) &&& P.con.top) = P.con.top := by
    rintro _ _ _ rfl rfl rfl
    exact Nat.eq_of_beq_eq_true h
  have h2 := h' _ _ _ (by rw [P.con_s48, show 48 * P.F = P.F * 48 by ring]) (by rw [P.con_s48, show 2 * (48 * P.F) = P.F * 96 by ring])
    (by rw [P.con_s48, show 3 * (48 * P.F) = P.F * 144 by ring])
  rw [P.con_topA, P.con_rA, P.con_top, ← Nat.and_assoc] at h2
  obtain ⟨a14, a56⟩ := land_top h2
  obtain ⟨a12, a34⟩ := land_top a14
  obtain ⟨a1, a2⟩ := land_top a12
  obtain ⟨a3, a4⟩ := land_top a34
  obtain ⟨a5, a6⟩ := land_top a56
  have cA := const_pack hF (48 * (P.n + 3)) (2 ^ (P.F - 1))
  have c1 := const_pack hF (48 * (P.n + 3)) t
  have c16 := const_pack hF (48 * (P.n + 3)) (16 * t)
  have c36 := const_pack hF (48 * (P.n + 3)) (36 * t)
  have c72 := const_pack hF (48 * (P.n + 3)) (72 * t)
  push_cast at cA c1 c16 c36 c72
  have pA := p1.add p2
  have pS := hw.add p3
  have bd : ∀ D < 48 * (P.n + 3), 0 ≤ W D ∧ W D ≤ 2 * (P.k0 : ℤ) ∧ 0 ≤ W1 D ∧ W1 D ≤ 2 * (P.k0 : ℤ) ∧ 0 ≤ W2 D ∧ W2 D ≤ 2 * (P.k0 : ℤ) ∧ 0 ≤ W3 D ∧
      W3 D ≤ 2 * (P.k0 : ℤ) := fun D hD => ⟨h0 D hD, h1 D hD, (b1 D hD).1, (b1 D hD).2, (b2 D hD).1, (b2 D hD).2, (b3 D hD).1, (b3 D hD).2⟩
  have q1 := (cA.add c1).sub hw fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; linarith
  have q2 := (((cA.add c36).add pS).add hw).sub ((pA.smul 6).add (p1.smul 27)) fun D hD => by
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; push_cast; linarith
  have q3 := (((cA.add c72).add (pS.smul 4)).add hw).sub ((pA.smul 27).add (p1.smul 27)) fun D hD => by
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; push_cast; linarith
  have q4 := ((cA.add c16).add pS).sub (pA.smul 9) fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; push_cast; linarith
  have q5 := (((cA.add c72).add (pS.smul 4)).add p3).sub ((pA.smul 27).add (p2.smul 27)) fun D hD => by
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; push_cast; linarith
  have q6 := (((cA.add c36).add pS).add p3).sub ((pA.smul 6).add (p2.smul 27)) fun D hD => by
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; push_cast; linarith
  have r1 := tested (e := fun D => t - W D) hF (by omega) q1 (fun D _ => by ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a1
  have r2 := tested (e := fun D => 36 * t - (-2 * W D + 33 * W1 D + 6 * W2 D - W3 D)) hF (by omega) q2 (fun D _ => by push_cast; ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a2
  have r3 := tested (e := fun D => 72 * t - (-5 * W D + 54 * W1 D + 27 * W2 D - 4 * W3 D)) hF (by omega) q3 (fun D _ => by push_cast; ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a3
  have r4 := tested (e := fun D => 16 * t - (-W D + 9 * W1 D + 9 * W2 D - W3 D)) hF (by omega) q4 (fun D _ => by push_cast; ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a4
  have r5 := tested (e := fun D => 72 * t - (-4 * W D + 27 * W1 D + 54 * W2 D - 5 * W3 D)) hF (by omega) q5 (fun D _ => by push_cast; ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a5
  have r6 := tested (e := fun D => 36 * t - (-W D + 6 * W1 D + 33 * W2 D - 2 * W3 D)) hF (by omega) q6 (fun D _ => by push_cast; ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a6
  intro D hD
  have s1 := r1 D hD
  have s2 := r2 D hD
  have s3 := r3 D hD
  have s4 := r4 D hD
  have s5 := r5 D hD
  have s6 := r6 D hD
  rw [e1 D (by omega), e2 D (by omega), e3 D (by omega)] at s2 s3 s4 s5 s6
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
end
theorem test_six {P : Par} (hP : P.Good) {t w : ℕ} (V : ℕ → ℕ → ℤ) (hw : IsPack P.F (48 * (P.n + 3)) w (fun D => V (D % 48) (D / 48 % P.n) + P.k0))
    (hV : ∀ y < 48, ∀ j < P.n, |V y j| ≤ P.k0) (ht : t ≤ 2 * P.k0)
    (h : test P.con t (P.con.topA + t * P.con.rA) (P.con.topA + 6 * t * P.con.rA) w = true) :
    ∀ y < 48, ∀ j < P.n, Six ((t : ℤ) - P.k0) (V y j) (V y ((j + 1) % P.n)) (V y ((j + 2) % P.n)) (V y ((j + 3) % P.n)) := by
  have hn := hP.n_pos
  have b : ∀ D : ℕ, 0 ≤ V (D % 48) (D / 48 % P.n) + P.k0 ∧ V (D % 48) (D / 48 % P.n) + P.k0 ≤ 2 * (P.k0 : ℤ) := fun D => by
    have := abs_le.1 (hV (D % 48) (Nat.mod_lt _ (by norm_num)) (D / 48 % P.n) (Nat.mod_lt _ hn))
    constructor <;> linarith [this.1, this.2]
  have dig : ∀ y < 48, ∀ j k : ℕ, V ((48 * j + y + 48 * k) % 48) ((48 * j + y + 48 * k) / 48 % P.n) = V y ((j + k) % P.n) := fun y hy j k => by
    rw [show (48 * j + y + 48 * k) % 48 = y by omega, show (48 * j + y + 48 * k) / 48 = j + k by omega]
  have dig0 : ∀ y < 48, ∀ j < P.n, V ((48 * j + y) % 48) ((48 * j + y) / 48 % P.n) = V y j := fun y hy j hj => by
    have := dig y hy j 0
    rwa [mul_zero, add_zero, add_zero, Nat.mod_eq_of_lt hj] at this
  intro y hy j hj
  rcases test_or _ _ _ _ _ h with hq | hf
  · have q := quick_sound hP hw (fun D _ => (b D).1) (fun D _ => (b D).2) ht hq
    have q' : ∀ i < P.n, V y i + P.k0 ≤ t ∧ 8 * (V y ((i + 1) % P.n) + P.k0) - (V y i + P.k0) - (V y ((i + 2) % P.n) + P.k0) ≤ 6 * t := fun i hi => by
      have := q (48 * i + y) (by omega)
      have e1 := dig y hy i 1
      have e2 := dig y hy i 2
      simp only [mul_one, show 48 * 2 = 96 from rfl] at e1 e2
      simpa only [dig0 y hy i hi, e1, e2] using this
    have m : ∀ k : ℕ, (j + k) % P.n < P.n := fun k => Nat.mod_lt _ hn
    have a0 := q' j hj
    have a1 := q' _ (m 1)
    have a2 := (q' _ (m 2)).1
    have a3 := (q' _ (m 3)).1
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] at a1
    obtain ⟨a0, c0⟩ := a0
    obtain ⟨a1, c1⟩ := a1
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have q := full_sound hP hw (fun D _ => (b D).1) (fun D _ => (b D).2) ht hf (48 * j + y) (by omega)
    have e1 := dig y hy j 1
    have e2 := dig y hy j 2
    have e3 := dig y hy j 3
    simp only [mul_one, show 48 * 2 = 96 from rfl, show 48 * 3 = 144 from rfl] at e1 e2 e3
    simp only [dig0 y hy j hj, e1, e2, e3] at q
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := q
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.XCorner
namespace E99Hoop.PairCert
def NodeOK (P : Par) (nd : Node) : Prop := nd.r < P.mm ∧ ∃ s < P.n, nd.s = P.F * s
structure CornerFine (P : Par) (C : Corner) : Prop extends CornerGood P C where
  wt8 : 8 * (C.pos.map Node.w).sum ≤ 21 * 2 ^ P.sw
theorem Par.Good.nn_eq {P : Par} (h : P.Good) : P.nn = P.mm * P.n := (Nat.div_mul_cancel h.nodes).symm
theorem Par.Good.nn_pos {P : Par} (_ : P.Good) : 0 < P.nn := by unfold Par.nn; positivity
theorem Par.Good.mm_pos {P : Par} (h : P.Good) : 0 < P.mm := by
  have h1 : 0 < P.mm * P.n := h.nn_eq ▸ h.nn_pos
  exact Nat.pos_of_mul_pos_right h1
theorem Par.Good.st_eq {P : Par} (h : P.Good) : P.st * P.n = 12582912 := by
  have h1 : P.st * P.n = 12 * 2 ^ 20 := Nat.div_mul_cancel h.turns
  rw [h1]; norm_num
theorem nodeAt_ok {P : Par} (h : P.Good) (i w : ℕ) : NodeOK P (nodeAt P.con i w) ∧ (nodeAt P.con i w).w = w := by
  refine ⟨⟨Nat.mod_lt _ h.mm_pos, (i % P.nn) / P.mm, ?_, rfl⟩, rfl⟩
  apply Nat.div_lt_of_lt_mul
  rw [← h.nn_eq]
  exact Nat.mod_lt _ h.nn_pos
theorem weights_arith (A S D t : ℕ) (hA : 0 < A) (hS : A * S = D ^ 3) (ht : t ≤ D) :
    (D + t) * t * (2 * D - t) / (2 * A) ≤ S + (t * (D - t) * (2 * D - t) / (6 * A) + 1) + ((D + t) * t * (D - t) / (6 * A) + 1) ∧
      8 * ((t * (D - t) * (2 * D - t) / (6 * A) + 1) + ((D + t) * t * (D - t) / (6 * A) + 1)) ≤ S + 16 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, D = t + d := ⟨D - t, by omega⟩
  have e1 : t + d - t = d := by omega
  have e2 : 2 * (t + d) - t = t + 2 * d := by omega
  rw [e1, e2]
  set M0 : ℕ := t * d * (t + 2 * d) with hM0
  set M3 : ℕ := (t + d + t) * t * d with hM3
  set M2 : ℕ := (t + d + t) * t * (t + 2 * d) with hM2
  have a0 : 6 * A * (M0 / (6 * A)) ≤ M0 := Nat.mul_div_le _ _
  have a3 : 6 * A * (M3 / (6 * A)) ≤ M3 := Nat.mul_div_le _ _
  have a2 : 2 * A * (M2 / (2 * A)) ≤ M2 := Nat.mul_div_le _ _
  have b0 : M0 < 6 * A * (M0 / (6 * A) + 1) := Nat.lt_mul_div_succ _ (by omega)
  have b3 : M3 < 6 * A * (M3 / (6 * A) + 1) := Nat.lt_mul_div_succ _ (by omega)
  have k1 : 3 * M2 ≤ 6 * (A * S) + M0 + M3 := by
    rw [hS, hM0, hM3, hM2]
    have : 6 * (t + d) ^ 3 + t * d * (t + 2 * d) + (t + d + t) * t * d = 3 * ((t + d + t) * t * (t + 2 * d)) + 3 * (d * (t + d + t) * (t + 2 * d)) := by ring
    omega
  have k2 : 4 * (M0 + M3) ≤ 3 * (A * S) := by
    rw [hS, hM0, hM3]
    zify
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ t + d by positivity) (sq_nonneg ((t : ℤ) - d))]
  constructor
  · refine le_of_mul_le_mul_left (a := 6 * A) ?_ (by omega)
    calc 6 * A * (M2 / (2 * A)) = 3 * (2 * A * (M2 / (2 * A))) := by ring
      _ ≤ 3 * M2 := Nat.mul_le_mul_left 3 a2
      _ ≤ 6 * (A * S) + M0 + M3 := k1
      _ ≤ 6 * (A * S) + 6 * A * (M0 / (6 * A) + 1) + 6 * A * (M3 / (6 * A) + 1) := by omega
      _ = 6 * A * (S + (M0 / (6 * A) + 1) + (M3 / (6 * A) + 1)) := by ring
  · have : 8 * (M0 / (6 * A) + M3 / (6 * A)) ≤ S := by
      refine le_of_mul_le_mul_left (a := 6 * A) ?_ (by omega)
      calc 6 * A * (8 * (M0 / (6 * A) + M3 / (6 * A))) = 8 * (6 * A * (M0 / (6 * A)) + 6 * A * (M3 / (6 * A))) := by ring
        _ ≤ 8 * (M0 + M3) := by omega
        _ ≤ 6 * (A * S) := by omega
        _ = 6 * A * S := by ring
    omega
theorem interp_ok {P : Par} (h : P.Good) (β : ℕ) :
    (∀ nd ∈ (interp P.con β).1, NodeOK P nd) ∧ (∀ nd ∈ (interp P.con β).2, NodeOK P nd) ∧
      ((interp P.con β).1.map Node.w).sum = 2 ^ P.sw + ((interp P.con β).2.map Node.w).sum ∧ 8 * ((interp P.con β).2.map Node.w).sum ≤ 2 ^ P.sw + 16 := by
  have hD : β % 2 ^ P.tau ≤ 2 ^ P.tau := (Nat.mod_lt _ (by positivity)).le
  have hS : 2 ^ (3 * P.tau - P.sw) * 2 ^ P.sw = (2 ^ P.tau) ^ 3 := by
    rw [← pow_add, ← pow_mul]; congr 1; have := h.tau_sw; omega
  obtain ⟨w1, w2⟩ := weights_arith (2 ^ (3 * P.tau - P.sw)) (2 ^ P.sw) (2 ^ P.tau) (β % 2 ^ P.tau) (by positivity) hS hD
  set u2 : ℕ := (2 ^ P.tau + β % 2 ^ P.tau) * (β % 2 ^ P.tau) * (2 * 2 ^ P.tau - β % 2 ^ P.tau) / (2 * 2 ^ (3 * P.tau - P.sw)) with hu2
  set u0 : ℕ := β % 2 ^ P.tau * (2 ^ P.tau - β % 2 ^ P.tau) * (2 * 2 ^ P.tau - β % 2 ^ P.tau) / (6 * 2 ^ (3 * P.tau - P.sw)) + 1 with hu0
  set u3 : ℕ := (2 ^ P.tau + β % 2 ^ P.tau) * (β % 2 ^ P.tau) * (2 ^ P.tau - β % 2 ^ P.tau) / (6 * 2 ^ (3 * P.tau - P.sw)) + 1 with hu3
  have key : ∃ i0 i1 i2 i3 : ℕ, interp P.con β = ([nodeAt P.con i1 (2 ^ P.sw + u0 + u3 - u2), nodeAt P.con i2 u2], [nodeAt P.con i0 u0, nodeAt P.con i3 u3]) :=
    ⟨_, _, _, _, rfl⟩
  obtain ⟨i0, i1, i2, i3, hk⟩ := key
  rw [hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nd hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl
    · exact (nodeAt_ok h _ _).1
    · exact (nodeAt_ok h _ _).1
  · intro nd hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl
    · exact (nodeAt_ok h _ _).1
    · exact (nodeAt_ok h _ _).1
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (nodeAt_ok h _ _).2]
    omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (nodeAt_ok h _ _).2]
    omega
theorem cornerOf_fine {P : Par} (h : P.Good) (pos Al Bl Ac Bc e' : ℕ) (hpos : pos < 12582912) :
    CornerFine P (cornerOf P.con pos Al Bl Ac Bc e') ∧ (cornerOf P.con pos Al Bl Ac Bc e').e = e' := by
  have key : ∃ x1 x2 x3 x4 : ℕ, cornerOf P.con pos Al Bl Ac Bc e' =
      Corner.mk (appL (interp P.con x1).1 (appL (interp P.con x2).1 (appL (interp P.con x3).2 (interp P.con x4).2)))
        (appL (interp P.con x1).2 (appL (interp P.con x2).2 (appL (interp P.con x3).1 (interp P.con x4).1))) e' (pos / P.st) := ⟨_, _, _, _, rfl⟩
  obtain ⟨x1, x2, x3, x4, hk⟩ := key
  rw [hk]
  refine ⟨?_, rfl⟩
  obtain ⟨a1, b1, c1, d1⟩ := interp_ok h x1
  obtain ⟨a2, b2, c2, d2⟩ := interp_ok h x2
  obtain ⟨a3, b3, c3, d3⟩ := interp_ok h x3
  obtain ⟨a4, b4, c4, d4⟩ := interp_ok h x4
  have hsw : 1024 ≤ 2 ^ P.sw := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ P.sw := Nat.pow_le_pow_right (by norm_num) h.sw_lo
  have hrot : pos / P.st < P.n := by
    apply Nat.div_lt_of_lt_mul
    rw [h.st_eq]; exact hpos
  simp only [appL_eq]
  refine ⟨⟨?_, ?_, ?_, ?_, hrot⟩, ?_⟩
  · intro nd hnd
    simp only [List.mem_append] at hnd
    rcases hnd with hh | hh | hh | hh
    · exact a1 nd hh
    · exact a2 nd hh
    · exact b3 nd hh
    · exact b4 nd hh
  · intro nd hnd
    simp only [List.mem_append] at hnd
    rcases hnd with hh | hh | hh | hh
    · exact b1 nd hh
    · exact b2 nd hh
    · exact a3 nd hh
    · exact a4 nd hh
  · simp only [List.map_append, List.sum_append]; omega
  · simp only [List.map_append, List.sum_append]; omega
  · simp only [List.map_append, List.sum_append]; omega
theorem corners_fine {P : Par} (h : P.Good) (a : ℕ) (offs : List Off) (s : Shape) (hs : ShapeFits P a offs s) :
    ∃ C0 C1 C2 : Corner, corners P.con a s = [C0, C1, C2] ∧ (∀ C ∈ corners P.con a s, CornerFine P C ∧ C.e < offs.length) := by
  obtain ⟨_, _, _, _, h2, h3, h0⟩ := hs
  refine ⟨_, _, _, rfl, ?_⟩
  intro C hC
  have hC' := hC
  change C ∈ [_, _, _] at hC'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC'
  rcases hC' with rfl | rfl | rfl
  · have q := cornerOf_fine h 0 (6291456 - (1048576 + a + s.b1 + (1048576 + a + s.b2))) s.B3 (1048576 + a + s.b2) s.B2 0 (by norm_num)
    exact ⟨q.1, h0⟩
  · have q := cornerOf_fine h (2 * (6291456 - (1048576 + a + s.b1 + (1048576 + a + s.b2))) % 12582912) (1048576 + a + s.b1) s.B1
      (6291456 - (1048576 + a + s.b1 + (1048576 + a + s.b2))) s.B3 s.e2 (Nat.mod_lt _ (by norm_num))
    exact ⟨q.1, h2⟩
  · have q := cornerOf_fine h (2 * (6291456 - (1048576 + a + s.b1 + (1048576 + a + s.b2)) + (1048576 + a + s.b1)) % 12582912) (1048576 + a + s.b2) s.B2
      (1048576 + a + s.b1) s.B1 s.e3 (Nat.mod_lt _ (by norm_num))
    exact ⟨q.1, h3⟩
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.Spec2
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
structure Sh where
  a : ℕ
  u : ℕ
  v : ℕ
  m : ℕ
deriving DecidableEq, Repr
def Sh.Holds (ws : List WaveCoef) (C : StepConst) (s : Sh) : Prop := GridMargin ws C s.a s.u s.v ((s.m : ℝ) / 2 ^ 60)
def shs (g : Group) (ms : List ℕ) : List Sh := List.zipWith (fun (s : Shape) (m : ℕ) => ⟨g.a, s.b1, s.b2, m⟩) g.shapes ms
structure TabOK (T : List IntWave) (C : StepConst) (P : Par) (G : Glob) (circ : Circ) (xs : List XRow) (eT gs : ℝ) (rest : ℕ) : Prop where
  good : P.Good
  groups : G.groups = wavesOf (groupsW T)
  pow : ∃ M : ℕ, PowOK P G M
  tab : ∃ td : Dig, CircHolds P G.groups circ td ∧ CircBd P G.groups td ∧ CircOK P (groupsW T) td
  gsum : ∀ i : ℕ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ gs
  pos : ∃ ct sn : ℕ → ℤ, TrigHolds P G.tr ct sn ∧ TrigBd P ct sn ∧ TrigOK P ct sn eT ∧ (∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) ∧ ∀ x < 25, ∃ xr ∈ xs, XHolds P xr ct sn x
  eT_mem : 0 ≤ eT ∧ eT ≤ 1
  gs_mem : 0 ≤ gs ∧ gs ≤ 1
  EE_le : (2560 : ℝ) ≤ 2 ^ P.su / 1000
  rest_ok : 5 / 4 * (ErrBound P 2560 eT gs (groupsW T).flatten.length + 6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 6 * (1.1 * C.a10 + C.c01) * fine P 1) ≤ (rest : ℝ) / 2 ^ 60
def GroupSound : Prop :=
  ∀ (T : List IntWave) (C : StepConst) (cn : KConst) (P : Par) (G : Glob) (circ : Circ) (xs : List XRow) (eT gs : ℝ) (rest rho : ℕ) (g : Group) (ms : List ℕ),
    (T = tableR ∨ T = tableA) → StepBounds (T.map IntWave.toCoef) C → cn.Is C → TabOK T C P G circ xs eT gs rest →
    groupOK P.con G circ xs g = true → realOK P cn rest rho g ms = true → ∀ s ∈ shs g ms, s.Holds (T.map IntWave.toCoef) C
theorem Sh.Holds.mono {ws : List WaveCoef} {C : StepConst} {a u v m m' : ℕ} (h : Sh.Holds ws C ⟨a, u, v, m⟩) (hm : m' ≤ m) : Sh.Holds ws C ⟨a, u, v, m'⟩ := by
  obtain ⟨n, c, hn, hg, hc⟩ := h
  refine ⟨n, c, hn, hg, hc.trans ?_⟩
  have : (m' : ℝ) ≤ m := by exact_mod_cast hm
  have : (m' : ℝ) / 2 ^ 60 ≤ (m : ℝ) / 2 ^ 60 := by gcongr
  simpa using neg_le_neg this
end
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.Trig
open Real
namespace E99Hoop.PairCert
noncomputable section
def uu : ℝ := 1 / 2 ^ 160
theorem uu_pos : 0 < uu := by unfold uu; positivity
theorem uu_small : uu ≤ 1 / 2 ^ 30 := by
  unfold uu
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
theorem uu_mul : uu * 2 ^ 160 = 1 := by unfold uu; field_simp
def cv (w : Cs) : ℂ := ⟨w.c * uu, w.s * uu⟩
def zz (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩
theorem zz_mul (a b : ℝ) : zz a * zz b = zz (a + b) := by
  apply Complex.ext
  · simp [zz, Real.cos_add]
  · simp only [zz, Real.sin_add, Complex.mul_im]; ring
theorem norm_zz (a : ℝ) : ‖zz a‖ = 1 := by
  have h : ‖zz a‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [zz]
    nlinarith [Real.sin_sq_add_cos_sq a]
  nlinarith [norm_nonneg (zz a), sq_nonneg (‖zz a‖ - 1)]
theorem norm_le_parts {a b : ℂ} {e : ℝ} (he : 0 ≤ e) (h1 : |a.re| ≤ |b.re| + e) (h2 : |a.im| ≤ |b.im| + e) : ‖a‖ ≤ ‖b‖ + 2 * e := by
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  have ha : ‖a‖ ^ 2 = |a.re| ^ 2 + |a.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have hb : ‖b‖ ^ 2 = |b.re| ^ 2 + |b.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have h3 := Complex.abs_re_le_norm b
  have h4 := Complex.abs_im_le_norm b
  have h5 : |a.re| ^ 2 ≤ (|b.re| + e) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h6 : |a.im| ^ 2 ≤ (|b.im| + e) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h7 : e * |b.re| ≤ e * ‖b‖ := mul_le_mul_of_nonneg_left h3 he
  have h8 : e * |b.im| ≤ e * ‖b‖ := mul_le_mul_of_nonneg_left h4 he
  nlinarith [sq_nonneg e]
set_option maxRecDepth 20000 in
theorem shift_err (X : ℕ) : (X : ℝ) * uu * uu - uu ≤ ((X >>> 160 : ℕ) : ℝ) * uu ∧ ((X >>> 160 : ℕ) : ℝ) * uu ≤ (X : ℝ) * uu * uu := by
  have hu := uu_pos
  rw [Nat.shiftRight_eq_div_pow]
  have h1 : ((X / 2 ^ 160 : ℕ) : ℝ) ≤ X * uu := by
    have := @Nat.cast_div_le ℝ _ _ _ X (2 ^ 160)
    refine this.trans (le_of_eq ?_)
    unfold uu
    push_cast
    ring
  have h2 : (X : ℝ) * uu < ((X / 2 ^ 160 : ℕ) : ℝ) + 1 := by
    have h3 : X < (X / 2 ^ 160 + 1) * 2 ^ 160 := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
    have h4 : (X : ℝ) < (((X / 2 ^ 160 : ℕ) : ℝ) + 1) * 2 ^ 160 := by exact_mod_cast h3
    calc (X : ℝ) * uu < (((X / 2 ^ 160 : ℕ) : ℝ) + 1) * 2 ^ 160 * uu := mul_lt_mul_of_pos_right h4 hu
      _ = _ := by rw [mul_assoc, mul_comm (2 ^ 160 : ℝ) uu, uu_mul, mul_one]
  constructor
  · nlinarith
  · nlinarith
theorem sub_cast (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.2 (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (sub_nonpos.2 (by exact_mod_cast h)), Nat.cast_zero]
theorem mul_err {w t a b : ℂ} {E F : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hw : ‖w - a‖ ≤ E) (ht : ‖t - b‖ ≤ F) : ‖w * t - a * b‖ ≤ E * (1 + F) + F := by
  have h1 : w * t - a * b = (w - a) * t + a * (t - b) := by ring
  have h2 : ‖t‖ ≤ 1 + F := by
    calc ‖t‖ = ‖b + (t - b)‖ := by ring_nf
      _ ≤ ‖b‖ + ‖t - b‖ := norm_add_le _ _
      _ ≤ 1 + F := by rw [hb]; linarith
  have h3 : 0 ≤ E := (norm_nonneg _).trans hw
  rw [h1]
  calc _ ≤ ‖w - a‖ * ‖t‖ + ‖a‖ * ‖t - b‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul]
    _ ≤ E * (1 + F) + F := by
        rw [ha, one_mul]
        exact add_le_add (mul_le_mul hw h2 (norm_nonneg _) h3) ht
set_option maxRecDepth 20000 in
theorem rotC_err {t w : Cs} {θ φ E : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (hs : φ + θ ≤ π / 2) (hw : ‖cv w - zz φ‖ ≤ E) (ht : ‖cv t - zz θ‖ ≤ 5 * uu) (hE : E ≤ 4096 * uu) :
    ‖cv (rotC t w) - zz (φ + θ)‖ ≤ E + 8 * uu := by
  have hu := uu_pos
  have hu' := uu_small
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hw
  have h1 := mul_err (norm_zz φ) (norm_zz θ) hw ht
  rw [zz_mul] at h1
  have hc : 0 ≤ Real.cos (φ + θ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hs
  have key : ‖cv (rotC t w) - zz (φ + θ)‖ ≤ ‖cv w * cv t - zz (φ + θ)‖ + 2 * uu := by
    apply norm_le_parts hu.le
    · have h2 := shift_err (w.c * t.c - w.s * t.s)
      rw [sub_cast] at h2
      have e1 : (cv (rotC t w) - zz (φ + θ)).re = (((w.c * t.c - w.s * t.s) >>> 160 : ℕ) : ℝ) * uu - Real.cos (φ + θ) := rfl
      have e2 : (cv w * cv t - zz (φ + θ)).re = (((w.c * t.c : ℕ) : ℝ) - ((w.s * t.s : ℕ) : ℝ)) * uu * uu - Real.cos (φ + θ) := by
        simp only [cv, zz, Complex.sub_re, Complex.mul_re]
        push_cast
        ring
      rw [e1, e2]
      set Y : ℝ := ((w.c * t.c : ℕ) : ℝ) - ((w.s * t.s : ℕ) : ℝ)
      set Z : ℝ := (((w.c * t.c - w.s * t.s) >>> 160 : ℕ) : ℝ) * uu
      have hZ : 0 ≤ Z := by positivity
      rcases le_total 0 Y with h | h
      · rw [max_eq_left h] at h2
        have e3 : Z - Real.cos (φ + θ) = (Y * uu * uu - Real.cos (φ + θ)) + (Z - Y * uu * uu) := by ring
        rw [e3]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_le]
        constructor <;> linarith [h2.1, h2.2]
      · rw [max_eq_right h] at h2
        have h3 : Z = 0 := le_antisymm (by simpa using h2.2) hZ
        have h4 : Y * uu * uu ≤ 0 := by
          have := mul_nonneg hu.le hu.le
          nlinarith
        rw [h3, zero_sub, abs_neg, abs_of_nonneg hc, abs_of_nonpos (by linarith)]
        linarith
    · have h2 := shift_err (w.s * t.c + w.c * t.s)
      have e1 : (cv (rotC t w) - zz (φ + θ)).im = (((w.s * t.c + w.c * t.s) >>> 160 : ℕ) : ℝ) * uu - Real.sin (φ + θ) := rfl
      have e2 : (cv w * cv t - zz (φ + θ)).im = ((w.s * t.c + w.c * t.s : ℕ) : ℝ) * uu * uu - Real.sin (φ + θ) := by
        simp only [cv, zz, Complex.sub_im, Complex.mul_im]
        push_cast
        ring
      rw [e1, e2]
      set Y : ℝ := ((w.s * t.c + w.c * t.s : ℕ) : ℝ)
      set Z : ℝ := (((w.s * t.c + w.c * t.s) >>> 160 : ℕ) : ℝ) * uu
      have e3 : Z - Real.sin (φ + θ) = (Y * uu * uu - Real.sin (φ + θ)) + (Z - Y * uu * uu) := by ring
      rw [e3]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
  have h5 : E * (5 * uu) ≤ uu := by
    have : E * (5 * uu) ≤ 4096 * uu * (5 * uu) := mul_le_mul_of_nonneg_right hE (by positivity)
    nlinarith
  linarith
def halfOK (t t' : Cs) : Bool :=
  decide (t.c ^ 2 ≤ t.s ^ 2 + 2 ^ 160 * t'.c + 2 ^ 161) && decide (t.s ^ 2 + 2 ^ 160 * t'.c ≤ t.c ^ 2 + 2 ^ 161) &&
    (decide (2 * t.c * t.s ≤ 2 ^ 160 * t'.s + 2 ^ 161) && decide (2 ^ 160 * t'.s ≤ 2 * t.c * t.s + 2 ^ 161)) && decide (85 * 2 ^ 160 ≤ 100 * t.c)
def lastOK (t : Cs) : Bool := decide (t.c = 2 ^ 159) && (decide (4 * t.s ^ 2 ≤ 3 * 2 ^ 320) && decide (3 * 2 ^ 320 ≤ 4 * (t.s + 2) ^ 2))
def tabChk : List Cs → Bool
  | [] => true
  | [t] => lastOK t
  | t :: t' :: l => halfOK t t' && tabChk (t' :: l)
theorem csTab_chk : tabChk csTab = true := by decide +kernel
theorem csTab_len : csTab.length = 64 := by decide +kernel
def TabGood : List Cs → ℝ → Prop
  | [], _ => True
  | t :: l, θ => ‖cv t - zz θ‖ ≤ 5 * uu ∧ TabGood l (2 * θ)
set_option maxRecDepth 20000 in
theorem last_err {t : Cs} (h : lastOK t = true) : ‖cv t - zz (π / 3)‖ ≤ 5 * uu := by
  have hu := uu_pos
  simp only [lastOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have e0 : (2 : ℝ) ^ 320 * uu ^ 2 = 1 := by
    have := uu_mul
    rw [show (320 : ℕ) = 160 + 160 by norm_num, pow_add]
    generalize (2 : ℝ) ^ 160 = q at this ⊢
    calc q * q * uu ^ 2 = (uu * q) ^ 2 := by ring
      _ = 1 := by rw [this]; norm_num
  have h2' : 4 * ((t.s : ℝ) * uu) ^ 2 ≤ 3 := by
    have h : 4 * (t.s : ℝ) ^ 2 ≤ 3 * 2 ^ 320 := by exact_mod_cast h2
    clear h1 h2 h3
    generalize (2 : ℝ) ^ 320 = q at e0 h
    calc 4 * ((t.s : ℝ) * uu) ^ 2 = 4 * (t.s : ℝ) ^ 2 * uu ^ 2 := by ring
      _ ≤ 3 * q * uu ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg uu)
      _ = 3 := by rw [mul_assoc, e0, mul_one]
  have h3' : 3 ≤ 4 * ((t.s : ℝ) * uu + 2 * uu) ^ 2 := by
    have h : 3 * 2 ^ 320 ≤ 4 * ((t.s : ℝ) + 2) ^ 2 := by exact_mod_cast h3
    clear h1 h2 h3
    generalize (2 : ℝ) ^ 320 = q at e0 h
    calc 3 = 3 * q * uu ^ 2 := by rw [mul_assoc, e0, mul_one]
      _ ≤ 4 * ((t.s : ℝ) + 2) ^ 2 * uu ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg uu)
      _ = 4 * ((t.s : ℝ) * uu + 2 * uu) ^ 2 := by ring
  clear h2 h3 e0
  have hs1 : 0 ≤ (t.s : ℝ) * uu := by positivity
  have h4 : (t.s : ℝ) * uu ≤ √3 / 2 := by nlinarith
  have h5 : √3 / 2 ≤ (t.s : ℝ) * uu + 2 * uu := by nlinarith
  have hc : (t.c : ℝ) * uu = 1 / 2 := by
    have h := uu_mul
    have h' : (t.c : ℝ) = 2 ^ 159 := by exact_mod_cast h1
    rw [h']
    rw [show (160 : ℕ) = 159 + 1 by norm_num, pow_succ] at h
    generalize (2 : ℝ) ^ 159 = q at h ⊢
    linarith
  clear h1
  have h6 := @norm_le_parts (cv t - zz (π / 3)) 0 (2 * uu) (by positivity)
    (by simp only [cv, zz, Complex.sub_re, Real.cos_pi_div_three, hc]; simp; positivity)
    (by
      simp only [cv, zz, Complex.sub_im, Real.sin_pi_div_three, Complex.zero_im, abs_zero, zero_add]
      rw [abs_le]
      constructor <;> linarith)
  rw [norm_zero] at h6
  linarith
set_option maxRecDepth 20000 in
theorem half_err {t t' : Cs} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 6) (h : halfOK t t' = true) (ht : ‖cv t' - zz (2 * θ)‖ ≤ 5 * uu) : ‖cv t - zz θ‖ ≤ 5 * uu := by
  have hu := uu_pos
  simp only [halfOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := h
  have e0 : (2 : ℝ) ^ 160 * uu = 1 := by rw [mul_comm]; exact uu_mul
  have uu2 : 0 ≤ uu * uu := by positivity
  have b1 : ((t.c : ℝ) * uu) ^ 2 ≤ ((t.s : ℝ) * uu) ^ 2 + t'.c * uu + 2 * uu := by
    have : (t.c : ℝ) ^ 2 ≤ t.s ^ 2 + 2 ^ 160 * t'.c + 2 ^ 161 := by exact_mod_cast a1
    calc ((t.c : ℝ) * uu) ^ 2 = t.c ^ 2 * (uu * uu) := by ring
      _ ≤ (t.s ^ 2 + 2 ^ 160 * t'.c + 2 ^ 161) * (uu * uu) := mul_le_mul_of_nonneg_right this uu2
      _ = (t.s * uu) ^ 2 + (2 ^ 160 * uu) * (t'.c * uu) + 2 * (2 ^ 160 * uu) * uu := by ring
      _ = _ := by rw [e0]; ring
  have b2 : ((t.s : ℝ) * uu) ^ 2 + t'.c * uu ≤ ((t.c : ℝ) * uu) ^ 2 + 2 * uu := by
    have : (t.s : ℝ) ^ 2 + 2 ^ 160 * t'.c ≤ t.c ^ 2 + 2 ^ 161 := by exact_mod_cast a2
    calc ((t.s : ℝ) * uu) ^ 2 + t'.c * uu = (t.s * uu) ^ 2 + (2 ^ 160 * uu) * (t'.c * uu) := by rw [e0]; ring
      _ = (t.s ^ 2 + 2 ^ 160 * t'.c) * (uu * uu) := by ring
      _ ≤ (t.c ^ 2 + 2 ^ 161) * (uu * uu) := mul_le_mul_of_nonneg_right this uu2
      _ = (t.c * uu) ^ 2 + 2 * (2 ^ 160 * uu) * uu := by ring
      _ = _ := by rw [e0]; ring
  have b3 : 2 * ((t.c : ℝ) * uu) * (t.s * uu) ≤ t'.s * uu + 2 * uu := by
    have : 2 * (t.c : ℝ) * t.s ≤ 2 ^ 160 * t'.s + 2 ^ 161 := by exact_mod_cast a3
    calc 2 * ((t.c : ℝ) * uu) * (t.s * uu) = 2 * t.c * t.s * (uu * uu) := by ring
      _ ≤ (2 ^ 160 * t'.s + 2 ^ 161) * (uu * uu) := mul_le_mul_of_nonneg_right this uu2
      _ = (2 ^ 160 * uu) * (t'.s * uu) + 2 * (2 ^ 160 * uu) * uu := by ring
      _ = _ := by rw [e0]; ring
  have b4 : (t'.s : ℝ) * uu ≤ 2 * ((t.c : ℝ) * uu) * (t.s * uu) + 2 * uu := by
    have : 2 ^ 160 * (t'.s : ℝ) ≤ 2 * t.c * t.s + 2 ^ 161 := by exact_mod_cast a4
    calc (t'.s : ℝ) * uu = (2 ^ 160 * uu) * (t'.s * uu) := by rw [e0]; ring
      _ = 2 ^ 160 * t'.s * (uu * uu) := by ring
      _ ≤ (2 * t.c * t.s + 2 ^ 161) * (uu * uu) := mul_le_mul_of_nonneg_right this uu2
      _ = 2 * (t.c * uu) * (t.s * uu) + 2 * (2 ^ 160 * uu) * uu := by ring
      _ = _ := by rw [e0]; ring
  have b5 : 85 / 100 ≤ (t.c : ℝ) * uu := by
    have : 85 * 2 ^ 160 ≤ 100 * (t.c : ℝ) := by exact_mod_cast a5
    have := mul_le_mul_of_nonneg_right this hu.le
    nlinarith
  have c1 : ‖cv t * cv t - cv t'‖ ≤ 3 * uu := by
    have e1 : (cv t * cv t - cv t').re = ((t.c : ℝ) * uu) ^ 2 - ((t.s : ℝ) * uu) ^ 2 - t'.c * uu := by simp only [cv, Complex.sub_re, Complex.mul_re]; ring
    have e2 : (cv t * cv t - cv t').im = 2 * ((t.c : ℝ) * uu) * (t.s * uu) - t'.s * uu := by simp only [cv, Complex.sub_im, Complex.mul_im]; ring
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [Complex.sq_norm, Complex.normSq_apply, e1, e2]
    have f1 : |((t.c : ℝ) * uu) ^ 2 - ((t.s : ℝ) * uu) ^ 2 - t'.c * uu| ≤ 2 * uu := by rw [abs_le]; constructor <;> linarith
    have f2 : |2 * ((t.c : ℝ) * uu) * (t.s * uu) - t'.s * uu| ≤ 2 * uu := by rw [abs_le]; constructor <;> linarith
    have g1 := sq_le_sq' (abs_le.1 f1).1 (abs_le.1 f1).2
    have g2 := sq_le_sq' (abs_le.1 f2).1 (abs_le.1 f2).2
    nlinarith
  have c2 : ‖(cv t - zz θ) * (cv t + zz θ)‖ ≤ 8 * uu := by
    have e1 : (cv t - zz θ) * (cv t + zz θ) = (cv t * cv t - cv t') + (cv t' - zz (2 * θ)) := by rw [two_mul, ← zz_mul]; ring
    rw [e1]
    exact (norm_add_le _ _).trans (by linarith)
  have c3 : 17 / 10 ≤ ‖cv t + zz θ‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have h3 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h4 : θ ≤ 0.525 := by linarith [Real.pi_lt_d2]
    have h5 : θ ^ 2 ≤ 0.525 ^ 2 := pow_le_pow_left₀ h0 h4 2
    simp only [cv, zz, Complex.add_re]
    norm_num at h5
    linarith
  rw [norm_mul] at c2
  nlinarith [norm_nonneg (cv t - zz θ), mul_le_mul_of_nonneg_left c3 (norm_nonneg (cv t - zz θ))]
theorem tabGood_of_chk : ∀ (l : List Cs) (θ : ℝ), tabChk l = true → θ * 2 ^ l.length = 2 * (π / 3) → TabGood l θ
  | [], _, _, _ => trivial
  | [t], θ, h, hθ => by
    have e : θ = π / 3 := by simp at hθ; linarith
    exact ⟨e ▸ last_err h, trivial⟩
  | t :: t' :: l, θ, h, hθ => by
    have h' : halfOK t t' = true ∧ tabChk (t' :: l) = true := by rw [tabChk, Bool.and_eq_true] at h; exact h
    have ih := tabGood_of_chk (t' :: l) (2 * θ) h'.2 (by rw [← hθ, List.length_cons (a := t)]; ring)
    have hp : (1 : ℝ) ≤ 2 ^ l.length := one_le_pow₀ (by norm_num)
    have e1 : θ * (4 * 2 ^ l.length) = 2 * (π / 3) := by rw [← hθ]; simp only [List.length_cons]; ring
    have h0 : 0 ≤ θ := by
      by_contra hn
      have : θ * (4 * 2 ^ l.length) < 0 := mul_neg_of_neg_of_pos (not_le.1 hn) (by positivity)
      linarith [Real.pi_pos]
    have h1 : θ ≤ π / 6 := by nlinarith
    exact ⟨half_err h0 h1 h'.1 ih.1, ih⟩
theorem TabGood.drop : ∀ (l : List Cs) (θ : ℝ) (k : ℕ), TabGood l θ → TabGood (l.drop k) (θ * 2 ^ k)
  | l, θ, 0, h => by simpa using h
  | [], θ, k + 1, _ => by simp [TabGood]
  | t :: l, θ, k + 1, h => by
    have := TabGood.drop l (2 * θ) k h.2
    rw [List.drop_succ_cons, show θ * 2 ^ (k + 1) = 2 * θ * 2 ^ k by ring]
    exact this
theorem dropL_drop {α : Type} : ∀ (i : ℕ) (l : List α), dropL l i = l.drop i
  | 0, _ => rfl
  | i + 1, [] => by
    have := dropL_drop i ([] : List α)
    rw [List.drop_nil] at this ⊢
    exact this
  | i + 1, _ :: l => dropL_drop i l
theorem csTab_good : TabGood csTab (π / 6 / 2 ^ 62) := by
  apply tabGood_of_chk _ _ csTab_chk
  rw [csTab_len]
  ring
theorem tabAt_good {J : ℕ} (hJ : J ≤ 62) : TabGood (tabAt J) (π / 6 / 2 ^ J) ∧ (tabAt J).length = J + 2 := by
  have e : tabAt J = csTab.drop (62 - J) := dropL_drop _ _
  rw [e]
  constructor
  · have h := TabGood.drop csTab _ (62 - J) csTab_good
    have e2 : π / 6 / 2 ^ 62 * 2 ^ (62 - J) = π / 6 / 2 ^ J := by
      have e3 : (2 : ℝ) ^ 62 = 2 ^ J * 2 ^ (62 - J) := by rw [← pow_add]; congr 1; omega
      rw [e3]
      field_simp
    rwa [e2] at h
  · rw [List.length_drop, csTab_len]
    omega
set_option maxRecDepth 20000 in
theorem csGo_err : ∀ (l : List Cs) (θ : ℝ) (x : ℕ), TabGood l θ → 0 ≤ θ → x < 2 ^ l.length → x * θ ≤ π / 2 → l.length ≤ 64 →
    ‖cv (csGo l x) - zz (x * θ)‖ ≤ 8 * l.length * uu
  | [], θ, x, _, _, hx, _, _ => by
    have e : x = 0 := by simpa using hx
    have h1 : cv (csGo [] x) = zz (x * θ) := by
      have e1 : cv (csGo [] x) = cv ⟨2 ^ 160, 0⟩ := rfl
      rw [e1, e]
      apply Complex.ext
      · simp only [cv, zz, Nat.cast_zero, zero_mul, Real.cos_zero]
        rw [Nat.cast_pow, mul_comm]
        exact uu_mul
      · simp [cv, zz]
    rw [h1]
    simp
  | t :: l, θ, x, h, h0, hx, hs, hl => by
    have hu := uu_pos
    have hl' : l.length ≤ 63 := by rw [List.length_cons] at hl; omega
    have hl2 : (l.length : ℝ) ≤ 63 := by exact_mod_cast hl'
    have hx2 : x / 2 < 2 ^ l.length := by
      rw [List.length_cons, pow_succ] at hx
      omega
    have e1 : (x : ℝ) = 2 * ((x / 2 : ℕ) : ℝ) + ((x % 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod x 2).symm
    have hm : (0 : ℝ) ≤ ((x % 2 : ℕ) : ℝ) * θ := by positivity
    have e2 : (x : ℝ) * θ = ((x / 2 : ℕ) : ℝ) * (2 * θ) + ((x % 2 : ℕ) : ℝ) * θ := by rw [e1]; push_cast; ring
    have ih := csGo_err l (2 * θ) (x / 2) h.2 (by positivity) hx2 (by linarith) (by omega)
    have e3 : csGo (t :: l) x = @Bool.rec (fun _ => Cs) (csGo l (x / 2)) (rotC t (csGo l (x / 2))) (Nat.beq (x % 2) 1) := rfl
    have hlen : ((t :: l).length : ℝ) = l.length + 1 := by simp
    rw [e3, hlen]
    rcases Nat.mod_two_eq_zero_or_one x with hm2 | hm2
    · rw [hm2] at e2 ⊢
      have e4 : (x : ℝ) * θ = ((x / 2 : ℕ) : ℝ) * (2 * θ) := by rw [e2]; simp
      rw [e4]
      refine le_trans ih ?_
      nlinarith
    · rw [hm2] at e2 ⊢
      have e4 : (x : ℝ) * θ = ((x / 2 : ℕ) : ℝ) * (2 * θ) + θ := by rw [e2]; simp
      rw [e4]
      refine le_trans (rotC_err h0 (by positivity) (by linarith) ih h.1 ?_) (le_of_eq (by ring))
      nlinarith
theorem parts_of_norm {w : Cs} {θ E : ℝ} (h : ‖cv w - zz θ‖ ≤ E) : |(w.c : ℝ) * uu - Real.cos θ| ≤ E ∧ |(w.s : ℝ) * uu - Real.sin θ| ≤ E :=
  ⟨(Complex.abs_re_le_norm (cv w - zz θ)).trans h, (Complex.abs_im_le_norm (cv w - zz θ)).trans h⟩
set_option maxRecDepth 20000 in
theorem csAt_err {J x : ℕ} (hJ : J ≤ 62) (hx : x ≤ 3 * 2 ^ J) : ‖cv (csGo (tabAt J) x) - zz (π / 6 * (x / 2 ^ J))‖ ≤ 512 * uu := by
  obtain ⟨h1, h2⟩ := tabAt_good hJ
  have hu := uu_pos
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  have h3 : (x : ℝ) / 2 ^ J ≤ 3 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hx
  have e : (x : ℝ) * (π / 6 / 2 ^ J) = π / 6 * (x / 2 ^ J) := by ring
  have h4 := csGo_err (tabAt J) _ x h1 (by positivity) (by rw [h2, pow_add]; have : 0 < 2 ^ J := by positivity
                                                           omega) (by rw [e]; nlinarith [Real.pi_pos]) (by omega)
  rw [e, h2] at h4
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ hu.le)
  have : ((J + 2 : ℕ) : ℝ) ≤ 64 := by exact_mod_cast (by omega : J + 2 ≤ 64)
  linarith
theorem csU_err {x : ℕ} (hx : x ≤ 3145728) : ‖cv (csU x) - zz (ang x)‖ ≤ 512 * uu := csAt_err (J := 20) (by norm_num) (by norm_num; exact hx)
theorem sinU_err {x : ℕ} (hx : x ≤ 6291456) : |(sinU x : ℝ) * uu - Real.sin (ang x)| ≤ 512 * uu := by
  unfold sinU
  rcases le_or_gt x 3145728 with h | h
  · have e : Nat.ble x 3145728 = true := Nat.ble_eq_true_of_le h
    rw [e]
    exact (parts_of_norm (csU_err h)).2
  · have e : Nat.ble x 3145728 = false := by
      rw [Bool.eq_false_iff]
      intro h'
      exact absurd (Nat.le_of_ble_eq_true h') (by omega)
    rw [e]
    have h2 := (parts_of_norm (csU_err (x := 6291456 - x) (by omega))).2
    have e2 : ang (6291456 - x) = π - ang x := by
      unfold ang
      rw [Nat.cast_sub hx]
      push_cast
      ring
    rw [e2, Real.sin_pi_sub] at h2
    exact h2
end
end E99Hoop.PairCert
end

section -- E99Hoop.Cert.RoundCorner
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert
noncomputable section
namespace Round
theorem fine_add (P : Par) (a b : ℕ) : fine P (a + b) = fine P a + fine P b := by
  unfold fine
  push_cast
  ring
theorem fine_sub (P : Par) {a b : ℕ} (h : b ≤ a) : fine P (a - b) = fine P a - fine P b := by
  unfold fine
  rw [Nat.cast_sub h]
  ring
theorem fine_shift (P : Par) (a : ℕ) : fine P (a * 2 ^ P.ff) = ang a := by
  unfold fine ang
  have h1 : (2 : ℝ) ^ (20 + P.ff) = 2 ^ 20 * 2 ^ P.ff := pow_add _ _ _
  rw [h1]
  push_cast
  field_simp
theorem ang_add (a b : ℕ) : ang (a + b) = ang a + ang b := by
  unfold ang
  push_cast
  ring
theorem ang_sub {a b : ℕ} (h : b ≤ a) : ang (a - b) = ang a - ang b := by
  unfold ang
  rw [Nat.cast_sub h]
  ring
theorem ang_right : ang 3145728 = π / 2 := by
  unfold ang
  push_cast
  ring
theorem ang_three : ang 9437184 = 3 * π / 2 := by
  unfold ang
  push_cast
  ring
theorem ang_half : ang 6291456 = π := by
  unfold ang
  push_cast
  ring
theorem ang_full (k : ℕ) : ang (12582912 * k) = k * (2 * π) := by
  unfold ang
  push_cast
  ring
theorem ang_unit : ang 1048576 = π / 6 := by
  unfold ang
  push_cast
  ring
theorem ang_mod (a : ℕ) : ang (a % 12582912) = ang a + ((-((a / 12582912 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * π) := by
  have h1 := Nat.mod_add_div a 12582912
  have h2 : ang a = ang (a % 12582912) + ((a / 12582912 : ℕ) : ℝ) * (2 * π) := by
    rw [← ang_full, ← ang_add, h1]
  rw [h2]
  generalize a / 12582912 = q
  push_cast
  ring
theorem norm_le_two {z : ℂ} {a : ℝ} (h1 : |z.re| ≤ a) (h2 : |z.im| ≤ a) : ‖z‖ ≤ √2 * a :=
  (Complex.norm_le_sqrt_two_mul_max z).trans (mul_le_mul_of_nonneg_left (max_le h1 h2) (Real.sqrt_nonneg 2))
theorem cz_err {d : ℤ × ℤ} {S a : ℝ} {c : ℂ} (h1 : |(d.1 : ℝ) - S * c.re| ≤ a) (h2 : |(d.2 : ℝ) - S * c.im| ≤ a) : ‖cz d - (S : ℂ) * c‖ ≤ √2 * a := by
  apply norm_le_two
  · simpa [cz] using h1
  · simpa [cz] using h2
theorem cut_err (A : ℤ) {m : ℕ} (hm : 1 ≤ m) : |(((A + 2 ^ (m - 1)) / 2 ^ m : ℤ) : ℝ) - (A : ℝ) / 2 ^ m| ≤ 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ l : ℕ, m = l + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hH : (0 : ℤ) < 2 ^ (m + 1) := by positivity
  have hR : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have h1 := Int.emod_nonneg (A + 2 ^ m) hH.ne'
  have h2 := Int.emod_lt_of_pos (A + 2 ^ m) hH
  have h3 := Int.mul_ediv_add_emod (A + 2 ^ m) (2 ^ (m + 1))
  set q : ℤ := (A + 2 ^ m) / 2 ^ (m + 1)
  set r : ℤ := (A + 2 ^ m) % 2 ^ (m + 1)
  have h1' : (0 : ℝ) ≤ r := by exact_mod_cast h1
  have h2' : (r : ℝ) < 2 ^ (m + 1) := by exact_mod_cast h2
  have h3' : (2 : ℝ) ^ (m + 1) * q + r = A + 2 ^ m := by exact_mod_cast h3
  have h4 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have h5 : (q : ℝ) - (A : ℝ) / 2 ^ (m + 1) = (2 ^ m - r) / 2 ^ (m + 1) := by
    field_simp
    linarith
  rw [h5, abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
  constructor <;> linarith
theorem cut_err2 (A B : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ‖cz ((A + 2 ^ (m - 1)) / 2 ^ m, (B + 2 ^ (m - 1)) / 2 ^ m) - cz (A, B) / ((2 ^ m : ℝ) : ℂ)‖ ≤ √2 * (1 / 2) := by
  apply norm_le_two
  · have h := cut_err A hm
    have e1 : (cz ((A + 2 ^ (m - 1)) / 2 ^ m, (B + 2 ^ (m - 1)) / 2 ^ m) - cz (A, B) / ((2 ^ m : ℝ) : ℂ)).re =
        (((A + 2 ^ (m - 1)) / 2 ^ m : ℤ) : ℝ) - (A : ℝ) / 2 ^ m := by
      rw [Complex.sub_re, Complex.div_ofReal_re]
      rfl
    rw [e1]
    exact h
  · have h := cut_err B hm
    have e1 : (cz ((A + 2 ^ (m - 1)) / 2 ^ m, (B + 2 ^ (m - 1)) / 2 ^ m) - cz (A, B) / ((2 ^ m : ℝ) : ℂ)).im =
        (((B + 2 ^ (m - 1)) / 2 ^ m : ℤ) : ℝ) - (B : ℝ) / 2 ^ m := by
      rw [Complex.sub_im, Complex.div_ofReal_im]
      rfl
    rw [e1]
    exact h
def dl (P : Par) (pos Al : ℕ) : ℕ := (pos + Al + 3145728) * 2 ^ P.ff
def dr (P : Par) (pos Ac : ℕ) : ℕ := (pos + 9437184 - Ac) * 2 ^ P.ff
theorem cornerOf_eq (P : Par) (pos Al Bl Ac Bc en : ℕ) : cornerOf P.con pos Al Bl Ac Bc en =
    ⟨(interp P.con (dl P pos Al + Bl)).1 ++ ((interp P.con (dl P pos Al - Bl)).1 ++ ((interp P.con (dr P pos Ac + Bc)).2 ++ (interp P.con (dr P pos Ac - Bc)).2)),
      (interp P.con (dl P pos Al + Bl)).2 ++ ((interp P.con (dl P pos Al - Bl)).2 ++ ((interp P.con (dr P pos Ac + Bc)).1 ++ (interp P.con (dr P pos Ac - Bc)).1)),
      en, pos / P.st⟩ := by
  have h1 : dl P pos Al = Nat.shiftLeft (Nat.add (Nat.add pos Al) 3145728) P.ff := (Nat.shiftLeft_eq _ _).symm
  have h2 : dr P pos Ac = Nat.shiftLeft (Nat.sub (Nat.add pos 9437184) Ac) P.ff := (Nat.shiftLeft_eq _ _).symm
  rw [h1, h2]
  simp only [← appL_eq]
  rfl
def cornQ (P : Par) (pos Al Bl Ac Bc j : ℕ) (g : ℝ → ℂ) : ℝ :=
  nodeQ P (dl P pos Al + Bl) j g + nodeQ P (dl P pos Al - Bl) j g + nodeQ P (dr P pos Ac + Bc) j g + nodeQ P (dr P pos Ac - Bc) j g
def cornB (P : Par) (pos Al Bl Ac Bc j : ℕ) (g : ℝ → ℂ) : ℝ :=
  nodeB P (dl P pos Al + Bl) j g + nodeB P (dl P pos Al - Bl) j g + nodeB P (dr P pos Ac + Bc) j g + nodeB P (dr P pos Ac - Bc) j g
theorem dirs {P : Par} (pos Al Bl Ac Bc : ℕ) (hBl : Bl ≤ 3 * 2 ^ (20 + P.ff)) (hBc : Bc ≤ 3 * 2 ^ (20 + P.ff)) (hAc : Ac ≤ 6291456) :
    fine P (dl P pos Al + Bl) = ang pos + ang Al + π / 2 + fine P Bl ∧ fine P (dl P pos Al - Bl) = ang pos + ang Al + π / 2 - fine P Bl ∧
      fine P (dr P pos Ac + Bc) = ang pos + 3 * π / 2 - ang Ac + fine P Bc ∧ fine P (dr P pos Ac - Bc) = ang pos + 3 * π / 2 - ang Ac - fine P Bc := by
  have h0 : (2 : ℕ) ^ (20 + P.ff) = 1048576 * 2 ^ P.ff := by
    rw [pow_add]
    norm_num
  rw [h0, ← mul_assoc] at hBl hBc
  have h1 : Bl ≤ dl P pos Al := hBl.trans (Nat.mul_le_mul_right _ (by omega))
  have h2 : Bc ≤ dr P pos Ac := hBc.trans (Nat.mul_le_mul_right _ (by omega))
  have h3 : fine P (dl P pos Al) = ang pos + ang Al + π / 2 := by
    rw [dl, fine_shift, ang_add, ang_add, ang_right]
  have h4 : fine P (dr P pos Ac) = ang pos + 3 * π / 2 - ang Ac := by
    rw [dr, fine_shift, ang_sub (by omega), ang_add, ang_three]
  exact ⟨by rw [fine_add, h3], by rw [fine_sub P h1, h3], by rw [fine_add, h4], by rw [fine_sub P h2, h4]⟩
theorem cornerG'_dirs {P : Par} (g : ℝ → ℂ) (pos Al Bl Ac Bc j : ℕ) (k : ℤ) (hBl : Bl ≤ 3 * 2 ^ (20 + P.ff)) (hBc : Bc ≤ 3 * 2 ^ (20 + P.ff)) (hAc : Ac ≤ 6291456) {θ : ℝ}
    (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) : cornerG' g θ (ang Al) (fine P Bl) (ang Ac) (fine P Bc) =
      g (2 * π * j / P.n + fine P (dl P pos Al + Bl) + k * (2 * π)) + g (2 * π * j / P.n + fine P (dl P pos Al - Bl) + k * (2 * π)) -
        g (2 * π * j / P.n + fine P (dr P pos Ac + Bc) + k * (2 * π)) - g (2 * π * j / P.n + fine P (dr P pos Ac - Bc) + k * (2 * π)) := by
  obtain ⟨h1, h2, h3, h4⟩ := dirs (P := P) pos Al Bl Ac Bc hBl hBc hAc
  rw [h1, h2, h3, h4, hθ, cornerG']
  congr 1
  · congr 1
    · congr 1
      · congr 1
        ring
      · congr 1
        ring
    · congr 1
      ring
  · congr 1
    ring
theorem norm_cornerG'_le {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (pos Al Bl Ac Bc j : ℕ) (k : ℤ) (hBl : Bl ≤ 3 * 2 ^ (20 + P.ff))
    (hBc : Bc ≤ 3 * 2 ^ (20 + P.ff)) (hAc : Ac ≤ 6291456) {θ : ℝ} (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) :
    ‖cornerG' (lag4 P.nn g) θ (ang Al) (fine P Bl) (ang Ac) (fine P Bc)‖ ≤ cornB P pos Al Bl Ac Bc j g := by
  rw [cornerG'_dirs _ pos Al Bl Ac Bc j k hBl hBc hAc hθ]
  unfold cornB
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_lag4_le h hg _ j k)
    (norm_lag4_le h hg _ j k))) (norm_lag4_le h hg _ j k))) (norm_lag4_le h hg _ j k))
theorem cornerErr {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (td : Dig) (p i : ℕ)
    (hz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P g (r + P.mm * j)‖ ≤ √2) (pos Al Bl Ac Bc en j : ℕ) (k : ℤ)
    (hBl : Bl ≤ 3 * 2 ^ (20 + P.ff)) (hBc : Bc ≤ 3 * 2 ^ (20 + P.ff)) (hAc : Ac ≤ 6291456) {θ : ℝ} (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) :
    ‖cz (Gint P td (cornerOf P.con pos Al Bl Ac Bc en) p i j) - ((2 ^ P.sm : ℝ) : ℂ) * cornerG' (lag4 P.nn g) θ (ang Al) (fine P Bl) (ang Ac) (fine P Bc)‖ ≤
      √2 * 5.6 + 2 ^ P.sm / 2 ^ P.sw * cornQ P pos Al Bl Ac Bc j g := by
  have hW : (0 : ℝ) < 2 ^ P.sw := by positivity
  have hWc : ((2 ^ P.sw : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  set z : ℕ → ℕ → ℂ := fun r j => cz (td r p i j) with hzdef
  have d1 := dirErr h hg z hz (dl P pos Al + Bl) j k
  have d2 := dirErr h hg z hz (dl P pos Al - Bl) j k
  have d3 := dirErr h hg z hz (dr P pos Ac + Bc) j k
  have d4 := dirErr h hg z hz (dr P pos Ac - Bc) j k
  rw [cornerG'_dirs _ pos Al Bl Ac Bc j k hBl hBc hAc hθ]
  set C : Corner := cornerOf P.con pos Al Bl Ac Bc en with hC
  set A : ℤ := ndSum P (fun r j => (td r p i j).1) C.pos j - ndSum P (fun r j => (td r p i j).1) C.neg j with hA
  set B : ℤ := ndSum P (fun r j => (td r p i j).2) C.pos j - ndSum P (fun r j => (td r p i j).2) C.neg j with hB
  have hG : Gint P td C p i j = ((A + 2 ^ (P.sw - 1)) / 2 ^ P.sw, (B + 2 ^ (P.sw - 1)) / 2 ^ P.sw) := rfl
  have hcut := cut_err2 A B (m := P.sw) (by have := h.sw_lo; omega)
  rw [← hG] at hcut
  have hAB : cz (A, B) = cnd P z C.pos j - cnd P z C.neg j := by
    rw [hzdef, cnd_cz P (fun r j => td r p i j), cnd_cz P (fun r j => td r p i j), hA, hB]
    apply Complex.ext <;> simp [cz]
  have hpos : cnd P z C.pos j = cnd P z (interp P.con (dl P pos Al + Bl)).1 j + (cnd P z (interp P.con (dl P pos Al - Bl)).1 j +
      (cnd P z (interp P.con (dr P pos Ac + Bc)).2 j + cnd P z (interp P.con (dr P pos Ac - Bc)).2 j)) := by
    rw [hC, cornerOf_eq]
    simp only [cnd_append]
  have hneg : cnd P z C.neg j = cnd P z (interp P.con (dl P pos Al + Bl)).2 j + (cnd P z (interp P.con (dl P pos Al - Bl)).2 j +
      (cnd P z (interp P.con (dr P pos Ac + Bc)).1 j + cnd P z (interp P.con (dr P pos Ac - Bc)).1 j)) := by
    rw [hC, cornerOf_eq]
    simp only [cnd_append]
  set g1 : ℂ := lag4 P.nn g (2 * π * j / P.n + fine P (dl P pos Al + Bl) + k * (2 * π))
  set g2 : ℂ := lag4 P.nn g (2 * π * j / P.n + fine P (dl P pos Al - Bl) + k * (2 * π))
  set g3 : ℂ := lag4 P.nn g (2 * π * j / P.n + fine P (dr P pos Ac + Bc) + k * (2 * π))
  set g4 : ℂ := lag4 P.nn g (2 * π * j / P.n + fine P (dr P pos Ac - Bc) + k * (2 * π))
  have hsum : ‖cz (A, B) - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (g1 + g2 - g3 - g4)‖ ≤
      √2 * (5 * 2 ^ P.sw + 16) + 2 ^ P.sm * cornQ P pos Al Bl Ac Bc j g := by
    rw [hAB, hpos, hneg]
    refine le_trans (le_of_eq ?_) (((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add d1 d2)) d3)) d4)).trans
      (le_of_eq ?_))
    · congr 1
      ring
    · unfold cornQ
      ring
  have hdiv : ‖cz (A, B) / ((2 ^ P.sw : ℝ) : ℂ) - ((2 ^ P.sm : ℝ) : ℂ) * (g1 + g2 - g3 - g4)‖ ≤
      (√2 * (5 * 2 ^ P.sw + 16) + 2 ^ P.sm * cornQ P pos Al Bl Ac Bc j g) / 2 ^ P.sw := by
    have e1 : cz (A, B) / ((2 ^ P.sw : ℝ) : ℂ) - ((2 ^ P.sm : ℝ) : ℂ) * (g1 + g2 - g3 - g4) =
        (cz (A, B) - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (g1 + g2 - g3 - g4)) / ((2 ^ P.sw : ℝ) : ℂ) := by
      field_simp
    rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg hW.le]
    exact div_le_div_of_nonneg_right hsum hW.le
  have hW2 : (1024 : ℝ) ≤ 2 ^ P.sw := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ P.sw := pow_le_pow_right₀ (by norm_num) h.sw_lo
  have h16 : (16 : ℝ) / 2 ^ P.sw ≤ 1 / 64 := by
    rw [div_le_iff₀ hW]
    linarith
  have e2 : (√2 * (5 * 2 ^ P.sw + 16) + 2 ^ P.sm * cornQ P pos Al Bl Ac Bc j g) / 2 ^ P.sw =
      √2 * (5 + 16 / 2 ^ P.sw) + 2 ^ P.sm / 2 ^ P.sw * cornQ P pos Al Bl Ac Bc j g := by
    field_simp
  rw [e2] at hdiv
  have h17 := mul_le_mul_of_nonneg_left h16 (Real.sqrt_nonneg 2)
  have h18 := Real.sqrt_nonneg 2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cz (A, B) / ((2 ^ P.sw : ℝ) : ℂ)) _).trans ((add_le_add hcut hdiv).trans ?_)
  linarith
theorem E_phase (w : WaveCoef) (p : ℕ) (hp : w.p = (p : ℤ)) (R θ : ℝ) :
    w.E (R • e θ) = Complex.exp ((phase R θ p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℝ) * Complex.I) := by
  have hq : ((Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) : ℝ) * ((w.q.natAbs : ℕ) : ℝ) = (w.q : ℝ) := by
    have : Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ * ((w.q.natAbs : ℕ) : ℤ) = w.q := by
      unfold Wave.sg
      by_cases h : 0 ≤ w.q
      · simp only [h, decide_true, if_true]
        omega
      · simp only [h, decide_false, Bool.false_eq_true, if_false]
        omega
    have h := congrArg (Int.cast : ℤ → ℝ) this
    rwa [Int.cast_mul, Int.cast_natCast] at h
  have h3 : √3 ≠ 0 := by positivity
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sin (θ + 2 * π / 3) = -(1 / 2) * Real.sin θ + √3 / 2 * Real.cos θ := by
    rw [show θ + 2 * π / 3 = θ + (π - π / 3) by ring, Real.sin_add, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have hpr : (w.p : ℝ) = (p : ℝ) := by
    rw [hp]
    simp
  rw [WaveCoef.E]
  congr 3
  rw [inner_smul_right, inner_eq]
  unfold phase
  simp only [WaveCoef.k, e_zero_coord, e_one_coord, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hq, hs, hpr]
  field_simp
  ring
theorem phase_per (R θ : ℝ) (p : ℕ) (w : Wave) (k : ℤ) : phase R (θ + k * (2 * π)) p w = phase R θ p w := by
  unfold phase
  rw [show θ + k * (2 * π) + 2 * π / 3 = θ + 2 * π / 3 + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
theorem turn_off {P : Par} (h : P.Good) (pos j : ℕ) (k : ℤ) : ∃ l : ℤ,
    2 * π * j / P.n + ang pos + k * (2 * π) = 2 * π * ((j + pos / P.st) % P.n : ℕ) / P.n + ang (pos % P.st) + l * (2 * π) := by
  have hn : (0 : ℝ) < P.n := by exact_mod_cast h.rd_n_pos
  have hst : (P.st : ℝ) * P.n = 12 * 2 ^ 20 := by exact_mod_cast h.rd_st_eq
  have h1 : (pos : ℝ) = (pos % P.st : ℕ) + P.st * (pos / P.st : ℕ) := by exact_mod_cast (Nat.mod_add_div pos P.st).symm
  have h2 : ((j : ℝ) + (pos / P.st : ℕ)) = ((j + pos / P.st) % P.n : ℕ) + P.n * ((j + pos / P.st) / P.n : ℕ) := by
    exact_mod_cast (Nat.mod_add_div (j + pos / P.st) P.n).symm
  refine ⟨k + (((j + pos / P.st) / P.n : ℕ) : ℤ), ?_⟩
  have h3 : ang pos = ang (pos % P.st) + 2 * π * (pos / P.st : ℕ) / P.n := by
    unfold ang
    rw [h1]
    have h4 : (P.st : ℝ) = 12 * 2 ^ 20 / P.n := by
      rw [eq_div_iff hn.ne', hst]
    rw [show (((pos % P.st : ℕ) : ℝ) + (P.st : ℝ) * ((pos / P.st : ℕ) : ℝ)) / 2 ^ 20 = ((pos % P.st : ℕ) : ℝ) / 2 ^ 20 + (P.st : ℝ) * ((pos / P.st : ℕ) : ℝ) / 2 ^ 20 by ring]
    have h5 : ((P.st : ℝ) * ((pos / P.st : ℕ) : ℝ)) / 2 ^ 20 = 12 * ((pos / P.st : ℕ) : ℝ) / P.n := by
      rw [h4]
      field_simp
    rw [h5]
    ring
  have h6 : (((j + pos / P.st) % P.n : ℕ) : ℝ) = j + (pos / P.st : ℕ) - P.n * ((j + pos / P.st) / P.n : ℕ) := by linarith
  rw [h3, h6]
  generalize (j + pos / P.st) / P.n = q
  push_cast
  field_simp
  ring
theorem edErr {P : Par} (h : P.Good) (w : WaveCoef) (p : ℕ) (hp : w.p = (p : ℤ)) (R : ℝ) (d : ℕ → ℤ × ℤ) (a : ℝ) (pos f : ℕ) (hf : f = pos % P.st)
    (hd : ∀ j < P.n, |((d j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ a ∧
      |((d j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ a) (j : ℕ) (k : ℤ) {θ : ℝ}
    (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) : ‖cz (d ((j + pos / P.st) % P.n)) - ((2 ^ P.se : ℝ) : ℂ) * w.E (R • e θ)‖ ≤ √2 * a := by
  obtain ⟨l, hl⟩ := turn_off h pos j k
  obtain ⟨h1, h2⟩ := hd ((j + pos / P.st) % P.n) (Nat.mod_lt _ h.rd_n_pos)
  rw [E_phase w p hp, hθ, hl, phase_per, ← hf]
  apply cz_err
  · rw [Complex.exp_ofReal_mul_I_re]
    exact h1
  · rw [Complex.exp_ofReal_mul_I_im]
    exact h2
theorem trigErr {P : Par} (h : P.Good) {ct sn : ℕ → ℤ} {eT : ℝ} (hT : TrigOK P ct sn eT) (s : ℤ) (hs : s = 1 ∨ s = -1) (N : ℕ) :
    ‖cz (ct N, s * sn N) / ((P.tt : ℝ) : ℂ) - Complex.exp ((2 * π * (s * N) / 48 : ℝ) * Complex.I)‖ ≤ √2 * eT / P.tt := by
  have htt : (0 : ℝ) < P.tt := by
    have := h.tt_lo
    exact_mod_cast (by omega : 0 < P.tt)
  have httc : ((P.tt : ℝ) : ℂ) ≠ 0 := by exact_mod_cast htt.ne'
  obtain ⟨h1, h2⟩ := hT N
  have h3 : ‖cz (ct N, s * sn N) - ((P.tt : ℝ) : ℂ) * Complex.exp ((2 * π * (s * N) / 48 : ℝ) * Complex.I)‖ ≤ √2 * eT := by
    apply cz_err
    · rw [Complex.exp_ofReal_mul_I_re]
      rcases hs with rfl | rfl
      · simpa using h1
      · have : 2 * π * (((-1 : ℤ) : ℝ) * N) / 48 = -(2 * π * N / 48) := by
          push_cast
          ring
        rw [this, Real.cos_neg]
        exact h1
    · rw [Complex.exp_ofReal_mul_I_im]
      rcases hs with rfl | rfl
      · simpa using h2
      · have : 2 * π * (((-1 : ℤ) : ℝ) * N) / 48 = -(2 * π * N / 48) := by
          push_cast
          ring
        rw [this, Real.sin_neg]
        rw [abs_sub_comm] at h2
        refine le_trans (le_of_eq ?_) h2
        push_cast
        congr 1
        ring
  have e1 : cz (ct N, s * sn N) / ((P.tt : ℝ) : ℂ) - Complex.exp ((2 * π * (s * N) / 48 : ℝ) * Complex.I) =
      (cz (ct N, s * sn N) - ((P.tt : ℝ) : ℂ) * Complex.exp ((2 * π * (s * N) / 48 : ℝ) * Complex.I)) / ((P.tt : ℝ) : ℂ) := by
    field_simp
  rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg htt.le]
  exact div_le_div_of_nonneg_right h3 htt.le
theorem nodeQ_sum {ι : Type} (s : Finset ι) (P : Par) (G : ι → ℝ → ℂ) {gs : ℝ} (hgs : ∀ ν : ℕ, ∑ x ∈ s, ‖nv P (G x) ν‖ ≤ gs) (β j : ℕ) :
    ∑ x ∈ s, nodeQ P β j (G x) ≤ 6 * gs := by
  simp only [nodeQ, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hgs (mid P β j - 1), hgs (mid P β j), hgs (mid P β j + 1), hgs (mid P β j + 2)]
theorem nodeB_sum {ι : Type} (s : Finset ι) (P : Par) (G : ι → ℝ → ℂ) {gs : ℝ} (h0 : 0 ≤ gs) (hgs : ∀ ν : ℕ, ∑ x ∈ s, ‖nv P (G x) ν‖ ≤ gs) (β j : ℕ) :
    ∑ x ∈ s, nodeB P β j (G x) ≤ 5 / 4 * gs := by
  have hx := frac_mem P β
  obtain ⟨a0, a1, a2, a3⟩ := L_nonneg hx.1 hx.2.le
  simp only [nodeB, Finset.sum_add_distrib, ← Finset.mul_sum]
  have b0 := mul_le_mul_of_nonneg_left (hgs (mid P β j - 1)) a0
  have b1 := mul_le_mul_of_nonneg_left (hgs (mid P β j)) a1
  have b2 := mul_le_mul_of_nonneg_left (hgs (mid P β j + 1)) a2
  have b3 := mul_le_mul_of_nonneg_left (hgs (mid P β j + 2)) a3
  have c := mul_le_mul_of_nonneg_right (L_small (frac P β)) h0
  have e1 : L1 (frac P β) * gs = gs + (L0 (frac P β) + L3 (frac P β)) * gs - L2 (frac P β) * gs := by
    rw [L_sum]
    ring
  linarith
theorem cornQ_sum {ι : Type} (s : Finset ι) (P : Par) (G : ι → ℝ → ℂ) {gs : ℝ} (hgs : ∀ ν : ℕ, ∑ x ∈ s, ‖nv P (G x) ν‖ ≤ gs) (pos Al Bl Ac Bc j : ℕ) :
    ∑ x ∈ s, cornQ P pos Al Bl Ac Bc j (G x) ≤ 24 * gs := by
  simp only [cornQ, Finset.sum_add_distrib]
  linarith [nodeQ_sum s P G hgs (dl P pos Al + Bl) j, nodeQ_sum s P G hgs (dl P pos Al - Bl) j, nodeQ_sum s P G hgs (dr P pos Ac + Bc) j,
    nodeQ_sum s P G hgs (dr P pos Ac - Bc) j]
theorem cornB_sum {ι : Type} (s : Finset ι) (P : Par) (G : ι → ℝ → ℂ) {gs : ℝ} (h0 : 0 ≤ gs) (hgs : ∀ ν : ℕ, ∑ x ∈ s, ‖nv P (G x) ν‖ ≤ gs)
    (pos Al Bl Ac Bc j : ℕ) : ∑ x ∈ s, cornB P pos Al Bl Ac Bc j (G x) ≤ 5 * gs := by
  simp only [cornB, Finset.sum_add_distrib]
  linarith [nodeB_sum s P G h0 hgs (dl P pos Al + Bl) j, nodeB_sum s P G h0 hgs (dl P pos Al - Bl) j, nodeB_sum s P G h0 hgs (dr P pos Ac + Bc) j,
    nodeB_sum s P G h0 hgs (dr P pos Ac - Bc) j]
end Round
end
end E99Hoop.PairCert
end
