import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part008
import Conjectures.Erdos.P99.Part016
import Conjectures.Erdos.P99.Part020
import Conjectures.Erdos.P99.Part036
import Conjectures.Erdos.P99.Part049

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

section -- Erdos99Lean.OuterPockets
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem face_eq_component {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {f : Set ℂ}
    (hf : f ∈ EstablishedExternalResults.faces V E) {y : ℂ} (hy : y ∈ f) :
    f = connectedComponentIn (EstablishedExternalResults.drawing V E)ᶜ y := by
  obtain ⟨x, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hf
  exact connectedComponentIn_eq hy
theorem convex_wc_im_nonneg (a b : ℂ) :
    Convex ℝ {y : ℂ | 0 ≤ (EstablishedExternalResults.wc a b y).im} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  unfold EstablishedExternalResults.wc at hx hy ⊢
  have hst' : (s : ℂ) + t = 1 := by exact_mod_cast hst
  have h1 : s • x + t • y - a = (s : ℂ) * (x - a) + (t : ℂ) * (y - a) := by
    rw [Complex.real_smul, Complex.real_smul]
    linear_combination a * hst'
  rw [h1, add_div, mul_div_assoc, mul_div_assoc, Complex.add_im, Complex.im_ofReal_mul,
    Complex.im_ofReal_mul]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
theorem exists_right_point {a b z : ℂ} (hab : a ≠ b) (hz : z ∈ openSegment ℝ a b) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ y ∈ Metric.ball z ρ, (EstablishedExternalResults.wc a b y).im < 0 := by
  obtain ⟨s, hs, -, h2, -, h4⟩ := exists_side_points hab hz hρ
  exact ⟨_, h2, by rw [h4]; linarith⟩
theorem not_isBounded_component_of_im_neg {D : Set ℂ} {a b : ℂ} (hab : a ≠ b)
    (hD : ∀ y ∈ D, 0 ≤ (EstablishedExternalResults.wc a b y).im) {y0 : ℂ}
    (hy0 : (EstablishedExternalResults.wc a b y0).im < 0) :
    y0 ∈ Dᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Dᶜ y0) := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = Complex.I * (b - a) := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact mul_ne_zero Complex.I_ne_zero hba
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun s : ℝ => y0 + (s : ℂ) * d := ⟨_, rfl⟩
  have him : ∀ s : ℝ, (EstablishedExternalResults.wc a b (f s)).im =
      (EstablishedExternalResults.wc a b y0).im + s := by
    intro s
    unfold EstablishedExternalResults.wc
    have e1 : f s - a = (y0 - a) + ((s : ℂ) * Complex.I) * (b - a) := by
      rw [hf, hd]
      ring
    rw [e1, add_div, mul_div_assoc, div_self hba, mul_one, Complex.add_im]
    simp
  have hR : f '' Set.Iic 0 ⊆ Dᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hsD
    have h1 := hD _ hsD
    rw [him s] at h1
    linarith [Set.mem_Iic.1 hs]
  have hmem : y0 ∈ f '' Set.Iic 0 := ⟨0, Set.mem_Iic.2 (le_refl (0 : ℝ)), by rw [hf]; simp⟩
  have hpre : IsPreconnected (f '' Set.Iic 0) := by
    refine (convex_Iic (0 : ℝ)).isPreconnected.image f ?_
    rw [hf]
    fun_prop
  refine ⟨hR hmem, fun hb => not_isBounded_ray y0 d hd0 0 ?_⟩
  rw [← hf]
  exact hb.subset (hpre.subset_connectedComponentIn hmem hR)
theorem im_wc_nonneg_of_mem_convexHull {A : Finset R2d} {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) {y : ℂ}
    (hy : y ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :
    0 ≤ (EstablishedExternalResults.wc (Erdos99.toC v) (Erdos99.toC w) y).im := by
  refine convexHull_min (fun x hx => ?_) (convex_wc_im_nonneg _ _) hy
  refine im_wc_nonneg_of_mem_unitDrawing hs ?_
  unfold EstablishedExternalResults.drawing
  exact Or.inl hx
theorem rightFace_eq_outerFace_of_unit {A : Finset R2d}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w)
    (he : s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cUnitEdges (core A)) :
    leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) (Erdos99.toC w)
      (Erdos99.toC v) = outerFace (core A) := by
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hP := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hab := ne_of_mem_edges hP he
  obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment hab
  obtain ⟨ρ, hρ, hright⟩ := leftFace_local_swap hP he hz
  obtain ⟨y, hyb, hyim⟩ := exists_right_point hab hz hρ
  have hyL := hright y hyb hyim
  have hf := leftFace_mem_faces hP (swap_mem_edges he)
  obtain ⟨-, hU⟩ := not_isBounded_component_of_im_neg
    (D := EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))
    hab (fun x hx => im_wc_nonneg_of_mem_unitDrawing hs hx) hyim
  refine eq_outerFace (core A) hsC hf ?_
  rw [face_eq_component hf hyL]
  exact hU
theorem IsNormalForm.rightFace_ne_pocket {A : Finset R2d} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {v w v' w' : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) (hs' : Erdos99.IsCcwHullSide (core A) v' w')
    (hlong' : 1 < dist v' w') :
    leftFace (Erdos99.cVerts (core A)) (primeEdges A) (Erdos99.toC w) (Erdos99.toC v) ≠
      pocket A v' w' := by
  intro heq
  have hP := hA.primeEdges_isPlaneGraph hsep
  have he := hullSide_mem_primeEdges hs
  have hab := ne_of_mem_edges hP he
  obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment hab
  obtain ⟨ρ, hρ, hright⟩ := leftFace_local_swap hP he hz
  obtain ⟨y, hyb, hyim⟩ := exists_right_point hab hz hρ
  have hyL := hright y hyb hyim
  rw [heq] at hyL
  have h1 := im_wc_nonneg_of_mem_convexHull hs
    (interior_subset (hA.pocket_subset_interior hsep hs' hlong' hyL))
  linarith
theorem dist_eq_of_sym2_toC {x y p q : R2d}
    (h : s(Erdos99.toC x, Erdos99.toC y) = s(Erdos99.toC p, Erdos99.toC q)) : dist x y = dist p q := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2]
  · rw [Erdos99.toC.injective h1, Erdos99.toC.injective h2, dist_comm]
theorem IsNormalForm.pocket_inj {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w v' w' : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) (hs' : IsEdgeT A v' w')
    (hlong' : 1 < dist v' w') (heq : pocket A v w = pocket A v' w') : v = v' ∧ w = w' := by
  have hsC := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hsC' := (hA.isCcwHullSide_core_iff_edgeT hTC v' w').2 hs'
  obtain ⟨S, -, hbd, -, hunit, -⟩ := hA.pocket_count hTC hsep hSt hs hlong
  have hmem := hA.hullSide_mem_bdryEdges_pocket hsep hsC'
  rw [← heq, hbd] at hmem
  by_cases hne : s(Erdos99.toC v', Erdos99.toC w') = s(Erdos99.toC v, Erdos99.toC w)
  · rcases Sym2.eq_iff.1 hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(Erdos99.toC.injective h1).symm, (Erdos99.toC.injective h2).symm⟩
    · exfalso
      have hv' : v' = w := Erdos99.toC.injective h1
      have hw' : w' = v := Erdos99.toC.injective h2
      rw [hv', hw'] at heq
      exact hA.rightFace_ne_pocket hsep hsC hsC hlong heq.symm
  · exfalso
    obtain ⟨a, -, b, -, hab, he⟩ := hunit _ hmem hne
    have hd := dist_eq_of_sym2_toC he
    rw [hab] at hd
    linarith
noncomputable def edgesT (A : Finset R2d) : Finset (R2d × R2d) :=
  (diamPoints A ×ˢ diamPoints A).filter (fun p => IsEdgeT A p.1 p.2)
noncomputable def pocketB (A : Finset R2d) (v w : R2d) : ℕ :=
  if dist v w = 1 then 1
  else (EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w)).card - 1
noncomputable def pocketDarts (A : Finset R2d) (v w : R2d) : Finset (ℂ × ℂ) :=
  ((darts (Erdos99.cVerts (core A)) (primeEdges A)).filter
    (fun d => leftFace (Erdos99.cVerts (core A)) (primeEdges A) d.1 d.2 = pocket A v w)).erase
    (Erdos99.toC v, Erdos99.toC w)
noncomputable def edgeDarts (A : Finset R2d) (v w : R2d) : Finset (ℂ × ℂ) :=
  if dist v w = 1 then {(Erdos99.toC w, Erdos99.toC v)} else pocketDarts A v w
theorem mem_edgesT {A : Finset R2d} {p : R2d × R2d} : p ∈ edgesT A ↔ IsEdgeT A p.1 p.2 := by
  unfold edgesT
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩
theorem one_le_dist_of_edgeT {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {v w : R2d} (hs : IsEdgeT A v w) : 1 ≤ dist v w :=
  hsep v ((mem_diamPoints A v).1 hs.1).1 w ((mem_diamPoints A w).1 hs.2.1).1 hs.2.2.1
theorem card_outerDarts {A : Finset R2d} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    ((uDarts (core A)).filter (fun d => uLeft (core A) d = outerFace (core A))).card =
      ellOut (core A) :=
  card_darts_leftFace (Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A)))
    (outerFace (core A))
theorem IsNormalForm.card_pocketDarts {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : R2d} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    (pocketDarts A v w).card =
      (EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w)).card - 1 := by
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hsC := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  obtain ⟨S, hFS, -, -, -, -⟩ := hA.pocket_count hTC hsep hSt hs hlong
  have hPf : pocket A v w ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A) :=
    hA.pocket_mem_primeFaces hsep hsC
  have hconv : Convex ℝ (pocket A v w) := by
    rw [hFS]
    exact (convex_convexHull ℝ _).interior
  have hmem : (Erdos99.toC v, Erdos99.toC w) ∈ (darts (Erdos99.cVerts (core A)) (primeEdges A)).filter
      (fun d => leftFace (Erdos99.cVerts (core A)) (primeEdges A) d.1 d.2 = pocket A v w) :=
    Finset.mem_filter.2 ⟨(mem_darts hP).2 (hullSide_mem_primeEdges hsC), rfl⟩
  unfold pocketDarts
  rw [Finset.card_erase_of_mem hmem, card_darts_leftFace hP,
    sideLen_eq_card_bdryEdges_of_convex hP hPf hconv]
theorem IsNormalForm.card_edgeDarts {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : R2d} (hs : IsEdgeT A v w) : (edgeDarts A v w).card = pocketB A v w := by
  unfold edgeDarts pocketB
  by_cases h1 : dist v w = 1
  · rw [if_pos h1, if_pos h1, Finset.card_singleton]
  · rw [if_neg h1, if_neg h1]
    exact hA.card_pocketDarts hTC hsep hSt hs
      (lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs) (Ne.symm h1))
theorem IsNormalForm.edgeDarts_subset {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : R2d} (hs : IsEdgeT A v w) :
    edgeDarts A v w ⊆ (uDarts (core A)).filter (fun d => uLeft (core A) d = outerFace (core A)) := by
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hcc := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hvC : v ∈ core A := hTC hs.1
  have hwC : w ∈ core A := hTC hs.2.1
  intro d hd
  unfold edgeDarts at hd
  by_cases h1 : dist v w = 1
  · rw [if_pos h1, Finset.mem_singleton] at hd
    subst hd
    have he : s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cUnitEdges (core A) :=
      (mk_mem_cUnitEdges (core A) v w).2 ⟨hvC, hwC, h1⟩
    exact Finset.mem_filter.2 ⟨(mem_darts hPC).2 (swap_mem_edges he),
      rightFace_eq_outerFace_of_unit hsep hcc he⟩
  · rw [if_neg h1] at hd
    have hlong : 1 < dist v w := lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs) (Ne.symm h1)
    obtain ⟨S, -, hbd, -, hunit, -⟩ := hA.pocket_count hTC hsep hSt hs hlong
    have hPf : pocket A v w ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A) :=
      hA.pocket_mem_primeFaces hsep hcc
    unfold pocketDarts at hd
    obtain ⟨hdne, hd'⟩ := Finset.mem_erase.1 hd
    obtain ⟨hdD, hdL⟩ := Finset.mem_filter.1 hd'
    have hdE' := (mem_darts hP).1 hdD
    have hbdry : s(d.1, d.2) ∈ EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) :=
      (mem_bdryEdges_iff hP hdE' hPf).2 (Or.inl hdL)
    rw [hbd] at hbdry
    have hne : s(d.1, d.2) ≠ s(Erdos99.toC v, Erdos99.toC w) := by
      intro heq
      rcases Sym2.eq_iff.1 heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hdne (Prod.ext h1' h2')
      · rw [h1', h2'] at hdL
        exact hA.rightFace_ne_pocket hsep hcc hcc hlong hdL
    obtain ⟨a, haC, b, hbC, hab, hdab⟩ := hunit _ hbdry hne
    have hdE : s(d.1, d.2) ∈ Erdos99.cUnitEdges (core A) := by
      rw [hdab]
      exact (mk_mem_cUnitEdges (core A) a b).2 ⟨haC, hbC, hab⟩
    refine Finset.mem_filter.2 ⟨(mem_darts hPC).2 hdE, ?_⟩
    have hsub : leftFace (Erdos99.cVerts (core A)) (primeEdges A) d.1 d.2 ⊆
        leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2 :=
      leftFace_subset hP hPC (subset_refl _) Finset.subset_union_left hdE
    obtain ⟨y, hy⟩ := face_nonempty hPf
    have hy' : y ∈ leftFace (Erdos99.cVerts (core A)) (primeEdges A) d.1 d.2 := by
      rw [hdL]
      exact hy
    exact face_eq_of_mem (leftFace_mem_faces hPC hdE) (outerFace_spec (core A) hsC).1 (hsub hy')
      (hA.pocket_subset_outerFace hsep hcc hlong hy)
theorem IsNormalForm.edgeDarts_disjoint {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {p q : R2d × R2d} (hp : p ∈ edgesT A) (hq : q ∈ edgesT A) (hpq : p ≠ q) :
    Disjoint (edgeDarts A p.1 p.2) (edgeDarts A q.1 q.2) := by
  obtain ⟨v, w⟩ := p
  obtain ⟨v', w'⟩ := q
  have hs : IsEdgeT A v w := mem_edgesT.1 hp
  have hs' : IsEdgeT A v' w' := mem_edgesT.1 hq
  have hcc := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hcc' := (hA.isCcwHullSide_core_iff_edgeT hTC v' w').2 hs'
  rw [Finset.disjoint_left]
  intro d hd hd'
  simp only at hd hd'
  unfold edgeDarts at hd hd'
  by_cases h1 : dist v w = 1 <;> by_cases h2 : dist v' w' = 1
  · rw [if_pos h1, Finset.mem_singleton] at hd
    rw [if_pos h2, Finset.mem_singleton] at hd'
    rw [hd] at hd'
    obtain ⟨h3, h4⟩ := Prod.mk.inj hd'
    apply hpq
    rw [Erdos99.toC.injective h3, Erdos99.toC.injective h4]
  · rw [if_pos h1, Finset.mem_singleton] at hd
    rw [if_neg h2] at hd'
    unfold pocketDarts at hd'
    have hL := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hd')).2
    rw [hd] at hL
    exact hA.rightFace_ne_pocket hsep hcc hcc'
      (lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs') (Ne.symm h2)) hL
  · rw [if_neg h1] at hd
    rw [if_pos h2, Finset.mem_singleton] at hd'
    unfold pocketDarts at hd
    have hL := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hd)).2
    rw [hd'] at hL
    exact hA.rightFace_ne_pocket hsep hcc' hcc
      (lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs) (Ne.symm h1)) hL
  · rw [if_neg h1] at hd
    rw [if_neg h2] at hd'
    unfold pocketDarts at hd hd'
    have hL := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hd)).2
    have hL' := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hd')).2
    rw [hL] at hL'
    obtain ⟨rfl, rfl⟩ := hA.pocket_inj hTC hsep hSt hs
      (lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs) (Ne.symm h1)) hs'
      (lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs') (Ne.symm h2)) hL'
    exact hpq rfl
theorem IsNormalForm.sum_pocketB_le_ellOut {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q) :
    ∑ p ∈ edgesT A, pocketB A p.1 p.2 ≤ ellOut (core A) := by
  have hdisj : ((edgesT A : Set (R2d × R2d))).PairwiseDisjoint (fun p => edgeDarts A p.1 p.2) :=
    fun p hp q hq hpq => hA.edgeDarts_disjoint hTC hsep hSt hp hq hpq
  calc ∑ p ∈ edgesT A, pocketB A p.1 p.2 = ∑ p ∈ edgesT A, (edgeDarts A p.1 p.2).card :=
        Finset.sum_congr rfl (fun p hp => (hA.card_edgeDarts hTC hsep hSt (mem_edgesT.1 hp)).symm)
    _ = ((edgesT A).biUnion (fun p => edgeDarts A p.1 p.2)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((uDarts (core A)).filter (fun d => uLeft (core A) d = outerFace (core A))).card :=
        Finset.card_le_card (Finset.biUnion_subset.2
          (fun p hp => hA.edgeDarts_subset hTC hsep hSt (mem_edgesT.1 hp)))
    _ = ellOut (core A) := card_outerDarts hsep
theorem IsLexMinimalOptimum.sum_pocketB_le_ellOut {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) : ∑ p ∈ edgesT A, pocketB A p.1 p.2 ≤ ellOut (core A) :=
  h.isNormalForm.sum_pocketB_le_ellOut (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq)
theorem IsNormalForm.dist_le_pocketB {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : R2d} (hs : IsEdgeT A v w) : dist v w ≤ (pocketB A v w : ℝ) := by
  unfold pocketB
  by_cases h1 : dist v w = 1
  · rw [if_pos h1, h1, Nat.cast_one]
  · rw [if_neg h1]
    have hlong : 1 < dist v w := lt_of_le_of_ne (one_le_dist_of_edgeT hsep hs) (Ne.symm h1)
    obtain ⟨S, -, hbd, -, -, hlt⟩ := hA.pocket_count hTC hsep hSt hs hlong
    rw [hbd]
    have h0 : (0 : ℝ) < ((Erdos99.cSides S).card : ℝ) := by linarith
    have hpos : 1 ≤ (Erdos99.cSides S).card := Nat.succ_le_of_lt (Nat.cast_pos.1 h0)
    rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith
theorem IsNormalForm.sum_dist_le_ellOut {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q) :
    ∑ p ∈ edgesT A, dist p.1 p.2 ≤ (ellOut (core A) : ℝ) := by
  have h1 : ∑ p ∈ edgesT A, dist p.1 p.2 ≤ ∑ p ∈ edgesT A, (pocketB A p.1 p.2 : ℝ) :=
    Finset.sum_le_sum (fun p hp => hA.dist_le_pocketB hTC hsep hSt (mem_edgesT.1 hp))
  have h2 : ((∑ p ∈ edgesT A, pocketB A p.1 p.2 : ℕ) : ℝ) ≤ (ellOut (core A) : ℝ) := by
    exact_mod_cast hA.sum_pocketB_le_ellOut hTC hsep hSt
  rw [Nat.cast_sum] at h2
  linarith
theorem IsLexMinimalOptimum.sum_dist_le_ellOut {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) : ∑ p ∈ edgesT A, dist p.1 p.2 ≤ (ellOut (core A) : ℝ) :=
  h.isNormalForm.sum_dist_le_ellOut (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq)
theorem IsNormalForm.two_mul_diam_le_ellOut {A : Finset R2d} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : R2d => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    (hne : A.Nonempty) :
    2 * Metric.diam (A : Set R2d) ≤ (ellOut (core A) : ℝ) := by
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := exists_dist_eq_diam A hne
  have hp0C : p0 ∈ core A := hTC ((mem_diamPoints A p0).2 ⟨hp0, q0, hq0, hpq0⟩)
  obtain ⟨t, -, htT, d0, -, -, -, -, hiffC, hbound⟩ := hA.exists_outerWalk hsep hp0C
  obtain ⟨htA, t', ht'A, htt'⟩ := (mem_diamPoints A t).1 htT
  have ht'T : t' ∈ diamPoints A :=
    (mem_diamPoints A t').2 ⟨ht'A, t, htA, by rw [dist_comm]; exact htt'⟩
  have ht'C : t' ∈ core A := hTC ht'T
  obtain ⟨-, u0, hu0A, ht'u0⟩ := (mem_core A t').1 ht'C
  have hu0C : u0 ∈ core A := (mem_core A u0).2 ⟨hu0A, t', ht'A, by rw [dist_comm]; exact ht'u0⟩
  obtain ⟨u, huE, huL⟩ := exists_outerDart hsC hCA ht'C ht'T hu0C ht'u0
  have hKC : unitComp (core A) p0 ⊆ core A := unitComp_subset
  have hsK : Erdos99.IsSeparated (unitComp (core A) p0) := isSeparated_of_subset hsep (hKC.trans hCA)
  have hPK := Erdos99.cUnitEdges_isPlaneGraph hsK
  have ht'K : t' ∈ unitComp (core A) p0 := by
    refine mem_unitComp.2 ⟨ht'C, ?_⟩
    exact Relation.ReflTransGen.lift Erdos99.toC
      (fun a b hab => (mk_mem_cUnitEdges (core A) a b).2 hab) _ _ (hSt p0 hp0C t' ht'C)
  have ht'K' : Erdos99.toC.symm (Erdos99.toC t') ∈ unitComp (core A) p0 := by
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact ht'K
  have huK : s(u, Erdos99.toC t') ∈ Erdos99.cUnitEdges (unitComp (core A) p0) :=
    swap_mem_edges (mem_cUnitEdges_comp ht'K' (swap_mem_edges huE))
  have hdK : (u, Erdos99.toC t') ∈ uDarts (unitComp (core A) p0) := (mem_darts hPK).2 huK
  have hdW : (u, Erdos99.toC t') ∈ walkOf (unitComp (core A) p0) d0 := (hiffC _ hdK).2 huL
  have h2 := hbound (u, Erdos99.toC t') hdW (Erdos99.toC t') (right_mem_segment ℝ u (Erdos99.toC t'))
  rw [Erdos99.toC.dist_map, dist_comm, htt'] at h2
  have hsub : walkOf (unitComp (core A) p0) d0 ⊆
      (uDarts (core A)).filter (fun d => uLeft (core A) d = outerFace (core A)) := by
    intro d hd
    have hdK' := (mem_orbitIn.1 hd).1
    refine Finset.mem_filter.2 ⟨?_, (hiffC d hdK').1 hd⟩
    have hdE := (mem_darts hPK).1 hdK'
    obtain ⟨ha, hb, hab⟩ := (mk_mem_cUnitEdges' _ d.1 d.2).1 hdE
    exact (mem_darts hPC).2 ((mk_mem_cUnitEdges' _ d.1 d.2).2 ⟨hKC ha, hKC hb, hab⟩)
  have hcard := Finset.card_le_card hsub
  rw [card_outerDarts hsep] at hcard
  have hcard' : ((walkOf (unitComp (core A) p0) d0).card : ℝ) ≤ (ellOut (core A) : ℝ) := by
    exact_mod_cast hcard
  linarith
theorem IsLexMinimalOptimum.two_mul_diam_le_ellOut {n : ℕ} {A : Finset R2d}
    (h : IsLexMinimalOptimum n A) : 2 * Metric.diam (A : Set R2d) ≤ (ellOut (core A) : ℝ) := by
  obtain ⟨p, hp⟩ := core_nonempty A h.1.1.2.1
  exact h.isNormalForm.two_mul_diam_le_ellOut (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq) ⟨p, core_subset A hp⟩
end Erdos99Lean
end

section -- Erdos99Lean.PocketTriangle
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem det2_eq_sin_sub {e x y : R2d} (he : e ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hx : 0 ≤ σ * Erdos99.det2 e x) (hy : 0 ≤ σ * Erdos99.det2 e y) :
    σ * Erdos99.det2 x y = ‖x‖ * ‖y‖ *
      Real.sin (InnerProductGeometry.angle e y - InnerProductGeometry.angle e x) := by
  have he' : 0 < ‖e‖ := norm_pos_iff.2 he
  obtain ⟨cx, sx⟩ := cos_sin_of_det2 hσ hx
  obtain ⟨cy, sy⟩ := cos_sin_of_det2 hσ hy
  have hid : ‖e‖ ^ 2 * (σ * Erdos99.det2 x y) =
      inner ℝ x e * (σ * Erdos99.det2 e y) - (σ * Erdos99.det2 e x) * inner ℝ y e := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [E99.Skeleton.inner_eq_coord, det2_eq]
    ring
  have h2 : ‖e‖ ^ 2 * (σ * Erdos99.det2 x y) = ‖e‖ ^ 2 * (‖x‖ * ‖y‖ *
      Real.sin (InnerProductGeometry.angle e y - InnerProductGeometry.angle e x)) := by
    rw [hid, cx, cy, sx, sy, Real.sin_sub]
    ring
  exact mul_left_cancel₀ (pow_ne_zero 2 he'.ne') h2
theorem det2_cone_nonpos {e c s W : R2d} {σ : ℝ} (hpos : 0 < σ * Erdos99.det2 e c)
    (hs1 : 0 ≤ σ * Erdos99.det2 e s) (hs2 : σ * Erdos99.det2 c s ≤ 0)
    (hW1 : σ * Erdos99.det2 W e ≤ 0) (hW2 : σ * Erdos99.det2 W c ≤ 0) :
    σ * Erdos99.det2 W s ≤ 0 := by
  have key : (σ * Erdos99.det2 e c) * (σ * Erdos99.det2 W s) =
      (-(σ * Erdos99.det2 c s)) * (σ * Erdos99.det2 W e) +
        (σ * Erdos99.det2 e s) * (σ * Erdos99.det2 W c) := by
    simp only [det2_eq]
    ring
  have h1 : (-(σ * Erdos99.det2 c s)) * (σ * Erdos99.det2 W e) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hW1
  have h2 : (σ * Erdos99.det2 e s) * (σ * Erdos99.det2 W c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hs1 hW2
  by_contra hcon
  push Not at hcon
  have h3 := mul_pos hpos hcon
  linarith
theorem exists_segment_interior {S : Finset ℂ} (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    {a b c u₀ : R2d} (haS : Erdos99.toC a ∈ S) (hbS : Erdos99.toC b ∈ S) (hcS : Erdos99.toC c ∈ S)
    (hdet : Erdos99.det2 (b - a) (c - a) ≠ 0) {D α β : ℝ} (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β)
    (hcr : D • (u₀ - a) = α • (b - a) + β • (c - a)) :
    ∃ x ∈ segment ℝ a u₀, Erdos99.toC x ∈ interior (convexHull ℝ (S : Set ℂ)) := by
  have hK : 0 < α + β := by linarith
  have hK' : α + β ≠ 0 := hK.ne'
  have hs0 : 0 < β / (α + β) := div_pos hβ hK
  have hs1 : β / (α + β) < 1 := (div_lt_one hK).2 (by linarith)
  have hdet' : Erdos99.det2 (b - a) ((1 / 2 : ℝ) • (a + c) - a) ≠ 0 := by
    have e : Erdos99.det2 (b - a) ((1 / 2 : ℝ) • (a + c) - a) = (1 / 2) * Erdos99.det2 (b - a) (c - a) := by
      simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) hdet
  have hP := toC_mem_interior_of_four hint haS hbS haS hcS hdet' hs0 hs1
  obtain ⟨P, hPdef⟩ : ∃ P : R2d, P = (1 - β / (α + β)) • ((1 / 2 : ℝ) • (a + b)) +
      (β / (α + β)) • ((1 / 2 : ℝ) • (a + c)) := ⟨_, rfl⟩
  rw [← hPdef] at hP
  have hKinv : (α + β) * (α + β)⁻¹ = 1 := mul_inv_cancel₀ hK'
  have hsa : (α + β) * (1 - β / (α + β)) = α := by
    rw [div_eq_mul_inv]
    linear_combination (-β) * hKinv
  have hsb : (α + β) * (β / (α + β)) = β := by
    rw [div_eq_mul_inv]
    linear_combination β * hKinv
  have e1 : (α + β) • (P - a) = (1 / 2 : ℝ) • (((α + β) * (1 - β / (α + β))) • (b - a) +
      ((α + β) * (β / (α + β))) • (c - a)) := by
    rw [hPdef]
    module
  rw [hsa, hsb, ← hcr] at e1
  set τ : ℝ := (α + β)⁻¹ * (1 / 2) * D with hτ
  have hτ0 : 0 < τ := mul_pos (mul_pos (inv_pos.2 hK) (by norm_num)) hD
  have e2 : P - a = τ • (u₀ - a) := by
    rw [← inv_smul_smul₀ hK' (P - a), e1, hτ]
    module
  have hPa : P = a + τ • (u₀ - a) := by
    rw [← e2]
    abel
  have hc0 : 0 < 1 / (1 + τ) := one_div_pos.2 (by linarith)
  have hc1 : 1 / (1 + τ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hcτ : 1 / (1 + τ) * τ ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    linarith
  refine ⟨(1 / (1 + τ)) • P + (1 - 1 / (1 + τ)) • a, ?_, ?_⟩
  · refine ⟨1 - 1 / (1 + τ) * τ, 1 / (1 + τ) * τ, by linarith, mul_nonneg hc0.le hτ0.le, by ring, ?_⟩
    rw [hPa]
    module
  · have hacl : Erdos99.toC a ∈ closure (convexHull ℝ (S : Set ℂ)) :=
      subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.2 haS))
    apply (convex_convexHull ℝ (S : Set ℂ)).openSegment_interior_closure_subset_interior hP hacl
    rw [mem_openSegment_toC, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨1 / (1 + τ), 1 - 1 / (1 + τ), hc0, by linarith, by ring, rfl⟩
theorem convexHull_det2_nonneg {S : Finset ℂ} {W p : R2d}
    (hS : ∀ z ∈ S, 0 ≤ Erdos99.det2 W (Erdos99.toC.symm z - p)) {z : ℂ}
    (hz : z ∈ convexHull ℝ (S : Set ℂ)) : 0 ≤ Erdos99.det2 W (Erdos99.toC.symm z - p) := by
  have hconv : Convex ℝ {z : ℂ | 0 ≤ Erdos99.det2 W (Erdos99.toC.symm z - p)} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul]
    have e : Erdos99.det2 W (s • Erdos99.toC.symm x + t • Erdos99.toC.symm y - p) =
        s * Erdos99.det2 W (Erdos99.toC.symm x - p) + t * Erdos99.det2 W (Erdos99.toC.symm y - p) := by
      simp only [det2_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (W 0 * p 1 - W 1 * p 0) * hst
    rw [e]
    have h1 := mul_nonneg hs hx
    have h2 := mul_nonneg ht hy
    linarith
  exact convexHull_min (fun z hz => hS z (Finset.mem_coe.1 hz)) hconv hz
theorem vertex_le_unit {A : Finset R2d} {S : Finset ℂ} {Q : Set ℂ}
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) (hQ : Q = interior (convexHull ℝ (S : Set ℂ)))
    (hfree : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ Q)
    {a b c : R2d} (haA : a ∈ A) (haS : Erdos99.toC a ∈ S) (hbS : Erdos99.toC b ∈ S) (hcS : Erdos99.toC c ∈ S)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < σ * Erdos99.det2 (b - a) (c - a)) (hab : 1 ≤ dist a b)
    (hedge : ∀ y ∈ A, dist a y = 1 → y ∈ segment ℝ a b → False)
    {u₀ : R2d} (hu₀ : u₀ ∈ A) (hau₀ : dist a u₀ = 1) (hside : 0 ≤ σ * Erdos99.det2 (b - a) (u₀ - a)) :
    ∠ b a c ≤ ∠ b a u₀ := by
  have hang : ∀ x : R2d, ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  rw [hang, hang]
  by_contra hlt
  push Not at hlt
  have he : b - a ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp [det2_eq] at hpos
  have hc : c - a ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp [det2_eq] at hpos
  have hx₀ : ‖u₀ - a‖ = 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact hau₀
  have hφπ := InnerProductGeometry.angle_le_pi (b - a) (c - a)
  rcases (InnerProductGeometry.angle_nonneg (b - a) (u₀ - a)).lt_or_eq with hφ | hφ
  ·
    have h1 := det2_eq_sin_sub he hσ hside hpos.le
    have h2 := (cos_sin_of_det2 hσ hside).2
    have hα : 0 < σ * Erdos99.det2 (u₀ - a) (c - a) := by
      rw [h1, hx₀, one_mul]
      exact mul_pos (norm_pos_iff.2 hc) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hβ : 0 < σ * Erdos99.det2 (b - a) (u₀ - a) := by
      rw [h2, hx₀, one_mul]
      exact mul_pos (norm_pos_iff.2 he) (Real.sin_pos_of_pos_of_lt_pi hφ (by linarith))
    have hcr : (σ * Erdos99.det2 (b - a) (c - a)) • (u₀ - a) =
        (σ * Erdos99.det2 (u₀ - a) (c - a)) • (b - a) + (σ * Erdos99.det2 (b - a) (u₀ - a)) • (c - a) := by
      calc (σ * Erdos99.det2 (b - a) (c - a)) • (u₀ - a)
          = σ • (Erdos99.det2 (b - a) (c - a) • (u₀ - a)) := mul_smul _ _ _
        _ = σ • (Erdos99.det2 (u₀ - a) (c - a) • (b - a) + Erdos99.det2 (b - a) (u₀ - a) • (c - a)) := by
            rw [det2_cramer (b - a) (c - a) (u₀ - a)]
        _ = _ := by module
    have hdet : Erdos99.det2 (b - a) (c - a) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x, hx, hxQ⟩ := exists_segment_interior hint haS hbS hcS hdet hpos hα hβ hcr
    exact hfree a haA u₀ hu₀ hau₀ x hx (by rw [hQ]; exact hxQ)
  ·
    obtain ⟨-, r, hr, hx⟩ := InnerProductGeometry.angle_eq_zero_iff.1 hφ.symm
    have hnorm : r * dist a b = 1 := by
      have e := congrArg norm hx
      rw [norm_smul, Real.norm_of_nonneg hr.le, hx₀] at e
      rw [dist_comm, dist_eq_norm]
      linarith
    have hr1 : r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hab hr.le]
    apply hedge u₀ hu₀ hau₀
    refine ⟨1 - r, r, by linarith, hr.le, by ring, ?_⟩
    have hu : u₀ = a + r • (b - a) := by
      rw [← hx]
      abel
    rw [hu]
    module
theorem vertex_bound {A : Finset R2d} {S : Finset ℂ} {Q : Set ℂ}
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) (hQ : Q = interior (convexHull ℝ (S : Set ℂ)))
    (hfree : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ Q)
    {a b c : R2d} (haA : a ∈ A) (haS : Erdos99.toC a ∈ S) (hbS : Erdos99.toC b ∈ S) (hcS : Erdos99.toC c ∈ S)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < σ * Erdos99.det2 (b - a) (c - a)) (hab : 1 ≤ dist a b)
    (hedge : ∀ y ∈ A, dist a y = 1 → y ∈ segment ℝ a b → False)
    (hunit : ∀ u ∈ A, dist a u = 1 → 0 ≤ σ * Erdos99.det2 (b - a) (u - a))
    {μ θ : ℝ} (hμ : IsLeastUnitAngle A a b μ) (hμθ : μ ≤ θ) {W : R2d}
    (hW : 0 ≤ σ * Erdos99.det2 (b - a) (W - a)) (hθW : ∠ b a W = θ) :
    0 < ∠ b a c ∧ ∠ b a c ≤ θ ∧ σ * Erdos99.det2 (W - a) (c - a) ≤ 0 := by
  have hang : ∀ x : R2d, ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  have he : b - a ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp [det2_eq] at hpos
  obtain ⟨⟨u₀, hu₀, hau₀, hμu₀⟩, -⟩ := hμ
  have hle : ∠ b a c ≤ θ := by
    have h1 := vertex_le_unit hint hQ hfree haA haS hbS hcS hσ hpos hab hedge hu₀ hau₀ (hunit u₀ hu₀ hau₀)
    linarith
  have h2 := (cos_sin_of_det2 hσ hpos.le).2
  have hpos' : 0 < ∠ b a c := by
    rw [hang]
    rcases (InnerProductGeometry.angle_nonneg (b - a) (c - a)).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.sin_zero, mul_zero] at h2
      linarith
  refine ⟨hpos', hle, ?_⟩
  have h1 := det2_eq_sin_sub he hσ hpos.le hW
  have hswap : σ * Erdos99.det2 (W - a) (c - a) = -(σ * Erdos99.det2 (c - a) (W - a)) := by
    simp only [det2_eq]
    ring
  rw [hswap, h1, ← hang, ← hang, hθW]
  have hθπ : θ ≤ Real.pi := by
    rw [← hθW]
    exact EuclideanGeometry.angle_le_pi _ _ _
  have hsin : 0 ≤ Real.sin (θ - ∠ b a c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 := mul_nonneg (mul_nonneg (norm_nonneg (c - a)) (norm_nonneg (W - a))) hsin
  linarith
theorem IsLexMinimalOptimum.b3a {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A) {v w : R2d}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {θm θp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hθp : IsLargestPartnerAngle A w v θp) {wm wp : R2d} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set R2d)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set R2d)) (hθwp : ∠ v w wp = θp) :
    (0 < θm ∧ θm < Real.pi / 2) ∧ (0 < θp ∧ θp < Real.pi / 2) ∧ 0 < Real.pi - θm - θp ∧
    Erdos99.det2 (wm - v) (w - v) < 0 ∧ 0 < Erdos99.det2 (wp - w) (v - w) ∧
    ∀ z ∈ pocket A v w,
      0 ≤ Erdos99.det2 (w - v) (Erdos99.toC.symm z - v) ∧
      Erdos99.det2 (wm - v) (Erdos99.toC.symm z - v) ≤ 0 ∧
      0 ≤ Erdos99.det2 (wp - w) (Erdos99.toC.symm z - w) := by
  have hmin : IsMinimalOptimum n A := h.1
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := h.1.1.2.1.1
  have hD : 0 < Metric.diam (A : Set R2d) := lt_of_lt_of_le zero_lt_one (one_le_diam A hmin.1.2.1)
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hvw : v ≠ w := hs.2.2.1
  have hsC := (h.isCcwHullSide_core_iff_edgeT v w).2 hs
  have hleft : ∀ x ∈ core A, 0 ≤ Erdos99.det2 (w - v) (x - v) := hsC.2.2.2
  have hcore : ∀ a ∈ A, ∀ x ∈ A, (dist a x = Metric.diam (A : Set R2d) ∨ dist a x = 1) → x ∈ core A := by
    intro a ha x hx hax
    rcases hax with hax | hax
    · exact diamPoints_subset_core n A h ((mem_diamPoints A x).2 ⟨hx, a, ha, by rw [dist_comm]; exact hax⟩)
    · exact (mem_core A x).2 ⟨hx, a, ha, by rw [dist_comm]; exact hax⟩
  have hflip : ∀ y : R2d, -1 * Erdos99.det2 (v - w) (y - w) = Erdos99.det2 (w - v) (y - v) := by
    intro y
    simp only [det2_eq, PiLp.sub_apply]
    ring
  obtain ⟨-, ⟨μm, hμm⟩, -, ⟨μp, hμp⟩⟩ := h.exists_angles hs
  obtain ⟨hμθm, hθm2, hμθp, hθp2⟩ := h.b2_prime hs hθm hμm hθp hμp
  obtain ⟨hPf, -, -, -, -, hfree, S, hSsub, hext, hFS, -, hside, -⟩ := h.pocket_spec_T hs hlong
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := by
    obtain ⟨x, hx, hxP⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    refine ⟨x, ?_⟩
    rw [← hFS, hxP]
    exact mem_connectedComponentIn hx
  have hX : InConvexPosition (cornersR S) := by
    intro x hx
    have hc : Erdos99.cVerts (cornersR S) = S := Erdos99.cVerts_image_symm S
    have h' := Erdos99.mem_hullVertices_of_isHV hx (by rw [hc]; exact hext _ ((mem_cornersR S x).1 hx))
    exact (Finset.mem_filter.1 h').2
  have h3 : 3 ≤ (cornersR S).card := by
    rw [card_cornersR]
    exact Erdos99.three_le_card_of_interior hint
  have hXcore : ∀ x ∈ cornersR S, x ∈ core A := by
    intro x hx
    have h' := hSsub ((mem_cornersR S x).1 hx)
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply] at h'
    exact h'
  obtain ⟨hvS, hwS⟩ := mem_of_mem_cSides hside
  have hvX : v ∈ cornersR S := (mem_cornersR S v).2 hvS
  have hwX : w ∈ cornersR S := (mem_cornersR S w).2 hwS
  have hsideX : IsSide (cornersR S) v w := ⟨hvX, hwX, hvw, fun c hc => hleft c (hXcore c hc)⟩
  obtain ⟨a', u, hva', huv, ha'u⟩ := exists_two_sides_at hX h3 hvX
  obtain ⟨x, _b, hwx, -⟩ := exists_two_sides_at hX h3 hwX
  have huX : u ∈ cornersR S := huv.1
  have hxX : x ∈ cornersR S := hwx.2.1
  have huw : u ≠ w := fun e => ha'u ((IsSide.succ_unique hX hva' hsideX).trans e.symm)
  have hxw : x ≠ w := Ne.symm hwx.2.2.1
  have hxv : x ≠ v := by
    intro e
    rw [e] at hwx
    exact not_isSide_both hX h3 hsideX hwx
  have hu_pos : 0 < Erdos99.det2 (w - v) (u - v) := det2_pos_of_isSide hX hsideX huX huv.2.2.1 huw
  have hx_pos : 0 < Erdos99.det2 (w - v) (x - v) := det2_pos_of_isSide hX hsideX hxX hxv hxw
  have huS : Erdos99.toC u ∈ S := (mem_cornersR S u).1 huX
  have hxS : Erdos99.toC x ∈ S := (mem_cornersR S x).1 hxX
  have hon : ∀ y ∈ core A, y ∈ segment ℝ v w → y = v ∨ y = w := by
    intro y hyC hyseg
    have hG := (h.isNormalForm.primeEdges_isPlaneGraph hsep).vertex_mem _ (hullSide_mem_primeEdges hsC)
      (Erdos99.toC y) (by rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]; exact hyC)
      (by rw [Erdos99.mem_edgeSeg_toC, LinearIsometryEquiv.symm_apply_apply]; exact hyseg)
    rcases Sym2.mem_iff.1 hG with e | e
    · exact Or.inl (Erdos99.toC.injective e)
    · exact Or.inr (Erdos99.toC.injective e)
  have hedge_v : ∀ y ∈ A, dist v y = 1 → y ∈ segment ℝ v w → False := by
    intro y hy hvy hyseg
    rcases hon y (hcore v hvA y hy (Or.inr hvy)) hyseg with e | e
    · rw [e, dist_self] at hvy
      exact zero_ne_one hvy
    · rw [e] at hvy
      linarith
  have hedge_w : ∀ y ∈ A, dist w y = 1 → y ∈ segment ℝ w v → False := by
    intro y hy hwy hyseg
    rw [segment_symm] at hyseg
    rcases hon y (hcore w hwA y hy (Or.inr hwy)) hyseg with e | e
    · rw [e, dist_comm] at hwy
      linarith
    · rw [e, dist_self] at hwy
      exact zero_ne_one hwy
  have hunit_v : ∀ u₀ ∈ A, dist v u₀ = 1 → 0 ≤ 1 * Erdos99.det2 (w - v) (u₀ - v) := by
    intro u₀ hu₀ h1
    rw [one_mul]
    exact hleft u₀ (hcore v hvA u₀ hu₀ (Or.inr h1))
  have hunit_w : ∀ u₀ ∈ A, dist w u₀ = 1 → 0 ≤ -1 * Erdos99.det2 (v - w) (u₀ - w) := by
    intro u₀ hu₀ h1
    rw [hflip]
    exact hleft u₀ (hcore w hwA u₀ hu₀ (Or.inr h1))
  have hwm_side : 0 ≤ 1 * Erdos99.det2 (w - v) (wm - v) := by
    rw [one_mul]
    exact hleft wm (hcore v hvA wm hwm (Or.inl hvwm))
  have hwp_side : 0 ≤ -1 * Erdos99.det2 (v - w) (wp - w) := by
    rw [hflip]
    exact hleft wp (hcore w hwA wp hwp (Or.inl hwwp))
  have hposw : 0 < -1 * Erdos99.det2 (v - w) (x - w) := by
    rw [hflip]
    exact hx_pos
  obtain ⟨hVv0, hVv1, hVv2⟩ := vertex_bound hint hFS hfree hvA hvS hwS huS (Or.inl rfl)
    (by rw [one_mul]; exact hu_pos) hlong.le hedge_v hunit_v hμm hμθm hwm_side hθwm
  obtain ⟨hVw0, hVw1, hVw2⟩ := vertex_bound hint hFS hfree hwA hwS hvS hxS (Or.inr rfl)
    hposw (by rw [dist_comm]; exact hlong.le) hedge_w hunit_w hμp hμθp hwp_side hθwp
  have harc : 0 < Real.arcsin (dist v w / (2 * Metric.diam (A : Set R2d))) :=
    Real.arcsin_pos.2 (div_pos (by linarith) (by linarith))
  have hθm0 : 0 < θm := lt_of_lt_of_le hVv0 hVv1
  have hθp0 : 0 < θp := lt_of_lt_of_le hVw0 hVw1
  have hθm1 : θm < Real.pi / 2 := by linarith
  have hθp1 : θp < Real.pi / 2 := by linarith
  have hang : ∀ a b x : R2d, ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro a b x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  have hwmv : wm - v ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0, dist_self] at hvwm
    linarith
  have hwpw : wp - w ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0, dist_self] at hwwp
    linarith
  have hwv : w - v ≠ 0 := sub_ne_zero.2 (Ne.symm hvw)
  have hvw' : v - w ≠ 0 := sub_ne_zero.2 hvw
  have hsm := (cos_sin_of_det2 (Or.inl rfl) hwm_side).2
  have hsp := (cos_sin_of_det2 (Or.inr rfl) hwp_side).2
  rw [← hang, hθwm] at hsm
  rw [← hang, hθwp] at hsp
  have hsinm : 0 < Real.sin θm := Real.sin_pos_of_pos_of_lt_pi hθm0 (by linarith)
  have hsinp : 0 < Real.sin θp := Real.sin_pos_of_pos_of_lt_pi hθp0 (by linarith)
  have hHm : Erdos99.det2 (wm - v) (w - v) < 0 := by
    have e : Erdos99.det2 (wm - v) (w - v) = -(1 * Erdos99.det2 (w - v) (wm - v)) := by
      simp only [det2_eq]
      ring
    rw [e, hsm]
    have := mul_pos (mul_pos (norm_pos_iff.2 hwmv) (norm_pos_iff.2 hwv)) hsinm
    linarith
  have hHp : 0 < Erdos99.det2 (wp - w) (v - w) := by
    have e : Erdos99.det2 (wp - w) (v - w) = -1 * Erdos99.det2 (v - w) (wp - w) := by
      simp only [det2_eq]
      ring
    rw [e, hsp]
    exact mul_pos (mul_pos (norm_pos_iff.2 hwpw) (norm_pos_iff.2 hvw')) hsinp
  refine ⟨⟨hθm0, hθm1⟩, ⟨hθp0, hθp1⟩, by linarith, hHm, hHp, ?_⟩
  have hcorner : ∀ s ∈ cornersR S, 0 ≤ Erdos99.det2 (w - v) (s - v) ∧
      Erdos99.det2 (wm - v) (s - v) ≤ 0 ∧ 0 ≤ Erdos99.det2 (wp - w) (s - w) := by
    intro s hs
    have c1 : 0 ≤ Erdos99.det2 (w - v) (s - v) := hsideX.2.2.2 s hs
    refine ⟨c1, ?_, ?_⟩
    · have hs2 : 1 * Erdos99.det2 (u - v) (s - v) ≤ 0 := by
        have e : 1 * Erdos99.det2 (u - v) (s - v) = -Erdos99.det2 (v - u) (s - u) := by
          simp only [det2_eq, PiLp.sub_apply]
          ring
        rw [e]
        linarith [huv.2.2.2 s hs]
      have := det2_cone_nonpos (e := w - v) (c := u - v) (s := s - v) (W := wm - v) (σ := 1)
        (by rw [one_mul]; exact hu_pos) (by rw [one_mul]; exact c1) hs2 (by rw [one_mul]; exact hHm.le) hVv2
      linarith
    · have hs1 : 0 ≤ -1 * Erdos99.det2 (v - w) (s - w) := by
        rw [hflip]
        exact c1
      have hs2 : -1 * Erdos99.det2 (x - w) (s - w) ≤ 0 := by
        linarith [hwx.2.2.2 s hs]
      have hW1 : -1 * Erdos99.det2 (wp - w) (v - w) ≤ 0 := by linarith
      have := det2_cone_nonpos hposw hs1 hs2 hW1 hVw2
      linarith
  have hS : ∀ z ∈ S, Erdos99.toC.symm z ∈ cornersR S := by
    intro z hz
    rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
    exact hz
  intro z hz
  rw [hFS] at hz
  have hz' := interior_subset hz
  refine ⟨convexHull_det2_nonneg (fun s hs => (hcorner _ (hS s hs)).1) hz', ?_,
    convexHull_det2_nonneg (fun s hs => (hcorner _ (hS s hs)).2.2) hz'⟩
  have hneg : ∀ y : R2d, Erdos99.det2 (v - wm) y = -Erdos99.det2 (wm - v) y := by
    intro y
    simp only [det2_eq, PiLp.sub_apply]
    ring
  have := convexHull_det2_nonneg (W := v - wm) (p := v)
    (fun s hs => by rw [hneg]; linarith [(hcorner _ (hS s hs)).2.1]) hz'
  rw [hneg] at this
  linarith
end Erdos99Lean
end

section -- E99Hoop.Cert.CircDigit
open scoped EuclideanGeometry
open Real
namespace E99Hoop.PairCert.CT
noncomputable section
set_option maxRecDepth 100000 in
def DigOK (sm d e : ℕ) (G : ℂ) : Prop := |(d : ℝ) - 2 ^ sm - 2 ^ sm * G.re| ≤ 1 ∧ |(e : ℝ) - 2 ^ sm - 2 ^ sm * G.im| ≤ 1
set_option maxRecDepth 100000 in
theorem pow_mul_X_le {k : ℕ} (hk : k ≤ 1000) : 2 ^ k * (rX + 1) ≤ rM := by
  have h1 : 2 ^ k * 2 ≤ rX := by
    rw [rX_eq, ← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := rX_pos
  rw [rM_eq]
  calc 2 ^ k * (rX + 1) ≤ 2 ^ k * (2 * rX) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ k * 2 * rX := by ring
    _ ≤ rX * rX := Nat.mul_le_mul_right _ h1
    _ ≤ rX * rX + 1 := Nat.le_succ _
set_option maxRecDepth 100000 in
theorem pow_le_rM {k : ℕ} (hk : k ≤ 1000) : 2 ^ k ≤ rM := (Nat.le_mul_of_pos_right _ (Nat.succ_pos rX)).trans (pow_mul_X_le hk)
set_option maxRecDepth 100000 in
theorem digR_cx {sm : ℕ} (hsm : sm ≤ 1000) (d e : ℕ) : Cx (digR sm d e) (((d : ℂ) + (e : ℂ) * Complex.I) + -(((2 ^ sm : ℕ) : ℂ) * (Complex.I + ((1 : ℕ) : ℂ)))) := by
  have h := pow_mul_X_le hsm
  unfold digR
  have hb : Nat.pow 2 sm = 2 ^ sm := rfl
  rw [hb]
  generalize 2 ^ sm = b at *
  exact ((Cx.nat d).add ((Cx.nat e).mul Cx.X)).add (((Cx.nat b).mul (Cx.X.add (Cx.nat 1))).neg h)
set_option maxRecDepth 100000 in
theorem sum8 {a b c : ℕ → ℂ} {m : ℕ → ℝ} {t : ℝ} (ha : ∀ j < 8, ‖a j‖ ≤ m j) (hb : ∀ j < 8, ‖b j - c j‖ ≤ t) (hc : ∀ j < 8, ‖c j‖ ≤ 1) (hm : ∀ j < 8, 0 ≤ m j) :
    ‖(∑ j ∈ Finset.range 8, a j * b j) - ∑ j ∈ Finset.range 8, a j * c j‖ ≤ (∑ j ∈ Finset.range 8, m j) * t ∧
      ‖∑ j ∈ Finset.range 8, a j * c j‖ ≤ ∑ j ∈ Finset.range 8, m j := by
  constructor
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (ha j hj') (hb j hj') (norm_nonneg _) (hm j hj')
  · refine norm_sum_le_of_le _ fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [norm_mul]
    calc _ ≤ m j * 1 := mul_le_mul (ha j hj') (hc j hj') (norm_nonneg _) (hm j hj')
      _ = m j := mul_one _
set_option maxRecDepth 100000 in
theorem norm_sc (z : ℤ × ℤ) : ‖zi (sc z)‖ ≤ (K2 : ℝ) * l1 z := by
  rw [zi_sc, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_zi z) (Nat.cast_nonneg _)
set_option maxRecDepth 100000 in
theorem S_ap {nd : Nd} {β : ℝ} (hn : NodeOK nd β) {w : CW} {r : IntWave} (h : CWOK w r) : ∃ S : ℂ,
    Cx (Nat.add (Nat.mul w.h0 nd.u0) (Nat.add (Nat.mul w.h1 nd.u1) (Nat.add (Nat.mul w.h2 nd.u2) (Nat.add (Nat.mul w.h3 nd.u3)
          (Nat.add (Nat.mul w.h4 nd.u4) (Nat.add (Nat.mul w.h5 nd.u5) (Nat.add (Nat.mul w.h6 nd.u6) (Nat.mul w.h7 nd.u7)))))))) S ∧
      ‖S / (2 ^ 630 * 2 ^ 21) - Sk r β / 2 ^ 21‖ ≤ (w.ck : ℝ) * (10000 * u100) ∧ ‖Sk r β / 2 ^ 21‖ ≤ (w.ck : ℝ) / 2 := by
  obtain ⟨z0, a0, b0⟩ := hn.u0
  obtain ⟨z1, a1, b1⟩ := hn.u1
  obtain ⟨z2, a2, b2⟩ := hn.u2
  obtain ⟨z3, a3, b3⟩ := hn.u3
  obtain ⟨z4, a4, b4⟩ := hn.u4
  obtain ⟨z5, a5, b5⟩ := hn.u5
  obtain ⟨z6, a6, b6⟩ := hn.u6
  obtain ⟨z7, a7, b7⟩ := hn.u7
  obtain ⟨-, ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩, ⟨-, -, -, hsum⟩, -⟩ := h
  have c0 := (e0 ▸ resi_cx (sc (hc r 0))).mul a0
  have c1 := (e1 ▸ resi_cx (sc (hc r 1))).mul a1
  have c2 := (e2 ▸ resi_cx (sc (hc r 2))).mul a2
  have c3 := (e3 ▸ resi_cx (sc (hc r 3))).mul a3
  have c4 := (e4 ▸ resi_cx (sc (hc r 4))).mul a4
  have c5 := (e5 ▸ resi_cx (sc (hc r 5))).mul a5
  have c6 := (e6 ▸ resi_cx (sc (hc r 6))).mul a6
  have c7 := (e7 ▸ resi_cx (sc (hc r 7))).mul a7
  refine ⟨_, c0.add (c1.add (c2.add (c3.add (c4.add (c5.add (c6.add c7)))))), ?_⟩
  have hs := sum8 (a := fun j => zi (sc (hc r j))) (m := fun j => (K2 : ℝ) * l1 (hc r j)) (t := (20000 : ℕ) * u100)
    (b := fun j => match j with
      | 0 => z0 / 2 ^ 630 | 1 => z1 / 2 ^ 630 | 2 => z2 / 2 ^ 630 | 3 => z3 / 2 ^ 630 | 4 => z4 / 2 ^ 630 | 5 => z5 / 2 ^ 630 | 6 => z6 / 2 ^ 630 | _ => z7 / 2 ^ 630)
    (c := fun j => match j with
      | 0 => ex (3 * β * (-7)) | 1 => ex (3 * β * (-5)) | 2 => ex (3 * β * (-3)) | 3 => ex (3 * β * (-1)) | 4 => ex (3 * β * 1) | 5 => ex (3 * β * 3)
      | 6 => ex (3 * β * 5) | _ => ex (3 * β * 7))
    (fun j _ => norm_sc _) (fun j hj => by interval_cases j; exact b0; exact b1; exact b2; exact b3; exact b4; exact b5; exact b6; exact b7) (fun j hj => by interval_cases j <;> exact norm_ex_le _)
    (fun j _ => by positivity)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  have hm : (K2 : ℝ) * l1 (hc r 0) + K2 * l1 (hc r 1) + K2 * l1 (hc r 2) + K2 * l1 (hc r 3) + K2 * l1 (hc r 4) + K2 * l1 (hc r 5) + K2 * l1 (hc r 6) +
      K2 * l1 (hc r 7) ≤ w.ck * 2 ^ 20 := by
    have : ((K2 * (l1 (hc r 0) + l1 (hc r 1) + l1 (hc r 2) + l1 (hc r 3) + l1 (hc r 4) + l1 (hc r 5) + l1 (hc r 6) + l1 (hc r 7)) : ℕ) : ℝ) ≤
        ((w.ck * 2 ^ 20 : ℕ) : ℝ) := by exact_mod_cast hsum
    push_cast at this
    linarith
  have hu := u100_pos
  have h21 : ‖(2 : ℂ) ^ 21‖ = 2 ^ 21 := by rw [norm_pow]; norm_num
  have h630 : (2 : ℂ) ^ 630 ≠ 0 := pow_ne_zero _ two_ne_zero
  constructor
  · have e : (zi (sc (hc r 0)) * z0 + (zi (sc (hc r 1)) * z1 + (zi (sc (hc r 2)) * z2 + (zi (sc (hc r 3)) * z3 + (zi (sc (hc r 4)) * z4 + (zi (sc (hc r 5)) * z5 +
        (zi (sc (hc r 6)) * z6 + zi (sc (hc r 7)) * z7))))))) / (2 ^ 630 * 2 ^ 21) - Sk r β / 2 ^ 21 =
        (zi (sc (hc r 0)) * (z0 / 2 ^ 630) + zi (sc (hc r 1)) * (z1 / 2 ^ 630) + zi (sc (hc r 2)) * (z2 / 2 ^ 630) + zi (sc (hc r 3)) * (z3 / 2 ^ 630) +
          zi (sc (hc r 4)) * (z4 / 2 ^ 630) + zi (sc (hc r 5)) * (z5 / 2 ^ 630) + zi (sc (hc r 6)) * (z6 / 2 ^ 630) + zi (sc (hc r 7)) * (z7 / 2 ^ 630) -
          Sk r β) / 2 ^ 21 := by
      generalize (2 : ℂ) ^ 630 = N at *
      field_simp
      ring
    rw [e, norm_div, h21, div_le_iff₀ (by positivity)]
    refine hs.1.trans ?_
    calc _ ≤ (w.ck * 2 ^ 20 : ℝ) * ((20000 : ℕ) * u100) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by push_cast; ring
  · rw [norm_div, h21, div_le_iff₀ (by positivity)]
    refine hs.2.trans (hm.trans (le_of_eq ?_))
    ring
set_option maxRecDepth 100000 in
theorem rX_real : (rX : ℝ) = 2 ^ 1800 := by rw [rX_eq, Nat.cast_pow, Nat.cast_ofNat]
set_option maxRecDepth 100000 in
theorem read {R T k : ℕ} {Z X : ℂ} {N : ℝ} (hZ : Cx R Z) (hN : N = 2 ^ k) (hZX : Z = (N : ℂ) * X) (hX : ‖X‖ ≤ 2 ^ (1797 - k)) (hk : k ≤ 1797)
    (hT : (T : ℝ) ≤ 2 ^ 1797) (hd : decR R T = true) : |X.re| ≤ T / N ∧ |X.im| ≤ T / N := by
  have hN0 : 0 < N := by rw [hN]; exact pow_pos two_pos _
  have h8 : (8 : ℝ) * 2 ^ 1797 ≤ 2 ^ 1800 := by
    rw [show (1800 : ℕ) = 3 + 1797 by norm_num, pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _)
  have h0 : (0 : ℝ) < 2 ^ 1797 := pow_pos two_pos _
  have hn : ‖Z‖ ≤ 2 ^ 1797 := by
    rw [hZX, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN0]
    calc N * ‖X‖ ≤ N * 2 ^ (1797 - k) := mul_le_mul_of_nonneg_left hX hN0.le
      _ = 2 ^ 1797 := by rw [hN, ← pow_add]; congr 1; omega
  have h1 := (Complex.abs_re_le_norm Z).trans hn
  have h2 := (Complex.abs_im_le_norm Z).trans hn
  have h3 : 8 * T ≤ rX := by
    have hT8 : (8 : ℝ) * T ≤ 2 ^ 1800 := (mul_le_mul_of_nonneg_left hT (by norm_num)).trans h8
    have : (8 : ℝ) * T ≤ rX := by rw [rX_real]; exact hT8
    exact_mod_cast this
  have h4 : (4 : ℝ) * 2 ^ 1797 ≤ 2 ^ 1800 := (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) h0.le).trans h8
  have hre4 : 4 * |Z.re| ≤ (rX : ℝ) := by
    rw [rX_real]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h4
  have him4 : 4 * |Z.im| ≤ (rX : ℝ) := by
    rw [rX_real]
    exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans h4
  obtain ⟨p, q⟩ := decR_sound hZ h3 hre4 him4 hd
  rw [hZX, Complex.re_ofReal_mul, abs_mul, abs_of_pos hN0] at p
  rw [hZX, Complex.im_ofReal_mul, abs_mul, abs_of_pos hN0] at q
  exact ⟨by rw [le_div_iff₀ hN0]; linarith, by rw [le_div_iff₀ hN0]; linarith⟩
set_option maxRecDepth 100000 in
def Dg (sm d e : ℕ) : ℂ := (((d : ℝ) / 2 ^ sm - 1 : ℝ) : ℂ) + (((e : ℝ) / 2 ^ sm - 1 : ℝ) : ℂ) * Complex.I
set_option maxRecDepth 100000 in
theorem re_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x ∧ ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by constructor <;> simp
set_option maxRecDepth 100000 in
theorem Dg_re (sm d e : ℕ) : (Dg sm d e).re = (d : ℝ) / 2 ^ sm - 1 := (re_im _ _).1
set_option maxRecDepth 100000 in
theorem Dg_im (sm d e : ℕ) : (Dg sm d e).im = (e : ℝ) / 2 ^ sm - 1 := (re_im _ _).2
set_option maxRecDepth 100000 in
theorem Dg_eq (sm d e : ℕ) : ((d : ℂ) + (e : ℂ) * Complex.I) + -(((2 ^ sm : ℕ) : ℂ) * (Complex.I + ((1 : ℕ) : ℂ))) = 2 ^ sm * Dg sm d e := by
  have h : (2 : ℂ) ^ sm ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold Dg
  push_cast
  field_simp
  ring
set_option maxRecDepth 100000 in
theorem Dg_norm {sm d e : ℕ} (hd : d < 2 ^ 128) (he : e < 2 ^ 128) : ‖Dg sm d e‖ ≤ 2 ^ 130 := by
  have h1 : (1 : ℝ) ≤ 2 ^ sm := one_le_pow₀ (by norm_num)
  have key : ∀ x : ℕ, x < 2 ^ 128 → |(x : ℝ) / 2 ^ sm - 1| ≤ 2 ^ 129 := by
    intro x hx
    have h2 : (x : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hx.le
    have h3 : (x : ℝ) / 2 ^ sm ≤ x := div_le_self (Nat.cast_nonneg _) h1
    have h4 : 0 ≤ (x : ℝ) / 2 ^ sm := by positivity
    rw [abs_le]
    constructor <;> linarith [(by norm_num : (2 : ℝ) ^ 128 + 1 ≤ 2 ^ 129), (by norm_num : (1 : ℝ) ≤ 2 ^ 129)]
  refine (norm_le_two (key d hd) (key e he)).trans (by norm_num)
set_option maxRecDepth 100000 in
theorem digOK_of {sm d e : ℕ} {G : ℂ} (h1 : |(Dg sm d e - G).re| ≤ 1 / 2 ^ sm) (h2 : |(Dg sm d e - G).im| ≤ 1 / 2 ^ sm) : DigOK sm d e G := by
  have hp : (0 : ℝ) < 2 ^ sm := by positivity
  have key : ∀ x g : ℝ, |x / 2 ^ sm - 1 - g| ≤ 1 / 2 ^ sm → |x - 2 ^ sm - 2 ^ sm * g| ≤ 1 := by
    intro x g h
    have e : x - 2 ^ sm - 2 ^ sm * g = 2 ^ sm * (x / 2 ^ sm - 1 - g) := by field_simp
    rw [e, abs_mul, abs_of_pos hp]
    calc _ ≤ 2 ^ sm * (1 / 2 ^ sm) := mul_le_mul_of_nonneg_left h hp.le
      _ = 1 := by field_simp
  rw [Complex.sub_re, Dg_re] at h1
  rw [Complex.sub_im, Dg_im] at h2
  exact ⟨key _ _ h1, key _ _ h2⟩
set_option maxRecDepth 100000 in
theorem eta_mem {sm : ℕ} (hsm : sm ≤ 62) : (1 : ℝ) / 2 ^ 62 ≤ 1 / 2 ^ sm ∧ (1 : ℝ) / 2 ^ sm ≤ 1 := by
  constructor
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hsm)
  · rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
set_option maxRecDepth 100000 in
theorem waveC_sound {sm d e : ℕ} {nd : Nd} {β : ℝ} (hn : NodeOK nd β) {w : CW} {r : IntWave} (h : CWOK w r) (hsm : sm ≤ 62) (hd : d < 2 ^ 128) (he : e < 2 ^ 128)
    (hok : nd.ok = true) (hG : ‖gw (changed r.toCoef) β‖ ≤ 3 / 10) (hc : waveC sm nd w d e = true) : DigOK sm d e (gw (changed r.toCoef) β) := by
  have hu := u100_pos
  have hs := hn.ok hok
  have hs0 : Real.sin (3 * β) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hs
    exact absurd hs (by norm_num)
  obtain ⟨S, S1, S2, S3⟩ := S_ap hn h
  have hid := wave_id h hs0
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := h.1
  have hAB := (hn.A w.p hc4).mul (hn.B w.h hc5) (norm_ex_le _) (norm_ex_le _) (by norm_num) (by norm_num)
  have hVk : ex (2 * π * Real.cos β * (w.p : ℕ)) * ex (2 * π / √3 * Real.sin β * ((w.h : ℝ) - 6)) = Vk r β := by
    have e1 : ((w.p : ℕ) : ℝ) = (r.p : ℝ) := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hc6
    have e2 : ((w.h : ℕ) : ℝ) = 2 * (r.q : ℝ) - r.p + 6 := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hc7
    rw [e1, e2, add_sub_cancel_right]
    rfl
  rw [hVk] at hAB
  obtain ⟨v, v1, v2⟩ := hAB
  obtain ⟨zW, w1, w2⟩ := hn.W
  have hT := hn.T
  obtain ⟨-, ck0, ckh, -⟩ := h.2.2.1
  have c0 : (0 : ℝ) < w.ck := by exact_mod_cast ck0
  have c1 : (w.ck : ℝ) ≤ 2 ^ 50 := by exact_mod_cast ckh
  have hp : (0 : ℝ) < 2 ^ sm := by positivity
  have hsin := Real.abs_sin_le_one (3 * β)
  have hsmall : 1000000 * u100 ≤ 1 := by unfold u100; norm_num
  have hR : ∃ R : ℕ, waveC sm nd w d e = decR R (Nat.mul w.ck nd.T) ∧
      Cx R (S * 2 ^ sm * (v + -((2 ^ 900 : ℕ) : ℂ)) + zW * ((w.ck : ℂ) * (((d : ℂ) + (e : ℂ) * Complex.I) + -(((2 ^ sm : ℕ) : ℂ) * (Complex.I + ((1 : ℕ) : ℂ)))))) := by
    refine ⟨_, rfl, ?_⟩
    have h9 : Nat.pow 2 900 = 2 ^ 900 := rfl
    have h9' : 2 ^ 900 ≤ rM := pow_le_rM (by norm_num)
    rw [h9]
    generalize 2 ^ 900 = b at *
    exact ((S1.shl sm).mul (v1.add ((Cx.nat b).neg h9'))).add (w1.mul ((Cx.nat w.ck).mul (digR_cx (by omega) d e)))
  obtain ⟨R, hR1, hR2⟩ := hR
  rw [hR1] at hc
  rw [Dg_eq] at hR2
  have hDn := Dg_norm (sm := sm) hd he
  have hη := eta_mem hsm
  have hV0 : ‖Vk r β‖ ≤ 1 := by
    unfold Vk
    rw [norm_mul, norm_ex, norm_ex, mul_one]
  have hv : ‖v / 2 ^ (360 + 540) - Vk r β‖ ≤ 300000 * u100 := by
    refine v2.trans (mul_le_mul_of_nonneg_right (by norm_num) hu.le)
  have hw : ‖zW / 2 ^ 1551 - ((4 * Real.sin (3 * β) : ℝ) : ℂ)‖ ≤ 9000 * u100 := by
    refine w2.trans (le_of_eq (by push_cast; ring))
  have hZ : S * 2 ^ sm * (v + -((2 ^ 900 : ℕ) : ℂ)) + zW * ((w.ck : ℂ) * (2 ^ sm * Dg sm d e)) =
      ((2 ^ (1551 + sm) : ℝ) : ℂ) * (S / (2 ^ 630 * 2 ^ 21) * (v / 2 ^ (360 + 540) - 1) + zW / 2 ^ 1551 * ((((w.ck : ℝ)) : ℂ) * Dg sm d e)) := by
    have e1 : ((2 ^ (1551 + sm) : ℝ) : ℂ) = 2 ^ 630 * 2 ^ 21 * 2 ^ 900 * 2 ^ sm := by
      push_cast
      rw [← pow_add, ← pow_add, ← pow_add]
    have e2 : (2 : ℂ) ^ 1551 = 2 ^ 630 * 2 ^ 21 * 2 ^ 900 := by rw [← pow_add, ← pow_add]
    have e3 : (2 : ℂ) ^ (360 + 540) = 2 ^ 900 := rfl
    have e4 : ((2 ^ 900 : ℕ) : ℂ) = 2 ^ 900 := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [e1, e2, e3, e4]
    have n1 : (2 : ℂ) ^ 630 ≠ 0 := pow_ne_zero _ two_ne_zero
    have n2 : (2 : ℂ) ^ 900 ≠ 0 := pow_ne_zero _ two_ne_zero
    have n3 : (2 : ℂ) ^ 21 ≠ 0 := pow_ne_zero _ two_ne_zero
    generalize (2 : ℂ) ^ 630 = N1 at *
    generalize (2 : ℂ) ^ 900 = N2 at *
    generalize (2 : ℂ) ^ 21 = N3 at *
    push_cast
    field_simp
    ring
  have b1 : ‖v / 2 ^ (360 + 540) - 1‖ ≤ 3 := by
    have e1 : v / 2 ^ (360 + 540) - 1 = (v / 2 ^ (360 + 540) - Vk r β) + (Vk r β - 1) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (Vk r β) 1
    rw [norm_one] at this
    linarith
  have b2 : ‖S / (2 ^ 630 * 2 ^ 21)‖ ≤ w.ck := by
    have e1 : S / (2 ^ 630 * 2 ^ 21) = (S / (2 ^ 630 * 2 ^ 21) - Sk r β / 2 ^ 21) + Sk r β / 2 ^ 21 := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have : (w.ck : ℝ) * (10000 * u100) ≤ w.ck * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) c0.le
    linarith
  have b3 : ‖zW / 2 ^ 1551‖ ≤ 5 := by
    have e1 : zW / 2 ^ 1551 = (zW / 2 ^ 1551 - ((4 * Real.sin (3 * β) : ℝ) : ℂ)) + ((4 * Real.sin (3 * β) : ℝ) : ℂ) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have : ‖((4 * Real.sin (3 * β) : ℝ) : ℂ)‖ ≤ 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hX : ‖S / (2 ^ 630 * 2 ^ 21) * (v / 2 ^ (360 + 540) - 1) + zW / 2 ^ 1551 * ((((w.ck : ℝ)) : ℂ) * Dg sm d e)‖ ≤ 2 ^ (1797 - (1551 + sm)) := by
    have g1 : ‖S / (2 ^ 630 * 2 ^ 21) * (v / 2 ^ (360 + 540) - 1)‖ ≤ 2 ^ 50 * 3 := by
      rw [norm_mul]
      exact mul_le_mul (b2.trans c1) b1 (norm_nonneg _) (by positivity)
    have g2 : ‖zW / 2 ^ 1551 * ((((w.ck : ℝ)) : ℂ) * Dg sm d e)‖ ≤ 5 * (2 ^ 50 * 2 ^ 130) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul b3 (mul_le_mul ?_ hDn (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0]
      exact c1
    have g3 : (2 : ℝ) ^ 184 ≤ 2 ^ (1797 - (1551 + sm)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have g4 : (2 : ℝ) ^ 50 * 3 + 5 * (2 ^ 50 * 2 ^ 130) ≤ 2 ^ 184 := by norm_num
    exact ((norm_add_le _ _).trans (add_le_add g1 g2)).trans (g4.trans g3)
  have hTb : ((Nat.mul w.ck nd.T : ℕ) : ℝ) = w.ck * nd.T := Nat.cast_mul _ _
  have hTr : (nd.T : ℝ) / 2 ^ 1551 ≤ 3 * |Real.sin (3 * β)| + 4000 * u100 := by linarith [(abs_le.1 hT).2]
  have hP : (0 : ℝ) < 2 ^ 1551 := pow_pos two_pos _
  have hT4 : (nd.T : ℝ) ≤ 4 * 2 ^ 1551 := by
    rw [← div_le_iff₀ hP]
    linarith
  have hTle : ((Nat.mul w.ck nd.T : ℕ) : ℝ) ≤ 2 ^ 1797 := by
    rw [hTb]
    calc (w.ck : ℝ) * nd.T ≤ 2 ^ 50 * (4 * 2 ^ 1551) := mul_le_mul c1 hT4 (Nat.cast_nonneg _) (by positivity)
      _ = 2 ^ 1603 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
      _ ≤ 2 ^ 1797 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := read hR2 rfl hZ hX (by omega) hTle hc
  have hdiv : ((Nat.mul w.ck nd.T : ℕ) : ℝ) / 2 ^ (1551 + sm) = w.ck * ((nd.T : ℝ) / 2 ^ 1551) * (1 / 2 ^ sm) := by
    rw [hTb, pow_add]
    generalize (2 : ℝ) ^ 1551 = N at *
    field_simp
  rw [hdiv] at r1 r2
  have hfin := core c0 S3 S2 hV0 hv hw hG (by rw [hid]; push_cast; ring) hs hη.1 hη.2 hTr r1 r2
  exact digOK_of hfin.1 hfin.2
set_option maxRecDepth 100000 in
theorem waveZ_sound {sm d e a : ℕ} (ha : a < 6) {w : CW} {r : IntWave} (h : CWOK w r) (hsm : sm ≤ 62) (hd : d < 2 ^ 128) (he : e < 2 ^ 128)
    (hc : waveZ sm a w d e = true) : DigOK sm d e (gw (changed r.toCoef) (π / 3 * a)) := by
  have hu := u100_pos
  obtain ⟨-, ck0, ckh, -⟩ := h.2.2.1
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := h.2.2.2
  have c0 : (0 : ℝ) < w.ck := by exact_mod_cast ck0
  have c1 : (w.ck : ℝ) ≤ 2 ^ 50 := by exact_mod_cast ckh
  have hη := eta_mem hsm
  have hDn := Dg_norm (sm := sm) hd he
  have hid := row_id h ha
  have hz : nthL 0 [w.z0, w.z1, w.z2] (Nat.mod a 3) = resi (sc (zc r (ja r a))) ∧ (K2 * l1 (zc r (ja r a)) : ℕ) ≤ w.ck * 2 ^ 20 := by
    have h3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have e : Nat.mod a 3 = a % 3 := rfl
    rw [e]
    unfold ja
    rcases h3 with h3 | h3 | h3 <;> rw [h3]
    · exact ⟨y0, y3⟩
    · exact ⟨y1, y4⟩
    · exact ⟨y2, y5⟩
  obtain ⟨z1, z2⟩ := hz
  have hzn : ‖zi (sc (zc r (ja r a)))‖ ≤ (w.ck : ℝ) * 2 ^ 20 := by
    refine (norm_sc _).trans ?_
    have : ((K2 * l1 (zc r (ja r a)) : ℕ) : ℝ) ≤ ((w.ck * 2 ^ 20 : ℕ) : ℝ) := by exact_mod_cast z2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  set zj := zi (sc (zc r (ja r a))) with hzj
  set σ : ℂ := if 3 ≤ a then -1 else 1 with hσ
  have hσn : ‖σ‖ = 1 := by rw [hσ]; split <;> simp
  have hsel : Cx (sel (Nat.ble 3 a) (Nat.sub rM 1) 1) (-σ) := by
    have h1 : 1 ≤ rM := (Nat.zero_lt_of_lt rX_lt_rM)
    by_cases h3 : 3 ≤ a
    · have : Nat.ble 3 a = true := Nat.ble_eq_true_of_le h3
      rw [this, hσ, if_pos h3, neg_neg]
      exact (Cx.nat 1).congr (by simp)
    · have : Nat.ble 3 a = false := by
        rw [Bool.eq_false_iff]
        intro h4
        exact h3 (Nat.le_of_ble_eq_true h4)
      rw [this, hσ, if_neg h3]
      exact ((Cx.nat 1).neg h1).congr (by simp)
  have hR2 : Cx (Nat.add (Nat.mul (Nat.mul w.ck (Nat.mul 3 (Nat.pow 2 120))) (digR sm d e))
      (Nat.mul (Nat.mul (nthL 0 [w.z0, w.z1, w.z2] (Nat.mod a 3)) (sel (Nat.ble 3 a) (Nat.sub rM 1) 1)) (Nat.mul ckC2 (Nat.pow 2 sm))))
      (((w.ck : ℂ) * (((3 : ℕ) : ℂ) * ((2 ^ 120 : ℕ) : ℂ))) * (((d : ℂ) + (e : ℂ) * Complex.I) + -(((2 ^ sm : ℕ) : ℂ) * (Complex.I + ((1 : ℕ) : ℂ)))) +
        zj * (-σ) * ((ckC2 : ℂ) * ((2 ^ sm : ℕ) : ℂ))) := by
    rw [z1]
    exact (((Cx.nat _).mul ((Cx.nat 3).mul (Cx.nat (2 ^ 120)))).mul (digR_cx (sm := sm) (by omega) d e)).add (((resi_cx _).mul hsel).mul ((Cx.nat _).mul (Cx.nat (2 ^ sm))))
  rw [Dg_eq] at hR2
  have hk := kC_near
  have hkc : (ckC2 : ℝ) * u100 ≤ 6 := by
    have h1 := (abs_le.1 hk).2
    have h2 : π * √3 ≤ 3.1416 * 1.7321 := by
      refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg 3) (by norm_num)
      · have := Real.pi_lt_d4; norm_num at this ⊢; linarith
      · rw [Real.sqrt_le_iff]; norm_num
    have h3 : 500 * u100 ≤ 1 / 100 := by unfold u100; norm_num
    norm_num at h2
    linarith
  have hck : (w.ck : ℂ) ≠ 0 := by exact_mod_cast ck0.ne'
  have hZ : ((w.ck : ℂ) * (((3 : ℕ) : ℂ) * ((2 ^ 120 : ℕ) : ℂ))) * (2 ^ sm * Dg sm d e) + zj * (-σ) * ((ckC2 : ℂ) * ((2 ^ sm : ℕ) : ℂ)) =
      ((2 ^ (120 + sm) : ℝ) : ℂ) * ((w.ck : ℂ) * 3 * Dg sm d e - zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 : ℝ) : ℂ)) := by
    unfold u100
    push_cast
    rw [pow_add]
    ring
  have hzs : ‖zj / 2 ^ 20‖ ≤ w.ck := by
    rw [norm_div, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by positivity)]
    exact hzn
  have hX : ‖(w.ck : ℂ) * 3 * Dg sm d e - zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 : ℝ) : ℂ)‖ ≤ 2 ^ (1797 - (120 + sm)) := by
    refine (norm_sub_le _ _).trans ?_
    have g1 : ‖(w.ck : ℂ) * 3 * Dg sm d e‖ ≤ 2 ^ 50 * 3 * 2 ^ 130 := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, show ‖(3 : ℂ)‖ = 3 by norm_num]
      gcongr
    have g2 : ‖zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 : ℝ) : ℂ)‖ ≤ 2 ^ 50 * 6 := by
      rw [norm_mul, norm_mul, hσn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hzs.trans c1) hkc (by positivity) (by positivity)
    have g3 : (2 : ℝ) ^ 190 ≤ 2 ^ (1797 - (120 + sm)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have g4 : (2 : ℝ) ^ 50 * 3 * 2 ^ 130 + 2 ^ 50 * 6 ≤ 2 ^ 190 := by norm_num
    linarith
  have hTle : ((Nat.mul w.ck (Nat.mul 2 (Nat.pow 2 120)) : ℕ) : ℝ) = w.ck * (2 * 2 ^ 120) := by
    have : (Nat.mul w.ck (Nat.mul 2 (Nat.pow 2 120)) : ℕ) = w.ck * (2 * 2 ^ 120) := rfl
    rw [this, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hTle2 : ((Nat.mul w.ck (Nat.mul 2 (Nat.pow 2 120)) : ℕ) : ℝ) ≤ 2 ^ 1797 := by
    rw [hTle]
    calc (w.ck : ℝ) * (2 * 2 ^ 120) ≤ 2 ^ 50 * (2 * 2 ^ 120) := mul_le_mul_of_nonneg_right c1 (by positivity)
      _ = 2 ^ 171 := by norm_num
      _ ≤ 2 ^ 1797 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨r1, r2⟩ := read hR2 rfl hZ hX (by omega) hTle2 hc
  have hdiv : ((Nat.mul w.ck (Nat.mul 2 (Nat.pow 2 120)) : ℕ) : ℝ) / 2 ^ (120 + sm) = w.ck * 2 * (1 / 2 ^ sm) := by
    rw [hTle, pow_add]
    field_simp
  rw [hdiv] at r1 r2
  have hD : (w.ck : ℂ) * 3 * (Dg sm d e - gw (changed r.toCoef) (π / 3 * a)) =
      ((w.ck : ℂ) * 3 * Dg sm d e - zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 : ℝ) : ℂ)) + zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 - π * √3 : ℝ) : ℂ) := by
    have h1 : (w.ck : ℂ) * 3 * gw (changed r.toCoef) (π / 3 * a) = 3 * (σ * (zj / 2 ^ 20 * ((π * √3 / 3 : ℝ) : ℂ))) := by rw [← hid]; ring
    rw [mul_sub, h1]
    push_cast
    ring
  have hE : ‖zj / 2 ^ 20 * σ * (((ckC2 : ℝ) * u100 - π * √3 : ℝ) : ℂ)‖ ≤ w.ck * (500 * u100) := by
    rw [norm_mul, norm_mul, hσn, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hzs hk (abs_nonneg _) c0.le
  have hsl : 500 * u100 ≤ 1 / 2 ^ sm := le_trans (by unfold u100; norm_num) hη.1
  have h3c : (((w.ck : ℝ) * 3 : ℝ) : ℂ) = (w.ck : ℂ) * 3 := by push_cast; ring
  have hfin : ∀ x y z : ℝ, (w.ck : ℝ) * 3 * x = y + z → |y| ≤ w.ck * 2 * (1 / 2 ^ sm) → |z| ≤ w.ck * (500 * u100) → |x| ≤ 1 / 2 ^ sm := by
    intro x y z hxyz hy hz'
    have h1 : (w.ck : ℝ) * 3 * |x| = |y + z| := by rw [← hxyz, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < w.ck * 3)]
    have h2 := abs_add_le y z
    have h4 := mul_le_mul_of_nonneg_left hsl c0.le
    refine le_of_mul_le_mul_left (a := (w.ck : ℝ) * 3) ?_ (by positivity)
    linarith
  rw [← h3c] at hD
  refine digOK_of ?_ ?_
  · refine hfin _ _ _ ?_ r1 ((Complex.abs_re_le_norm _).trans hE)
    have := congrArg Complex.re hD
    rw [Complex.re_ofReal_mul, Complex.add_re, h3c] at this
    exact this
  · refine hfin _ _ _ ?_ r2 ((Complex.abs_im_le_norm _).trans hE)
    have := congrArg Complex.im hD
    rw [Complex.im_ofReal_mul, Complex.add_im, h3c] at this
    exact this
end
end E99Hoop.PairCert.CT
end

section -- E99Hoop.Slim.S02.LevF
namespace E99Hoop.Slim.S02.Lev
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03
structure Sd where
  p1 : Nat
  e1 : Nat
  p2 : Nat
  e2 : Nat
  A : Nat
  B : Nat
variable (W : ConW) (K : Con)
def halfP (TV : List Var) (rot l B : Nat) : Nat :=
  (fun da db : Dir => Nat.land (Nat.shiftRight (Nat.add (Nat.add da.d db.d) (Nat.mul (Nat.sub W.kg (Nat.mul W.bm (Nat.add da.w db.w))) W.d2)) K.sw) W.mG)
    (dirOf W K TV rot (Nat.add l B)) (dirOf W K TV rot (Nat.sub l B))
def halfM (TV : List Var) (rot r B : Nat) : Nat :=
  (fun dc dd : Dir => Nat.land (Nat.shiftRight (Nat.sub (Nat.mul (Nat.add W.kg (Nat.mul W.bm (Nat.add dc.w dd.w))) W.d2) (Nat.add dc.d dd.d)) K.sw) W.mG)
    (dirOf W K TV rot (Nat.add r B)) (dirOf W K TV rot (Nat.sub r B))
def sideW (TV : List Var) (Es : List EW) (s : Sd) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.add
      (rotW W (prodW W (halfP W K TV (Nat.div s.p1 K.st) (Nat.shiftLeft (Nat.add (Nat.add s.p1 s.A) 3145728) K.ff) s.B) (nthL (EW.mk List.nil 0) Es s.e1)) (Nat.div s.p1 K.st))
      (rotW W (prodW W (halfM W K TV (Nat.div s.p2 K.st) (Nat.shiftLeft (Nat.sub (Nat.add s.p2 9437184) s.A) K.ff) s.B) (nthL (EW.mk List.nil 0) Es s.e2)) (Nat.div s.p2 K.st)))
    W.rnd) W.sX) W.mX
structure LP where
  H : Nat
  ld : Nat
  m1 : Nat
  bw : Nat
  kR : Nat
  Wm : Nat
  tt : Nat
  e1 : Nat
  er : Nat
  ext : Nat
  m2 : Nat
def bR (P : Par) (l : LP) (Dc : Nat) : Nat := Nat.add l.kR (Nat.mul (Nat.mul 56 (Nat.pow 2 P.sx)) Dc)
structure ConN where
  c5 : Nat
  c0 : Nat
  rn : Nat
  ms : Nat
  up1 : Nat
  up3 : Nat
  hi : Nat
  tp : Nat
def conN (P : Par) (l : LP) (Dc : Nat) : ConN :=
  { c5 := Nat.mul (Nat.pow 2 (Nat.add P.sx 5)) W.d2
    c0 := Nat.mul l.kR W.d2
    rn := Nat.mul (Nat.pow 2 (Nat.sub l.m1 1)) W.d2
    ms := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub P.F l.m1)) 1) W.d2
    up1 := Nat.mul (Nat.sub (Nat.add (Nat.pow 2 (Nat.sub P.F 2)) (Nat.pow 2 l.bw)) (Nat.shiftRight (bR P l Dc) l.m1)) W.d2
    up3 := Nat.mul (Nat.sub (Nat.add (Nat.pow 2 (Nat.sub P.F 2)) (Nat.pow 2 l.bw)) (Nat.shiftRight (Nat.mul 3 (bR P l Dc)) l.m1)) W.d2
    hi := Nat.mul (Nat.sub (Nat.pow 2 P.F) (Nat.pow 2 (Nat.add l.bw 1))) W.d2
    tp := Nat.mul (Nat.pow 2 (Nat.sub P.F 2)) W.d2 }
variable (Q : ConN)
def ctlT (x : Nat) : Nat := Nat.sub (Nat.add (Nat.mul 8 x) Q.c5) (Nat.add (rotW W x 1) (rotW W x (Nat.sub W.n 1)))
structure Tm where
  i : Nat
  r : Nat
  ng : Bool
  w : Nat
def rotZ (x r : Nat) : Nat := @Nat.rec (fun _ => Nat) x (fun _ _ => rotW W x r) r
def recW (xs : List Nat) (l : List Tm) : Nat :=
  @List.rec Tm (fun _ => Nat → Nat) (fun acc => acc)
    (fun t _ ih acc => ih (@Bool.rec (fun _ => Nat) (Nat.add acc (Nat.mul t.w (rotZ W (nthL 0 xs t.i) t.r))) (Nat.sub acc (Nat.mul t.w (rotZ W (nthL 0 xs t.i) t.r))) t.ng)) l Q.c0
def sumS (b : Bool) (f : Tm → Nat) (l : List Tm) : Nat :=
  @List.rec Tm (fun _ => Nat) 0 (fun t _ ih => @Bool.rec (fun _ => Nat) ih (Nat.add (f t) ih) (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) true false t.ng) t.ng b)) l
def recOK (l : LP) (n ns Dc : Nat) (r : List Tm) : Bool :=
  andB (allL (fun t : Tm => andB (Nat.ble (Nat.succ t.i) ns) (Nat.ble t.r n)) r)
    (andB (Nat.beq (sumS false Tm.w r) (Nat.add Dc (sumS true Tm.w r))) (Nat.ble (Nat.add (sumS false Tm.w r) (sumS true Tm.w r)) l.Wm))
def cutQ (l : LP) (up x : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight (Nat.add x Q.rn) l.m1) Q.ms) up
def nodeC (q : Nat) : Bool := Nat.beq (Nat.land q Q.hi) Q.tp
def nodeZ (q : Nat) : Nat := Nat.sub q Q.tp
structure SI where
  ng : Bool
  v : Nat
def sadd (acc : Nat) (s : SI) (x : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) acc (fun _ _ => @Bool.rec (fun _ => Nat) (Nat.add acc (Nat.mul s.v x)) (Nat.sub acc (Nat.mul s.v x)) s.ng) s.v
structure SP where
  c : SI
  s : SI
def dotS (rows : List Pr) (sc : List SP) (acc : Nat) : Nat :=
  @List.rec Pr (fun _ => List SP → Nat → Nat) (fun _ acc => acc)
    (fun r _ ih l acc => @List.rec SP (fun _ => Nat) acc (fun s t _ => ih t (sadd (sadd acc s.c r.re) s.s r.im)) l) rows sc acc
structure ConT where
  ext : Nat
  fn : Nat
  fR : Nat
  hk : Nat
  lown : Nat
  lowE : Nat
  lowR : Nat
  cC : Nat
  y1 : Nat
  y2 : Nat
  x2 : Nat
  top : Nat
  one : Nat
  ld : Nat
  am : Nat
def conT (w n ext kw H bw tt ld : Nat) : ConT :=
  (fun R : Nat => (fun fR n2 : Nat => (fun kY : Nat =>
    { ext := ext
      fn := Nat.mul w n
      fR := fR
      hk := Nat.mul (Nat.mul w n) kw
      lown := Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1
      lowE := Nat.sub (Nat.shiftLeft 1 (Nat.mul w ext)) 1
      lowR := Nat.sub (Nat.shiftLeft 1 fR) 1
      cC := Nat.mul (Nat.pow 2 (Nat.add bw 1)) (repS w R)
      y1 := Nat.mul kY (repS w (Nat.mul 2 R))
      y2 := Nat.mul (Nat.mul 2 kY) (repS w (Nat.mul 2 R))
      x2 := Nat.mul (Nat.pow 2 (Nat.sub w 2)) (repS w n2)
      top := Nat.mul (Nat.pow 2 (Nat.sub w 1)) (repS w n2)
      one := repS w n2
      ld := ld
      am := Nat.div (Nat.pow 2 (Nat.sub w 3)) tt }) (Nat.mul (Nat.pow 2 (Nat.add bw 4)) tt)) (Nat.mul w R) (Nat.mul (Nat.mul 2 H) R)) (Nat.add n ext)
variable (C : ConT)
def exT (x : Nat) : Nat := @Nat.rec (fun _ => Nat) x (fun _ _ => Nat.add x (Nat.shiftLeft (Nat.land x C.lowE) C.fn)) C.ext
def rowsZ (Z off : Nat) : Pr :=
  (fun xr xi : Nat => Pr.mk (Nat.add xr (Nat.shiftLeft xi C.fR)) (Nat.add (Nat.sub C.cC xi) (Nat.shiftLeft xr C.fR)))
    (exT C (Nat.land (Nat.shiftRight Z off) C.lown)) (exT C (Nat.land (Nat.shiftRight Z (Nat.add off C.hk)) C.lown))
def pairsL (w : Nat) (l : List Nat) : List Nat :=
  @List.rec Nat (fun _ => Bool → Nat → List Nat) (fun b a => @Bool.rec (fun _ => List Nat) List.nil [a] b)
    (fun x _ ih b a => @Bool.rec (fun _ => List Nat) (ih true x) (List.cons (Nat.add a (Nat.shiftLeft x w)) (ih false 0)) b) l false 0
def catP (k w : Nat) (l : List Nat) : Nat :=
  @Nat.rec (fun _ => Nat → List Nat → Nat) (fun _ l => nthL 0 l 0) (fun _ ih w l => ih (Nat.mul 2 w) (pairsL w l)) k w l
structure GD where
  ev : List Nat
  od : List Nat
  sc : List (Prod (List SP) (List SP))
def groupZ (Z : Nat) (g : GD) : Pr :=
  (fun rE rO : List Pr => (fun vs : List (Prod Nat Nat) =>
      Pr.mk (catP C.ld C.fR (appL (mapL (fun v : Prod Nat Nat => Nat.land (Nat.add v.1 v.2) C.lowR) vs) (mapL (fun v : Prod Nat Nat => Nat.land (Nat.sub (Nat.add v.1 C.y2) v.2) C.lowR) vs)))
        (catP C.ld C.fR (appL (mapL (fun v : Prod Nat Nat => Nat.shiftRight (Nat.add v.1 v.2) C.fR) vs)
          (mapL (fun v : Prod Nat Nat => Nat.shiftRight (Nat.sub (Nat.add v.1 C.y2) v.2) C.fR) vs))))
      (mapL (fun s : Prod (List SP) (List SP) => Prod.mk (dotS rE s.1 C.y1) (dotS rO s.2 C.y1)) g.sc))
    (mapL (rowsZ C Z) g.ev) (mapL (rowsZ C Z) g.od)
structure XD where
  sE : List SP
  sO : List SP
  kE : Nat
  kO : Nat
structure TD where
  gE : List GD
  gO : List GD
  xs : List XD
def sumX (yE yO : List Pr) (x : XD) : Prod Nat Nat := Prod.mk (dotS yE x.sE x.kE) (dotS yO x.sO x.kO)
def addH (a : Nat) (l : List Pr) : List Pr := @List.rec Pr (fun _ => List Pr) List.nil (fun x t _ => List.cons (Pr.mk (Nat.add x.re (Nat.mul a C.one)) x.im) t) l
def posL (D : TD) (Z a : Nat) : List (Prod Nat Nat) :=
  (fun yE yO : List Pr => mapL (fun x : XD => (fun v : Prod Nat Nat => Prod.mk (Nat.add v.1 v.2) (Nat.sub (Nat.add v.1 C.x2) v.2)) (sumX yE yO x)) D.xs)
    (addH C a (mapL (groupZ C Z) D.gE)) (mapL (groupZ C Z) D.gO)
def posOK (D : TD) (Z a : Nat) : Bool :=
  andB (Nat.ble a C.am) (allL (fun t : Prod Nat Nat => andB (Nat.beq (Nat.land t.1 C.top) 0) (Nat.beq (Nat.land t.2 C.top) 0)) (posL C D Z a))
def flipS (b : Bool) (s : SI) : SI := SI.mk (@Bool.rec (fun _ => Bool) s.ng (@Bool.rec (fun _ => Bool) true false s.ng) b) s.v
def splitQ (od : Bool) (g : List PairCert.Wave) (st : Nat) : List (Prod Nat PairCert.Wave) :=
  @List.rec PairCert.Wave (fun _ => Nat → List (Prod Nat PairCert.Wave)) (fun _ => List.nil)
    (fun w _ ih k => @Bool.rec (fun _ => List (Prod Nat PairCert.Wave)) (ih (Nat.succ k)) (List.cons (Prod.mk k w) (ih (Nat.succ k)))
      (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod w.q 2) 0) (Nat.beq (Nat.mod w.q 2) 1) od)) g st
def scY (c s : List SI) (N y : Nat) (l : List (Prod Nat PairCert.Wave)) : List SP :=
  mapL (fun w : Prod Nat PairCert.Wave => (fun k : Nat => SP.mk (nthL (SI.mk false 0) c k) (flipS (@Bool.rec (fun _ => Bool) true false w.2.up) (nthL (SI.mk false 0) s k)))
    (Nat.mod (Nat.mul w.2.q y) N)) l
def gdOf (fR H : Nat) (c s : List SI) (g : List PairCert.Wave) (st : Nat) : GD :=
  (fun ev od : List (Prod Nat PairCert.Wave) =>
      GD.mk (mapL (fun w : Prod Nat PairCert.Wave => Nat.mul fR w.1) ev) (mapL (fun w : Prod Nat PairCert.Wave => Nat.mul fR w.1) od)
        (mapL (fun y : Nat => Prod.mk (scY c s (Nat.mul 2 H) y ev) (scY c s (Nat.mul 2 H) y od)) (iota 0 H)))
    (splitQ false g st) (splitQ true g st)
def splitP (od : Bool) (gs : List (List PairCert.Wave)) : List (Prod Nat (Prod Nat (List PairCert.Wave))) :=
  @List.rec (List PairCert.Wave) (fun _ => Nat → Nat → List (Prod Nat (Prod Nat (List PairCert.Wave)))) (fun _ _ => List.nil)
    (fun g _ ih p st => @Bool.rec (fun _ => List (Prod Nat (Prod Nat (List PairCert.Wave)))) (ih (Nat.succ p) (Nat.add st (lenL g)))
      (List.cons (Prod.mk p (Prod.mk st g)) (ih (Nat.succ p) (Nat.add st (lenL g))))
      (andB (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod p 2) 0) (Nat.beq (Nat.mod p 2) 1) od) (Nat.ble 1 (lenL g)))) gs 0 0
def scX (c s : List SI) (N x : Nat) (l : List (Prod Nat (Prod Nat (List PairCert.Wave)))) : List SP :=
  mapL (fun g : Prod Nat (Prod Nat (List PairCert.Wave)) => (fun k : Nat => SP.mk (nthL (SI.mk false 0) c k) (flipS true (nthL (SI.mk false 0) s k))) (Nat.mod (Nat.mul g.1 x) N)) l
def tdOf (n w H : Nat) (c s : List SI) (e0 : Nat) (gs : List (List PairCert.Wave)) (Z0 : Nat) : TD :=
  (fun (pE pO : List (Prod Nat (Prod Nat (List PairCert.Wave)))) (N : Nat) =>
    (fun gE gO : List GD => (fun yE yO : List Pr =>
      TD.mk gE gO (mapL (fun x : Nat => (fun sE sO : List SP =>
          XD.mk sE sO (Nat.sub (Nat.mul e0 C.one) (dotS yE sE (Nat.mul (Nat.pow 2 (Nat.sub w 2)) C.one)))
            (Nat.sub (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.sub w 3))) C.one) (dotS yO sO (Nat.mul (Nat.pow 2 (Nat.sub w 2)) C.one))))
        (scX c s N x pE) (scX c s N x pO)) (iota 0 H)))
      (mapL (groupZ C Z0) gE) (mapL (groupZ C Z0) gO))
     (mapL (fun g : Prod Nat (Prod Nat (List PairCert.Wave)) => gdOf (Nat.mul w n) H c s g.2.2 g.2.1) pE)
     (mapL (fun g : Prod Nat (Prod Nat (List PairCert.Wave)) => gdOf (Nat.mul w n) H c s g.2.2 g.2.1) pO))
    (splitP false gs) (splitP true gs) (Nat.mul 2 H)
def rdT (tt v : Nat) : Nat := Nat.shiftRight (Nat.add (Nat.mul tt v) (Nat.pow 2 159)) 160
def csL (tt N k : Nat) : Prod SI SI :=
  (fun w : Cs => (fun c s : Nat => @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk false c) (SI.mk false s))
      (fun q _ => @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk true s) (SI.mk false c))
        (fun q _ => @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk true c) (SI.mk true s)) (fun _ _ => Prod.mk (SI.mk false s) (SI.mk true c)) q) q) (Nat.div k (Nat.div N 4)))
    (rdT tt w.c) (rdT tt w.s)) (csU (Nat.mul (Nat.mod k (Nat.div N 4)) (Nat.div 12582912 N)))
def cosL (tt N : Nat) : List SI := mapL (fun k : Nat => (csL tt N k).1) (iota 0 N)
def sinL (tt N : Nat) : List SI := mapL (fun k : Nat => (csL tt N k).2) (iota 0 N)
def acosGo (c : Nat) (tab : List Cs) : Prod Cs Nat :=
  @List.rec Cs (fun _ => Prod Cs Nat) (Prod.mk (Cs.mk (Nat.pow 2 160) 0) 0)
    (fun t _ ih => (fun (w u : Cs) (B : Nat) => @Bool.rec (fun _ => Prod Cs Nat) (Prod.mk w (Nat.mul 2 B)) (Prod.mk u (Nat.succ (Nat.mul 2 B))) (Nat.ble c u.c)) ih.1 (rotC t ih.1) ih.2) tab
def fillB (tab : List Cs) (sa : Nat) (s : Sd) : Sd :=
  Sd.mk s.p1 s.e1 s.p2 s.e2 s.A (Nat.div (Nat.succ (acosGo (Nat.div (Nat.mul (sinU s.A) (Nat.pow 2 160)) (Nat.mul 2 sa)) tab).2) 2)
def kapU (sa A : Nat) : Nat :=
  (fun f : Nat → Nat => @Bool.rec (fun _ => Nat) (Nat.add 1319331389866664842 (f (Nat.sub (Nat.mul 2 A) 6291456))) (Nat.sub 1319331389866664842 (f (Nat.mul 2 A)))
      (Nat.ble (Nat.mul 2 A) 6291456))
    (fun x : Nat => Nat.div (Nat.mul (sinU x) (Nat.pow 2 217)) (Nat.mul sa sa))
def offA (su sa f : Nat) : Off :=
  (fun w : Cs => (fun g : Nat → Nat => Off.mk f (g w.c) (g w.s))
    (fun v : Nat => (fun d : Nat => Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.pow 2 (Nat.add su 1)) 7952612221854180428156873215033002147388781540663) v) (Nat.div d 2)) d)
      (Nat.mul (Nat.mul 12 sa) (Nat.pow 2 160)))) (csU f)
def sdOK (tab : List Cs) (J st sa : Nat) (offs : List Off) (s : Sd) : Bool :=
  andB (andB (Nat.ble (Nat.succ s.p1) 12582912) (andB (Nat.ble (Nat.succ s.p2) 12582912) (andB (Nat.ble s.A 6291456) (Nat.beq (Nat.mod (Nat.add s.p1 (Nat.mul 2 s.A)) 12582912) s.p2))))
    (andB (andB (Nat.ble (Nat.succ s.e1) (lenL offs)) (Nat.ble (Nat.succ s.e2) (lenL offs)))
      (andB (andB (Nat.beq (Nat.mod s.p1 st) (Off.f (nthL (Off.mk 1 0 0) offs s.e1))) (Nat.beq (Nat.mod s.p2 st) (Off.f (nthL (Off.mk 1 0 0) offs s.e2))))
        (arcOK tab J sa (sinU s.A) s.B)))
structure ConB where
  h : Nat
  m2 : Nat
  bl : Nat
  sw : Nat
  hi : Nat
  lo : Nat
  tp2 : Nat
  cst : Nat
def conB (w n ext H m2 tt θ ac : Nat) : ConB :=
  (fun (h R M : Nat) =>
    { h := h
      m2 := m2
      bl := Nat.mul (Nat.mul w R) (Nat.mul 2 H)
      sw := w
      hi := Nat.mul (Nat.sub (Nat.pow 2 w) (Nat.pow 2 (Nat.sub (Nat.add m2 h) 3))) (repS w (Nat.mul (Nat.mul 2 H) R))
      lo := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub h 3)) 1) (repS w (Nat.mul (Nat.mul 2 H) R))
      tp2 := (fun r1 : Nat => Nat.land (Nat.sub (Nat.shiftLeft r1 (Nat.mul w n)) r1) (Nat.mul (Nat.mul (Nat.pow 2 (Nat.sub h 1)) (Nat.succ (Nat.pow 2 h))) (repS w (Nat.mul M R)))) (repS (Nat.mul w R) M)
      cst := Nat.mul (Nat.mul (Nat.sub (Nat.add (Nat.pow 2 (Nat.sub h 1)) 2) (Nat.div (Nat.sub (Nat.add θ (Nat.mul 3 (Nat.pow 2 (Nat.sub (Nat.add m2 h) 5)))) (Nat.mul tt ac)) (Nat.pow 2 m2)))
        (Nat.succ (Nat.pow 2 h))) (repS w (Nat.mul M R)) })
    (Nat.div w 2) (Nat.add n ext) (Nat.mul (Nat.mul 2 H) H)
structure TabR where
  ok : Bool
  T : Nat
variable (B : ConB)
def blkC (t : Prod Nat Nat) : Bool := andB (Nat.beq (Nat.land t.1 B.hi) C.top) (Nat.beq (Nat.land t.2 B.hi) C.top)
def blkN (t : Prod Nat Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight t.1 B.m2) B.lo) (Nat.shiftLeft (Nat.land (Nat.shiftRight t.2 B.m2) B.lo) B.h)
def recT (l : LP) (D : TD) (x a : Nat) : TabR :=
  (fun q : Nat => (fun ts : List (Prod Nat Nat) => TabR.mk (andB (nodeC Q q) (andB (Nat.ble a C.am) (allL (blkC C B) ts))) (catP C.ld B.bl (mapL (blkN B) ts))) (posL C D (nodeZ Q q) a))
    (cutQ Q l Q.up1 x)
def addC (r : TabR) : TabR := TabR.mk r.ok (Nat.add r.T B.cst)
def shZ (x s : Nat) : Nat := @Nat.rec (fun _ => Nat) x (fun _ _ => Nat.shiftRight x (Nat.mul B.sw s)) s
def tripOK (x y v : TabR) (s : Nat) : Bool :=
  andB (andB (Nat.ble s C.ext) (andB x.ok (andB y.ok v.ok))) (Nat.beq (Nat.land (Nat.add (Nat.add x.T y.T) (shZ B v.T s)) B.tp2) 0)
structure RowN where
  D : Nat
  l : List (Prod Nat (Prod Bool Nat))
def rawN (i : Nat) : RowN := RowN.mk 1 [Prod.mk i (Prod.mk false 1)]
def ctlN (i : Nat) : RowN := RowN.mk 6 [Prod.mk (Nat.sub i 1) (Prod.mk true 1), Prod.mk i (Prod.mk false 8), Prod.mk (Nat.succ i) (Prod.mk true 1)]
def clampN : RowN := RowN.mk 18 [Prod.mk 0 (Prod.mk false 7), Prod.mk 1 (Prod.mk false 18), Prod.mk 2 (Prod.mk true 9), Prod.mk 3 (Prod.mk false 2)]
def rowsT2N : List RowN := [rawN 0, RowN.mk 9 [Prod.mk 0 (Prod.mk true 2), Prod.mk 1 (Prod.mk false 18), Prod.mk 2 (Prod.mk true 9), Prod.mk 3 (Prod.mk false 2)],
  RowN.mk 9 [Prod.mk 0 (Prod.mk true 1), Prod.mk 1 (Prod.mk false 6), Prod.mk 2 (Prod.mk false 6), Prod.mk 3 (Prod.mk true 2)], rawN 2]
def rowsT3N : List RowN := [rawN 0, RowN.mk 6 [Prod.mk 0 (Prod.mk true 5), Prod.mk 1 (Prod.mk false 18), Prod.mk 2 (Prod.mk true 9), Prod.mk 3 (Prod.mk false 2)],
  RowN.mk 6 [Prod.mk 0 (Prod.mk false 2), Prod.mk 1 (Prod.mk true 9), Prod.mk 2 (Prod.mk false 18), Prod.mk 3 (Prod.mk true 5)], rawN 3]
def cas3 {β : Type} (n : Nat) (x y z : β) : β := @Nat.rec (fun _ => β) x (fun m _ => @Nat.rec (fun _ => β) y (fun _ _ => z) m) n
def spN (j₀ : Nat) : List RowN := cas3 j₀ [rawN 0, clampN] [clampN] List.nil
def firN (j₀ : Nat) : Nat := cas3 j₀ 1 1 (Nat.sub j₀ 1)
structure Dn where
  sp : List RowN
  ja : Nat
  ma : Nat
  j0 : Nat
  nj : Nat
def dnOf (kind j₀ j₁ : Nat) (T : List RowN) : Dn :=
  cas3 kind (Dn.mk (spN j₀) (firN j₀) (Nat.sub (Nat.add j₁ 3) (firN j₀)) (Nat.sub (firN j₀) 1) (Nat.sub (Nat.add j₁ 4) (Nat.sub (firN j₀) 1))) (Dn.mk T 0 0 0 4) (Dn.mk [rawN j₀] 0 0 j₀ 1)
structure RowE where
  i : Nat
  ct : Nat
  r : RowN
def spE (l : List RowN) (k : Nat) : List RowE := @List.rec RowN (fun _ => Nat → List RowE) (fun _ => List.nil) (fun r _ ih k => List.cons (RowE.mk k 0 r) (ih (Nat.succ k))) l k
def Dn.rows (d : Dn) : List RowE := appL (spE d.sp 0) (mapL (fun i : Nat => RowE.mk (Nat.add (lenL d.sp) i) (Nat.add d.ja i) (ctlN (Nat.add d.ja i))) (iota 0 d.ma))
def pairsE (X Y : List RowE) : List (Prod RowE RowE) := flatL (mapL (fun ρ : RowE => mapL (fun σ : RowE => Prod.mk ρ σ) Y) X)
def rec1 (Dc : Nat) (f : Nat → Nat) (r : RowN) : List Tm :=
  mapL (fun t : Prod Nat (Prod Bool Nat) => Tm.mk (f t.1) 0 t.2.1 (Nat.mul (Nat.div Dc r.D) t.2.2)) r.l
def rec2 (Dc : Nat) (f : Nat → Nat → Nat) (g : Nat → Nat) (r s : RowN) : List Tm :=
  flatL (mapL (fun t : Prod Nat (Prod Bool Nat) => mapL (fun u : Prod Nat (Prod Bool Nat) =>
      Tm.mk (f t.1 u.1) (g u.1) (@Bool.rec (fun _ => Bool) u.2.1 (@Bool.rec (fun _ => Bool) true false u.2.1) t.2.1) (Nat.mul (Nat.div Dc (Nat.mul r.D s.D)) (Nat.mul t.2.2 u.2.2))) s.l) r.l)
def arcP (al g k : Nat) : Nat := Nat.add al (Nat.mul k g)
def arcV (al g m : Nat) : Nat := Nat.sub 6291456 (Nat.add (Nat.mul 2 al) (Nat.mul m g))
def posP (al g k : Nat) : Nat := Nat.mul 2 (arcP al g k)
def posM (al g j : Nat) : Nat := Nat.sub 12582912 (Nat.mul 2 (arcP al g j))
structure Nd where
  x : Nat
  y : Nat
  v : Nat
  s : Nat
structure PanE where
  oP : Nat
  oM : Nat
  nds : List Nd
structure Lvl where
  a : Nat
  g : Nat
  fs : List Nat
  sd : List Sd
  rP : List (List Tm)
  rM : List (List Tm)
  rV : List (List Tm)
  cV : List Nat
  ks : Nat
  pe : List PanE
  Dc : Nat
  m : Nat
  md : Nat
structure Pc where
  rP : List (List Tm)
  rM : List (List Tm)
  rV : List (List Tm)
  cV : List Nat
  pe : List PanE
def minL (f : Prod Dn Dn → Nat) (l : List (Prod Dn Dn)) : Nat :=
  @List.rec (Prod Dn Dn) (fun _ => Nat) (Nat.pow 2 30) (fun a _ ih => @Bool.rec (fun _ => Nat) ih (f a) (Nat.ble (f a) ih)) l
def maxL (f : Prod Dn Dn → Nat) (l : List (Prod Dn Dn)) : Nat :=
  @List.rec (Prod Dn Dn) (fun _ => Nat) 0 (fun a _ ih => @Bool.rec (fun _ => Nat) (f a) ih (Nat.ble (f a) ih)) l
def pcA (Dc c kl : Nat) (iP iM iV : Nat → Nat) (X Y : Dn) (oP oM oV : Nat) : Pc :=
  (fun (nv nr nx ny : Nat) (gV : Nat → Nat) =>
      { rP := mapL (fun r : RowE => rec1 Dc iP r.r) Y.rows
        rM := mapL (fun r : RowE => rec1 Dc iM r.r) X.rows
        rV := appL (mapL (fun i : Nat => rec2 Dc (fun j k : Nat => iV (Nat.sub (Nat.add (Nat.add j k) Y.ja) 1)) (fun k : Nat => Nat.mul k c) (ctlN (Nat.add X.ja i))
                (RowN.mk 6 [Prod.mk 0 (Prod.mk true 1), Prod.mk 1 (Prod.mk false 8), Prod.mk 2 (Prod.mk true 1)])) (iota 0 nv))
            (appL (flatL (mapL (fun r : RowN => mapL (fun s : RowE => rec2 Dc (fun j k : Nat => iV (Nat.add j k)) gV r s.r) Y.rows) X.sp))
              (flatL (mapL (fun r : Nat => mapL (fun s : RowN => rec2 Dc (fun j k : Nat => iV (Nat.add j k)) gV (ctlN r) s) Y.sp) (iota X.ja X.ma))))
        cV := appL (mapL (fun i : Nat => Nat.sub (Nat.add (Nat.add X.ja i) Y.ja) (Nat.succ kl)) (iota 0 nv)) (mapL (fun _ : Nat => 0) (iota 0 (Nat.add (Nat.mul nx nr) (Nat.mul X.ma ny))))
        pe := [PanE.mk oP oM (appL (flatL (mapL (fun r : Nat => mapL (fun k : Nat => Nd.mk (Nat.add oP k) (Nat.add oM r) (Nat.add oV (Nat.add nv (Nat.add (Nat.mul r nr) k))) 0) (iota 0 nr)) (iota 0 nx)))
          (flatL (mapL (fun j : Nat => appL (mapL (fun k : Nat => Nd.mk (Nat.add oP k) (Nat.add oM (Nat.add nx j)) (Nat.add oV (Nat.add (Nat.add nv (Nat.mul nx nr)) (Nat.add (Nat.mul j ny) k))) 0) (iota 0 ny))
              (mapL (fun k : Nat => Nd.mk (Nat.add oP (Nat.add ny k)) (Nat.add oM (Nat.add nx j)) (Nat.add oV (Nat.add j k)) (Nat.mul (Nat.sub (Nat.add Y.ja k) (Nat.succ kl)) c)) (iota 0 Y.ma))) (iota 0 X.ma))))] })
    (Nat.sub (Nat.add X.ma Y.ma) 1) (Nat.add (lenL Y.sp) Y.ma) (lenL X.sp) (lenL Y.sp) (fun k : Nat => Nat.mul (Nat.sub k kl) c)
def pcs (Dc c kl : Nat) (iP iM iV : Nat → Nat) (l : List (Prod Dn Dn)) : Nat → Nat → Nat → Pc :=
  @List.rec (Prod Dn Dn) (fun _ => Nat → Nat → Nat → Pc) (fun _ _ _ => Pc.mk List.nil List.nil List.nil List.nil List.nil)
    (fun q _ ih oP oM oV => (fun a b : Pc => Pc.mk (appL a.rP b.rP) (appL a.rM b.rM) (appL a.rV b.rV) (appL a.cV b.cV) (appL a.pe b.pe)) (pcA Dc c kl iP iM iV q.1 q.2 oP oM oV)
      (ih (Nat.add oP (lenL q.2.rows)) (Nat.add oM (lenL q.1.rows)) (Nat.add oV (lenL (pcA Dc c kl iP iM iV q.1 q.2 oP oM oV).cV)))) l
def ntL (l : List PanE) : Nat := @List.rec PanE (fun _ => Nat) 0 (fun e _ ih => Nat.add (lenL e.nds) ih) l
def lvlA (st Dc a g m al c f : Nat) (l : List (Prod Dn Dn)) : Lvl :=
  (fun (kl kh jl jh ml mh eP eQ : Nat) => (fun nP nM : Nat =>
      (fun z : Pc => { a := a
                       g := g
                       fs := @Nat.rec (fun _ => List Nat) [0] (fun _ _ => [0, f, Nat.sub st f]) f
                       sd := appL (mapL (fun k : Nat => Sd.mk 0 0 (posP al g k) eP (arcP al g k) 0) (iota kl nP))
                         (appL (mapL (fun j : Nat => Sd.mk (posM al g j) eQ 0 0 (arcP al g j) 0) (iota jl nM))
                           (mapL (fun m : Nat => Sd.mk (posP al g kl) eP (posM al g (Nat.sub m kl)) eQ (arcV al g m) 0) (iota ml (Nat.sub mh ml))))
                       rP := z.rP
                       rM := z.rM
                       rV := z.rV
                       cV := z.cV
                       ks := Nat.succ kl
                       pe := z.pe
                       Dc := Dc
                       m := m
                       md := @Bool.rec (fun _ => Nat) 0 1 (Nat.ble (Nat.mul 5 (Nat.add (Nat.add (lenL z.rP) (lenL z.rM)) (lenL z.rV))) (Nat.mul 4 (ntL z.pe))) })
        (pcs Dc c kl (fun k : Nat => Nat.sub k kl) (fun j : Nat => Nat.add nP (Nat.sub j jl)) (fun m : Nat => Nat.add (Nat.add nP nM) (Nat.sub m ml)) l 0 0 0))
      (Nat.sub kh kl) (Nat.sub jh jl))
    (minL (fun q : Prod Dn Dn => q.2.j0) l) (maxL (fun q : Prod Dn Dn => Nat.add q.2.j0 q.2.nj) l) (minL (fun q : Prod Dn Dn => q.1.j0) l) (maxL (fun q : Prod Dn Dn => Nat.add q.1.j0 q.1.nj) l)
    (minL (fun q : Prod Dn Dn => Nat.add q.1.j0 q.2.j0) l) (maxL (fun q : Prod Dn Dn => Nat.sub (Nat.add (Nat.add q.1.j0 q.1.nj) (Nat.add q.2.j0 q.2.nj)) 1) l) (cas3 f 0 1 1) (cas3 f 0 2 2)
def lvlG (st Dc a g m al : Nat) (X Y : Dn) : Lvl :=
  (fun (nr : Nat) =>
      { a := a
        g := g
        fs := List.cons 0 (appL (mapL (fun k : Nat => Nat.mod (posP al g k) st) (iota Y.j0 Y.nj)) (mapL (fun j : Nat => Nat.mod (posM al g j) st) (iota X.j0 X.nj)))
        sd := appL (mapL (fun k : Nat => Sd.mk 0 0 (posP al g (Nat.add Y.j0 k)) (Nat.succ k) (arcP al g (Nat.add Y.j0 k)) 0) (iota 0 Y.nj))
          (appL (mapL (fun j : Nat => Sd.mk (posM al g (Nat.add X.j0 j)) (Nat.succ (Nat.add Y.nj j)) 0 0 (arcP al g (Nat.add X.j0 j)) 0) (iota 0 X.nj))
            (flatL (mapL (fun j : Nat => mapL (fun k : Nat => Sd.mk (posP al g (Nat.add Y.j0 k)) (Nat.succ k) (posM al g (Nat.add X.j0 j)) (Nat.succ (Nat.add Y.nj j))
                (arcV al g (Nat.add (Nat.add X.j0 j) (Nat.add Y.j0 k))) 0) (iota 0 Y.nj)) (iota 0 X.nj))))
        rP := mapL (fun r : RowE => rec1 Dc (fun k : Nat => Nat.sub k Y.j0) r.r) Y.rows
        rM := mapL (fun r : RowE => rec1 Dc (fun j : Nat => Nat.add Y.nj (Nat.sub j X.j0)) r.r) X.rows
        rV := flatL (mapL (fun r : RowE => mapL (fun s : RowE => rec2 Dc (fun j k : Nat => Nat.add (Nat.add Y.nj X.nj) (Nat.add (Nat.mul (Nat.sub j X.j0) Y.nj) (Nat.sub k Y.j0)))
            (fun _ : Nat => 0) r.r s.r) Y.rows) X.rows)
        cV := mapL (fun _ : Nat => 0) (iota 0 (Nat.mul (lenL X.rows) nr))
        ks := 0
        pe := [PanE.mk 0 0 (flatL (mapL (fun r : Nat => mapL (fun k : Nat => Nd.mk k r (Nat.add (Nat.mul r nr) k) 0) (iota 0 nr)) (iota 0 (lenL X.rows))))]
        Dc := Dc
        m := m
        md := 0 }) (lenL Y.rows)
def lvlOf (st Dc : Nat) (ps : List S04.Pan) : Lvl :=
  (fun (p : S04.Pan) (l : List (Prod Dn Dn)) => (fun al : Nat =>
      @Nat.rec (fun _ => Lvl) (lvlA st Dc p.a p.g p.m al (Nat.div (Nat.mul 2 p.g) st) (Nat.mod (Nat.mul 2 al) st) l)
        (fun _ _ => (fun q : Prod Dn Dn => lvlG st Dc p.a p.g p.m al q.1 q.2) (nthL (Prod.mk (Dn.mk List.nil 0 0 0 0) (Dn.mk List.nil 0 0 0 0)) l 0)) (Nat.mod (Nat.mul 2 p.g) st)) (Nat.add 1048576 p.a))
    (nthL (S04.Pan.mk 0 0 0 0 0 0 0 0 0) ps 0) (mapL (fun p : S04.Pan => Prod.mk (dnOf p.kind p.j₀ p.j₁ rowsT2N) (dnOf p.kind p.k₀ p.k₁ rowsT3N)) ps)
def all2 {α β : Type} (f : α → β → Bool) (l : List α) (r : List β) : Bool :=
  @List.rec α (fun _ => List β → Bool) (fun r => @List.rec β (fun _ => Bool) true (fun _ _ _ => false) r)
    (fun a _ ih r => @List.rec β (fun _ => Bool) false (fun b t _ => andB (f a b) (ih t)) r) l r
def isSd (st : Nat) (sds : List Sd) (i r u A : Nat) : Bool :=
  (fun d : Sd => andB (Nat.beq d.A A) (Nat.beq (Nat.mod (Nat.add d.p1 (Nat.mul r st)) 12582912) (Nat.mod u 12582912))) (nthL (Sd.mk 0 0 0 0 0 0) sds i)
def eqB (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) true false b) b a
def lnk1 (st : Nat) (sds : List Sd) (w : Nat) (u A : Nat → Nat) (r : List Tm) (l : List (Prod Nat (Prod Bool Nat))) : Bool :=
  all2 (fun (t : Tm) (e : Prod Nat (Prod Bool Nat)) => andB (andB (eqB t.ng e.2.1) (Nat.beq t.w (Nat.mul w e.2.2))) (isSd st sds t.i t.r (u e.1) (A e.1))) r l
def prodN (r s : RowN) : List (Prod (Prod Nat Nat) (Prod Bool Nat)) :=
  flatL (mapL (fun t : Prod Nat (Prod Bool Nat) => mapL (fun u : Prod Nat (Prod Bool Nat) =>
      Prod.mk (Prod.mk t.1 u.1) (Prod.mk (@Bool.rec (fun _ => Bool) u.2.1 (@Bool.rec (fun _ => Bool) true false u.2.1) t.2.1) (Nat.mul t.2.2 u.2.2))) s.l) r.l)
def lnk2 (st al g : Nat) (sds : List Sd) (w s : Nat) (r : List Tm) (l : List (Prod (Prod Nat Nat) (Prod Bool Nat))) : Bool :=
  all2 (fun (t : Tm) (e : Prod (Prod Nat Nat) (Prod Bool Nat)) => andB (andB (eqB t.ng e.2.1) (Nat.beq t.w (Nat.mul w e.2.2)))
      (andB (Nat.ble (Nat.add (Nat.mul 2 al) (Nat.mul (Nat.add e.1.1 e.1.2) g)) 6291456) (isSd st sds t.i (Nat.add t.r s) (posP al g e.1.2) (arcV al g (Nat.add e.1.1 e.1.2))))) r l
def rowOK (r : RowN) : Bool :=
  andB (Nat.ble 1 r.D) (@List.rec (Prod Nat (Prod Bool Nat)) (fun _ => Nat → Nat → Bool) (fun a b => Nat.beq a b)
    (fun t _ ih a b => @Bool.rec (fun _ => Bool) (ih (Nat.add a t.2.2) b) (ih a (Nat.add b t.2.2)) t.2.1) r.l 0 r.D)
def lnkR (st al g Dc : Nat) (sds : List Sd) (u : Nat → Nat) (r : List Tm) (ρ : RowN) : Bool :=
  andB (andB (rowOK ρ) (Nat.beq (Nat.mul (Nat.div Dc ρ.D) ρ.D) Dc)) (lnk1 st sds (Nat.div Dc ρ.D) u (arcP al g) r ρ.l)
def lnkV (st al g Dc : Nat) (sds : List Sd) (s : Nat) (r : List Tm) (ρ σ : RowN) : Bool :=
  andB (Nat.beq (Nat.mul (Nat.div Dc (Nat.mul ρ.D σ.D)) (Nat.mul ρ.D σ.D)) Dc) (lnk2 st al g sds (Nat.div Dc (Nat.mul ρ.D σ.D)) s r (prodN ρ σ))
def lnkT (st al : Nat) (L : Lvl) (oP oM : Nat) (d : Nd) (q : Prod RowE RowE) : Bool :=
  andB (andB (Nat.beq d.x (Nat.add oP q.2.i)) (Nat.beq d.y (Nat.add oM q.1.i)))
    (@Nat.rec (fun _ => Bool) (lnkV st al L.g L.Dc L.sd d.s (nthL List.nil L.rV d.v) q.1.r q.2.r)
      (fun c _ => andB (andB (Nat.ble 1 q.1.ct) (andB (Nat.ble 1 q.2.ct) (Nat.ble L.ks q.2.ct)))
        (andB (Nat.beq (Nat.add q.1.ct q.2.ct) (Nat.add (Nat.succ c) L.ks)) (Nat.beq (Nat.mul d.s st) (Nat.mul (Nat.mul 2 L.g) (Nat.sub q.2.ct L.ks))))) (nthL 0 L.cV d.v))
def lnkS (st al : Nat) (L : Lvl) : Bool :=
  all2 (fun (r : List Tm) (c : Nat) => @Nat.rec (fun _ => Bool) true (fun c _ => andB (Nat.ble 1 L.ks) (lnkV st al L.g L.Dc L.sd 0 r (ctlN (Nat.succ c)) (ctlN L.ks))) c) L.rV L.cV
def lnkP (st al : Nat) (L : Lvl) (p : S04.Pan) (e : PanE) : Bool :=
  andB (andB (Nat.beq L.a p.a) (andB (Nat.beq L.g p.g) (Nat.beq L.m p.m)))
    ((fun X Y : List RowE => andB (allL (fun σ : RowE => lnkR st al L.g L.Dc L.sd (fun _ : Nat => 0) (nthL List.nil L.rP (Nat.add e.oP σ.i)) σ.r) Y)
        (andB (allL (fun ρ : RowE => lnkR st al L.g L.Dc L.sd (posM al L.g) (nthL List.nil L.rM (Nat.add e.oM ρ.i)) ρ.r) X)
          (all2 (lnkT st al L e.oP e.oM) e.nds (pairsE X Y))))
      (dnOf p.kind p.j₀ p.j₁ rowsT2N).rows (dnOf p.kind p.k₀ p.k₁ rowsT3N).rows)
def lnkOK (st : Nat) (ps : List S04.Pan) (L : Lvl) : Bool :=
  andB (Nat.ble 1 L.Dc) (andB (lnkS st (Nat.add 1048576 L.a) L) (all2 (lnkP st (Nat.add 1048576 L.a) L) ps L.pe))
def kapR (e1 : Nat) (ks : List Nat) (r : List Tm) : Nat :=
  Nat.sub (Nat.succ (Nat.add (sumS false (fun t : Tm => Nat.mul t.w (nthL 0 ks t.i)) r) (Nat.mul e1 (Nat.add (sumS false Tm.w r) (sumS true Tm.w r)))))
    (sumS true (fun t : Tm => Nat.mul t.w (nthL 0 ks t.i)) r)
def aOf (μ z : Nat) : Nat := Nat.succ (Nat.shiftRight (Nat.mul μ z) 60)
def levC (P : Par) (l : LP) (tab : List Cs) (sa : Nat) (offs : List Off) (sds : List Sd) (L : Lvl) : Bool :=
  andB (andB (Nat.ble L.a 1048576) (allL (offOK (Nat.pow 2 (Nat.add P.su 1)) P.con.st sa) offs))
    (andB (allL (sdOK tab (Nat.add 20 P.ff) P.con.st sa offs) sds)
      (andB (allL (recOK l (Nat.mul P.c P.nc) (lenL L.sd) L.Dc) L.rP) (andB (allL (recOK l (Nat.mul P.c P.nc) (lenL L.sd) L.Dc) L.rM) (allL (recOK l (Nat.mul P.c P.nc) (lenL L.sd) L.Dc) L.rV))))
def ndA (D : TD) (l : LP) (μ n z : Nat) (kP kM kV gP gM gV : List Nat) (d : Nd) : Bool :=
  andB (andB (Nat.ble d.s n) (andB (Nat.ble 1 (nthL 0 kP d.x)) (andB (Nat.ble 1 (nthL 0 kM d.y)) (Nat.ble 1 (nthL 0 kV d.v)))))
    ((fun q : Nat => andB (nodeC Q q) (posOK C D (nodeZ Q q) (aOf μ (Nat.add (Nat.add (Nat.add (nthL 0 kP d.x) (nthL 0 kM d.y)) (nthL 0 kV d.v)) z))))
      (cutQ Q l Q.up3 (Nat.add (Nat.add (nthL 0 gP d.x) (nthL 0 gM d.y)) (rotZ W (nthL 0 gV d.v) d.s))))
def tabO (B : ConB) (l : LP) (D : TD) (μ : Nat) (xs ks : List Nat) (r : List Tm) : TabR :=
  (fun k : Nat => (fun t : TabR => TabR.mk (andB (Nat.ble 1 k) t.ok) t.T) (recT Q C B l D (recW W Q xs r) (aOf μ k))) (kapR l.e1 ks r)
def ndB (B : ConB) (tP tM tV : List TabR) (d : Nd) : Bool := tripOK C B (nthL (TabR.mk false 0) tP d.x) (nthL (TabR.mk false 0) tM d.y) (nthL (TabR.mk false 0) tV d.v) d.s
def thMax (P : Par) (l : LP) (Dc : Nat) : Nat := Nat.mul (Nat.mul (Nat.mul 18 Dc) (Nat.pow 2 (Nat.sub P.sx l.m1))) (Nat.mul l.tt l.tt)
def runA (P : Par) (l : LP) (gs : List (List PairCert.Wave)) (μ n : Nat) (xs ks : List Nat) (L : Lvl) : Bool :=
  (fun (C : ConT) => (fun D : TD => (fun f : PanE → Bool => allL f L.pe)
      (fun e : PanE => allL (ndA W Q C D l μ n (Nat.add (Nat.mul L.Dc L.m) l.er) (mapL (kapR l.e1 ks) L.rP) (mapL (kapR l.e1 ks) L.rM) (mapL (kapR l.e1 ks) L.rV)
        (mapL (recW W Q xs) L.rP) (mapL (recW W Q xs) L.rM) (mapL (recW W Q xs) L.rV)) e.nds))
    (tdOf C n P.F l.H (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.sub (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.succ (thMax P l L.Dc))) gs (Nat.mul (Nat.pow 2 l.bw) W.d2)))
    (conT P.F n 0 W.kw l.H l.bw l.tt l.ld)
def runB (P : Par) (l : LP) (gs : List (List PairCert.Wave)) (μ n : Nat) (xs ks : List Nat) (L : Lvl) : Bool :=
  (fun (C : ConT) (B : ConB) => (fun D : TD => (fun tP tM tV : List TabR => allL (fun e : PanE => allL (ndB C B tP tM tV) e.nds) L.pe)
      (mapL (fun r : List Tm => addC B (tabO W Q C B l D μ xs ks r)) L.rP) (mapL (tabO W Q C B l D μ xs ks) L.rM) (mapL (tabO W Q C B l D μ xs ks) L.rV))
    (tdOf C n P.F l.H (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.add (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.pow 2 (Nat.sub (Nat.add l.m2 B.h) 5))) gs
      (Nat.mul (Nat.pow 2 l.bw) W.d2)))
    (conT P.F n l.ext W.kw l.H l.bw l.tt l.ld) (conB P.F n l.ext l.H l.m2 l.tt (thMax P l L.Dc) (aOf μ (Nat.add (Nat.mul L.Dc L.m) l.er)))
def levOK (P : Par) (l : LP) (G : Glob) (T : Circ) (L : Lvl) : Bool :=
  (fun (K : Con) (W : ConW) (tab : List Cs) (sa n : Nat) => (fun Q : ConN =>
    (fun (offs : List Off) (sds : List Sd) => andB (levC P l tab sa offs sds L)
        ((fun (TV : List Var) (Es : List EW) (ks : List Nat) =>
            (fun xs : List Nat => @Nat.rec (fun _ => Bool) (runA W Q P l G.groups (Nat.mul (Nat.mul 6 (Nat.pow 2 (Nat.sub P.sx l.m1))) l.tt) n xs ks L)
                (fun _ _ => runB W Q P l G.groups (Nat.mul (Nat.mul 6 (Nat.pow 2 (Nat.sub P.sx l.m1))) l.tt) n xs ks L) L.md)
              (mapL (fun d : Sd => ctlT W Q (sideW W K TV Es d)) sds))
          (mapL (fun cls : List (List Pr) => varOf W (wideT W cls)) T) (esW W K G offs) (mapL (fun d : Sd => kapU sa d.A) sds)))
      (mapL (offA P.su sa) L.fs) (mapL (fillB (tabAt (Nat.add 21 P.ff)) sa) L.sd)) (conN W P l L.Dc))
    P.con (conW P (lenL (flatL G.groups))) (tabAt (Nat.add 20 P.ff)) (Cs.s (csU (Nat.add 1048576 L.a))) (Nat.mul P.c P.nc)
def panOK (P : Par) (l : LP) (G : Glob) (T : Circ) (ps : List S04.Pan) : Bool :=
  (fun L : Lvl => andB (lnkOK P.con.st ps L) (levOK P l G T L)) (lvlOf P.con.st 324 ps)
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.S04.LevelStmt
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04
noncomputable section
structure Rule (rows : List Row) (p q K ν : ℝ) (lo hi : ℤ) : Prop where
  pos : ∀ r ∈ rows, 0 < r.D
  nodes : ∀ r ∈ rows, ∀ z ∈ r.l, lo ≤ z.1 ∧ z.1 ≤ hi
  inside : (lo : ℝ) ≤ p ∧ q ≤ (hi : ℝ)
  norm : ∀ r ∈ rows, (r.l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ ν * (r.D : ℝ)
  le : ∀ (f F1 F2 F3 F4 : ℝ → ℝ) (M s : ℝ), TurnH.Chain4 f F1 F2 F3 F4 → 0 ≤ M → (∀ z : ℝ, (lo : ℝ) ≤ z → z ≤ (hi : ℝ) → |F4 z| ≤ M) →
    (∀ r ∈ rows, (r.app fun i : ℤ => f (i : ℝ)) ≤ s) → ∀ z : ℝ, p ≤ z → z ≤ q → f z ≤ s + K * M
def rowsOf (j : ℕ) : List Row :=
  if j = 0 then [.raw 0, .clamp, .ctl 1, .ctl 2] else if j = 1 then [.clamp, .ctl 1, .ctl 2, .ctl 3]
  else [.ctl ((j : ℤ) - 1), .ctl (j : ℤ), .ctl ((j : ℤ) + 1), .ctl ((j : ℤ) + 2)]
def LocalFour (f : ℝ → ℝ) (p q M : ℝ) : Prop :=
  ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 f F1 F2 F3 F4 ∧ ∀ s : ℝ, p ≤ s → s ≤ q → |F4 s| ≤ M
def SideFour (ws : List WaveCoef) (O : R2d) (R lo hi M : ℝ) : Prop :=
  (∀ u : ℝ, LocalFour (fun v : ℝ => Gs ws O R u v) (u + lo) (u + hi) M) ∧ ∀ v : ℝ, LocalFour (fun u : ℝ => Gs ws O R u v) (v - hi) (v - lo) M
def iw : ℝ := √3 / (2 * π)
def quart (C : StepConst) (T1 T2 T3 T4 Z1 Z2 Z3 Z4 : ℝ) : ℝ :=
  C.c40 * T1 ^ 4 + 6 * (iw * C.c31) * T1 ^ 2 * T2 + iw * C.c21 * (3 * T2 ^ 2 + 4 * T1 * T3) + iw * C.c11 * T4 +
    4 * Z1 * (C.c31 * T1 ^ 3 + 3 * C.c21 * T1 * T2 + C.c11 * T3) +
    6 * (T1 ^ 2 * (C.c22 * Z1 ^ 2 + C.c21 * Z2) + T2 * (C.c12 * Z1 ^ 2 + C.c11 * Z2)) +
    4 * T1 * (C.c13 * Z1 ^ 3 + 3 * C.c12 * Z1 * Z2 + C.c11 * Z3) +
    (C.c04 * Z1 ^ 4 + 6 * C.c03 * Z1 ^ 2 * Z2 + C.c02 * (3 * Z2 ^ 2 + 4 * Z1 * Z3) + C.c01 * Z4)
def ej1 (v : ℝ) : ℝ := v
def ej2 (v b2 : ℝ) : ℝ := v ^ 2 + b2
def ej3 (v b2 b3 : ℝ) : ℝ := v ^ 3 + 3 * v * b2 + b3
def ej4 (v b2 b3 b4 : ℝ) : ℝ := v ^ 4 + 6 * v ^ 2 * b2 + 3 * b2 ^ 2 + 4 * v * b3 + b4
def sideQ (C : StepConst) (v w b2 b3 b4 : ℝ) : ℝ :=
  (quart C v b2 b3 b4 (ej1 v) (ej2 v b2) (ej3 v b2 b3) (ej4 v b2 b3 b4) +
    quart C w b2 b3 b4 (ej1 w) (ej2 w b2) (ej3 w b2 b3) (ej4 w b2 b3 b4) +
    quart C v b2 b3 b4 (2 * ej1 w + ej1 v) (2 * ej2 w b2 + ej2 v b2) (2 * ej3 w b2 b3 + ej3 v b2 b3) (2 * ej4 w b2 b3 b4 + ej4 v b2 b3 b4) +
    quart C w b2 b3 b4 (2 * ej1 v + ej1 w) (2 * ej2 v b2 + ej2 w b2) (2 * ej3 v b2 b3 + ej3 w b2 b3) (2 * ej4 v b2 b3 b4 + ej4 w b2 b3 b4)) / 2
def sideD4 (C : StepConst) (R A : ℝ) : ℝ :=
  let co : ℝ := R * Real.sin A
  let s : ℝ := √(1 - co ^ 2)
  let ρ : ℝ := R * Real.cos A / s
  let k : ℝ := 1 - R ^ 2
  sideQ C |1 - ρ| |1 + ρ| (k * |co| / s ^ 3) (k * |ρ| * (1 + 2 * co ^ 2) / s ^ 4)
    |k * (4 * co * ρ ^ 2 * (2 + co ^ 2) / s ^ 5 - k * co * (1 + 2 * co ^ 2) / s ^ 7)|
def SideLe (C : StepConst) (R A₀ A₁ M : ℝ) : Prop :=
  if R < 1 then ∀ A : ℝ, A₀ ≤ A → A ≤ A₁ → sideD4 C R A / 16 + R ^ 2 / 2 ≤ M else sideQ C 0 2 0 0 0 / 16 + 1 / 2 ≤ M
def SideFourStmt : Prop := ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) → ∀ (O : R2d) (R A₀ A₁ M : ℝ), 0 < R → R ≤ 1 →
  SideLe C R A₀ A₁ M → SideFour ws O R (2 * A₀) (2 * A₁) M
def errL (C : StepConst) (Mc α : ℝ) (n : ℕ) (d Kx νx Ky : ℝ) : ℝ :=
  35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * C.d4tot (circR α) + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * Mc
def CellLe : Prop :=
  ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → ∀ (α : ℝ) (O : R2d) (ω₀ m M₁ M₃ : ℝ) (n g : ℕ) (rx ry : List Row) (p q Kx νx p' q' Ky νy : ℝ)
    (lx hx ly hy : ℤ), 0 < n → Rule rx p q Kx νx lx hx → Rule ry p' q' Ky νy ly hy → 0 ≤ Kx → 0 ≤ νx → 0 ≤ Ky → 0 ≤ M₁ → 0 ≤ M₃ →
    let d : ℝ := 2 * ang g
    SideFour ws O (circR α) (2 * α + d * min (lx : ℝ) (ly : ℝ)) (2 * α + d * max (hx : ℝ) (hy : ℝ)) M₁ →
    SideFour ws O (circR α) (2 * π - 4 * α - d * ((hx : ℝ) + (hy : ℝ))) (2 * π - 4 * α - d * ((lx : ℝ) + (ly : ℝ))) M₃ →
    (∀ ρ ∈ rx, ∀ σ ∈ ry, ∀ t : ℤ, testVal ws O α ω₀ n g ρ σ t ≤ -m) → ∀ t x y : ℝ, p ≤ x → x ≤ q → p' ≤ y → y ≤ q' →
    AngleShape α (α + d * x / 2) (α + d * y / 2) (π - (α + d * x / 2) - (α + d * y / 2)) →
    fL ws O α t (d * x) (d * y) ≤ -m + errL C (M₁ + M₃) α n d Kx νx Ky
def FLStmt : Prop := ∀ (ws : List WaveCoef) (O : R2d) (α b₁ b₂ t : ℝ), AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂)) →
  fL ws O α t (2 * b₁) (2 * b₂) = circSum (tablePhi ws) O (t + 2 * α + 2 * b₂) α (α + b₁) (π - (α + b₁) - (α + b₂)) - excess α (α + b₁) (α + b₂)
def kb (s : List ℤ) (n : ℕ) : ℝ :=
  ((((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD (j + n) 0).sum : ℤ) : ℝ) /
    ((((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD j 0).sum : ℤ) : ℝ)
def chg (s : List ℤ) (w : WaveCoef) : WaveCoef where
  p := w.p
  q := w.q
  c := w.c / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ)
  deg := w.deg
  α := fun j : ℕ => w.α j / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ)
  β := fun j : ℕ => w.β j / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ)
def PosStmt : Prop := ∀ (s : List ℤ) (N D : ℕ), s.length + D ≤ N → (∀ i ≤ D, 0 < kb s i) → ∀ ws : List WaveCoef, (∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D) →
  ∀ α A₁ A₂ ω c : ℝ, (∀ x y : ℕ, x < N → y < N → circSum (tablePhi (ws.map (chg s))) (gridN N x y) ω α A₁ (π - A₁ - A₂) ≤ c) →
    ∀ O : R2d, circSum (tablePhi ws) O ω α A₁ (π - A₁ - A₂) ≤ c
structure Rec where
  a : ℕ
  u₀ : ℕ
  u₁ : ℕ
  v₀ : ℕ
  v₁ : ℕ
  m : ℕ
def Rec.Claim (Φ : R2d → R2d → ℝ) (r : Rec) : Prop := ∀ y z : ℝ, ang r.u₀ ≤ y → y ≤ ang r.u₁ → ang r.v₀ ≤ z → z ≤ ang r.v₁ → 3 * ang r.a + y + z ≤ π / 2 →
  Tree_.RClaim Φ (ang r.a) y z ((r.m : ℝ) / 2 ^ 60)
namespace Pan
variable (p : Pan)
def toRec (m' : ℕ) : Rec :=
  if p.kind = 0 then ⟨p.a, p.g * p.j₀, p.g * (p.j₁ + 1), p.g * p.k₀, p.g * (p.k₁ + 1), m'⟩
  else if p.kind = 1 then ⟨p.a, 0, p.g * 2, 0, p.g * 3, m'⟩ else ⟨p.a, p.g * p.j₀, p.g * p.j₀, p.g * p.k₀, p.g * p.k₀, m'⟩
def lx : ℕ := if p.kind = 0 then p.j₀ - 2 else if p.kind = 1 then 0 else p.j₀
def hx : ℕ := if p.kind = 0 then p.j₁ + 3 else if p.kind = 1 then 3 else p.j₀
def ly : ℕ := if p.kind = 0 then p.k₀ - 2 else if p.kind = 1 then 0 else p.k₀
def hy : ℕ := if p.kind = 0 then p.k₁ + 3 else if p.kind = 1 then 3 else p.k₀
def Kx : ℕ := if p.kind = 0 then (if p.j₀ = 0 then 48 else 35) else if p.kind = 1 then 48 else 0
def Ky : ℕ := if p.kind = 0 then (if p.k₀ = 0 then 48 else 35) else if p.kind = 1 then 48 else 0
def νx : ℕ := if p.kind = 0 then (if p.j₀ ≤ 1 then 18 else 15) else if p.kind = 1 then 31 else 9
def Err (C : StepConst) (m' : ℕ) : Prop :=
  0 < p.n ∧ 0 < p.g ∧ p.a ≤ 2 ^ 20 ∧ p.j₀ ≤ p.j₁ ∧ p.k₀ ≤ p.k₁ ∧ 2 * p.a + p.g * (p.hx + p.hy) ≤ 4 * 2 ^ 20 ∧ ∃ M₁ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₃ ∧
    SideLe C (circR (π / 6 + ang p.a)) (ang (2 ^ 20 + p.a + p.g * min p.lx p.ly)) (ang (2 ^ 20 + p.a + p.g * max p.hx p.hy)) M₁ ∧
    SideLe C (circR (π / 6 + ang p.a)) (ang (4 * 2 ^ 20 - (2 * p.a + p.g * (p.hx + p.hy)))) (ang (4 * 2 ^ 20 - (2 * p.a + p.g * (p.lx + p.ly)))) M₃ ∧
    (m' : ℝ) / 2 ^ 60 + errL C (M₁ + M₃) (π / 6 + ang p.a) p.n (2 * ang p.g) ((p.Kx : ℝ) / 1152) ((p.νx : ℝ) / 9) ((p.Ky : ℝ) / 1152) ≤ (p.m : ℝ) / 2 ^ 60
end Pan
def PanStmt : Prop := ∀ (ws : List WaveCoef) (C : StepConst) (s : List ℤ) (N D : ℕ), s.length + D ≤ N → (∀ i ≤ D, 0 < kb s i) →
  (∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D) → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) → FourBounds (ws.map (chg s)) C →
  ∀ (p : Pan) (m' : ℕ), p.Holds (ws.map (chg s)) N → p.Err C m' → (p.toRec m').Claim (tablePhi ws)
end
end E99Hoop.Slim.S04
end
