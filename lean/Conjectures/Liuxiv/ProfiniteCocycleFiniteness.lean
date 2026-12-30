import Conjectures.Liuxiv.WeilGroupDegree
import Conjectures.Liuxiv.LGroupHomomorphism
import Conjectures.Liuxiv.ProfiniteLinearImage
import Mathlib.GroupTheory.Finiteness

/-!
# Profinite cocycle finiteness and finite generation for Weil L-homomorphisms

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
liuxiv:2612.0205v2, §2, Proposition 2.5, Step 1 (p. 15).
-/

open Liuxiv.WeilGroupDegree Liuxiv.LGroupHomomorphism Liuxiv.ProfiniteLinearImage SemidirectProduct

namespace Liuxiv.ProfiniteCocycleFiniteness

section GeometricKernel

variable {Γ : Type*} [Group Γ] (c : Γ →* Multiplicative ProfiniteInt)

/-- Canonical inclusion of the geometric kernel `c.ker` into the Weil subgroup `weilSubgroup c`. -/
def geomKerToWeil : c.ker →* weilSubgroup c where
  toFun g := ⟨g.1, ⟨0, by
    have hg : c g.1 = 1 := MonoidHom.mem_ker.mp g.2
    rw [hg, toAdd_one, Int.cast_zero]⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem geomKerToWeil_val (g : c.ker) : (geomKerToWeil c g).1 = g.1 := rfl

theorem degInt_geomKerToWeil (g : c.ker) : degInt c (geomKerToWeil c g) = 0 := by
  exact (degInt_eq_zero_iff c (geomKerToWeil c g)).mpr (MonoidHom.mem_ker.mp g.2)

theorem geomKerToWeil_mem_degKer (g : c.ker) : geomKerToWeil c g ∈ (degHom c).ker := by
  rw [MonoidHom.mem_ker]
  exact Multiplicative.ext (degInt_geomKerToWeil c g)

/-- Exact group isomorphism between `c.ker` and the degree-zero subgroup `(degHom c).ker`. -/
def geomKerEquivWeilKer : c.ker ≃* (degHom c).ker where
  toFun g := ⟨geomKerToWeil c g, geomKerToWeil_mem_degKer c g⟩
  invFun w := ⟨w.1.1, by
    rw [MonoidHom.mem_ker]
    exact (degInt_eq_zero_iff c w.1).mp
      (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp w.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem geomKerEquivWeilKer_val (g : c.ker) :
    ((geomKerEquivWeilKer c g).1 : weilSubgroup c) = geomKerToWeil c g := rfl

end GeometricKernel

section CocycleSection

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt)
  (p : weilSubgroup c →* Δ)
  (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
  (d : WeilCocycleData (φG.comp p) (φH.comp p))

/-- The section homomorphism `α : W →* H ⋊[φH] Δ`, `w ↦ ⟨d.a w, p w⟩`. -/
def cocycleSectionHom : weilSubgroup c →* H ⋊[φH] Δ where
  toFun w := ⟨d.a w, p w⟩
  map_one' := SemidirectProduct.ext (cocycle_one d) (map_one p)
  map_mul' w u := SemidirectProduct.ext (d.cocycle w u) (map_mul p w u)

theorem cocycleSectionHom_apply (w : weilSubgroup c) :
    cocycleSectionHom c p φG φH d w = ⟨d.a w, p w⟩ := rfl

/-- The geometric kernel `W₁ = ker(degHom c) ⊓ ker α` inside `weilSubgroup c`. -/
noncomputable def geomAlphaKer : Subgroup (weilSubgroup c) :=
  (degHom c).ker ⊓ (cocycleSectionHom c p φG φH d).ker

theorem geomAlphaKer_normal : (geomAlphaKer c p φG φH d).Normal :=
  Subgroup.normal_inf_normal _ _

theorem cocycle_constant_on_cosets {w u : weilSubgroup c}
    (hu : u ∈ geomAlphaKer c p φG φH d) :
    cocycleSectionHom c p φG φH d (u * w) = cocycleSectionHom c p φG φH d w ∧
      cocycleSectionHom c p φG φH d (w * u) = cocycleSectionHom c p φG φH d w := by
  have huk : cocycleSectionHom c p φG φH d u = 1 := MonoidHom.mem_ker.mp hu.2
  constructor
  · rw [map_mul, huk, one_mul]
  · rw [map_mul, huk, mul_one]

end CocycleSection

section ProfiniteFiniteness

private lemma zeroDimensionalSpace_ker {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [ZeroDimensionalSpace Γ] (c : Γ →* Multiplicative ProfiniteInt) :
    ZeroDimensionalSpace c.ker := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ hs => hs.isOpen) (fun x U hx hU => ?_)
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV_open, rfl⟩
  rcases (isTopologicalBasis_isClopen (X := Γ)).exists_subset_of_mem_open
    hx hV_open with ⟨W, hW_clopen, hxW, hWV⟩
  exact ⟨Subtype.val ⁻¹' W, hW_clopen.preimage continuous_subtype_val, hxW,
    Set.preimage_mono hWV⟩

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt)
  (p : weilSubgroup c →* Δ)
  (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
  (d : WeilCocycleData (φG.comp p) (φH.comp p))

theorem geomKer_openNormal_le_ker
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (hclosed : IsClosed (c.ker : Set Γ))
    (ι : (H ⋊[φH] Δ) →* A) (hι : Function.Injective ι)
    (hcont : Continuous (fun g : c.ker => ι (cocycleSectionHom c p φG φH d (geomKerToWeil c g)))) :
    ∃ N : OpenNormalSubgroup c.ker,
      N.toOpenSubgroup.toSubgroup ≤ ((cocycleSectionHom c p φG φH d).comp (geomKerToWeil c)).ker := by
  have : CompactSpace c.ker := isCompact_iff_compactSpace.mp hclosed.isCompact
  have : ZeroDimensionalSpace c.ker := zeroDimensionalSpace_ker c
  exact exists_openNormal_le_ker ι hι ((cocycleSectionHom c p φG φH d).comp (geomKerToWeil c)) hcont

theorem geomKer_cocycle_image_finite
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (hclosed : IsClosed (c.ker : Set Γ))
    (ι : (H ⋊[φH] Δ) →* A) (hι : Function.Injective ι)
    (hcont : Continuous (fun g : c.ker => ι (cocycleSectionHom c p φG φH d (geomKerToWeil c g)))) :
    Finite (((degHom c).ker).map (cocycleSectionHom c p φG φH d)) := by
  have : CompactSpace c.ker := isCompact_iff_compactSpace.mp hclosed.isCompact
  have : ZeroDimensionalSpace c.ker := zeroDimensionalSpace_ker c
  have hrange : (Set.range ((cocycleSectionHom c p φG φH d).comp (geomKerToWeil c))).Finite :=
    finite_range ι hι ((cocycleSectionHom c p φG φH d).comp (geomKerToWeil c)) hcont
  have hset : (((degHom c).ker).map (cocycleSectionHom c p φG φH d) : Set (H ⋊[φH] Δ)) =
      Set.range ((cocycleSectionHom c p φG φH d).comp (geomKerToWeil c)) := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_map, Set.mem_range, MonoidHom.comp_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(geomKerEquivWeilKer c).symm ⟨w, hw⟩, ?_⟩
      have hval : geomKerToWeil c ((geomKerEquivWeilKer c).symm ⟨w, hw⟩) = w := by
        have := geomKerEquivWeilKer_val c ((geomKerEquivWeilKer c).symm ⟨w, hw⟩)
        rw [MulEquiv.apply_symm_apply] at this
        exact this.symm
      rw [hval]
    · rintro ⟨g, rfl⟩
      exact ⟨geomKerToWeil c g, geomKerToWeil_mem_degKer c g, rfl⟩
  exact Set.finite_coe_iff.mpr (hset.symm ▸ hrange)

theorem cocycle_a_image_finite_on_geom
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (hclosed : IsClosed (c.ker : Set Γ))
    (ι : (H ⋊[φH] Δ) →* A) (hι : Function.Injective ι)
    (hcont : Continuous (fun g : c.ker => ι (cocycleSectionHom c p φG φH d (geomKerToWeil c g)))) :
    (Set.range (fun g : (degHom c).ker => d.a g.1)).Finite := by
  have : Finite (((degHom c).ker).map (cocycleSectionHom c p φG φH d)) :=
    geomKer_cocycle_image_finite c p φG φH d hclosed ι hι hcont
  let f : (((degHom c).ker).map (cocycleSectionHom c p φG φH d)) → H := fun x => x.1.left
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨cocycleSectionHom c p φG φH d g.1, ⟨g.1, g.2, rfl⟩⟩, rfl⟩

theorem cocycle_unramified_cofinite
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {Place : Type*}
    (hclosed : IsClosed (c.ker : Set Γ))
    (ι : (H ⋊[φH] Δ) →* A) (hι : Function.Injective ι)
    (hcont : Continuous (fun g : c.ker => ι (cocycleSectionHom c p φG φH d (geomKerToWeil c g))))
    (I : Place → Subgroup c.ker)
    (hI : ∀ N : OpenNormalSubgroup c.ker, {v | ¬ I v ≤ N.toOpenSubgroup.toSubgroup}.Finite) :
    {v : Place | ∃ g ∈ I v, cocycleSectionHom c p φG φH d (geomKerToWeil c g) ≠ 1}.Finite ∧
      {v : Place | ∃ g ∈ I v, d.a (geomKerToWeil c g) ≠ 1}.Finite := by
  have : CompactSpace c.ker := isCompact_iff_compactSpace.mp hclosed.isCompact
  have : ZeroDimensionalSpace c.ker := zeroDimensionalSpace_ker c
  have h1 : {v : Place | ∃ g ∈ I v, cocycleSectionHom c p φG φH d (geomKerToWeil c g) ≠ 1}.Finite :=
    finite_ramification ι hι I hI (geomKerToWeil c) (cocycleSectionHom c p φG φH d) hcont
  refine ⟨h1, h1.subset ?_⟩
  rintro v ⟨g, hg, hne⟩
  refine ⟨g, hg, fun heq => hne ?_⟩
  exact congrArg SemidirectProduct.left heq

end ProfiniteFiniteness

section InertiaClosure

variable {Γ : Type*} [Group Γ] (c : Γ →* Multiplicative ProfiniteInt)

/-- Normal closure of the images of inertia subgroups over `U` inside `weilSubgroup c`. -/
abbrev inertiaNormalClosure {Place : Type*} (U : Set Place) (I : Place → Subgroup c.ker) :
    Subgroup (weilSubgroup c) :=
  Subgroup.normalClosure (⋃ v ∈ U, ((I v).map (geomKerToWeil c) : Set (weilSubgroup c)))

end InertiaClosure

section DescentAndFiniteness

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt)
  (p : weilSubgroup c →* Δ)
  (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
  (d : WeilCocycleData (φG.comp p) (φH.comp p))

theorem inertiaNormalClosure_le_ker {Place : Type*} (U : Set Place) (I : Place → Subgroup c.ker)
    (hunram : ∀ v ∈ U, ∀ g ∈ I v, cocycleSectionHom c p φG φH d (geomKerToWeil c g) = 1) :
    inertiaNormalClosure c U I ≤ (cocycleSectionHom c p φG φH d).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  intro w hw
  simp only [Set.mem_iUnion, SetLike.mem_coe, Subgroup.mem_map] at hw
  rcases hw with ⟨v, hv, g, hg, rfl⟩
  exact MonoidHom.mem_ker.mpr (hunram v hv g hg)

/-- Unique quotient homomorphism `W(U) = W / inertiaNormalClosure c U I →* H ⋊[φH] Δ`. -/
def cocycleDescentToWU {Place : Type*} (U : Set Place) (I : Place → Subgroup c.ker)
    (hunram : ∀ v ∈ U, ∀ g ∈ I v, cocycleSectionHom c p φG φH d (geomKerToWeil c g) = 1) :
    (weilSubgroup c ⧸ inertiaNormalClosure c U I) →* H ⋊[φH] Δ :=
  QuotientGroup.lift (inertiaNormalClosure c U I) (cocycleSectionHom c p φG φH d)
    (fun _ hw => MonoidHom.mem_ker.mp (inertiaNormalClosure_le_ker c p φG φH d U I hunram hw))

theorem cocycleDescentToWU_mk {Place : Type*} (U : Set Place) (I : Place → Subgroup c.ker)
    (hunram : ∀ v ∈ U, ∀ g ∈ I v, cocycleSectionHom c p φG φH d (geomKerToWeil c g) = 1)
    (w : weilSubgroup c) :
    cocycleDescentToWU c p φG φH d U I hunram (QuotientGroup.mk w) =
      cocycleSectionHom c p φG φH d w := rfl

theorem cocycle_range_fg (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    (hfin : Finite (((degHom c).ker).map (cocycleSectionHom c p φG φH d))) :
    Subgroup.FG (cocycleSectionHom c p φG φH d).range := by
  classical
  change IsMulFG (cocycleSectionHom c p φG φH d).range
  rw [Subgroup.isMulFG_iff]
  let α := cocycleSectionHom c p φG φH d
  let _ : Fintype (((degHom c).ker).map α) := Fintype.ofFinite _
  let S : Finset (H ⋊[φH] Δ) :=
    insert (α w₁) (insert (α w₁)⁻¹ (Finset.univ.image (fun x : (((degHom c).ker).map α) => x.1)))
  refine ⟨S, le_antisymm ?_ ?_⟩
  · refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_range] at hx
    rcases hx with rfl | rfl | ⟨⟨y, hy⟩, rfl⟩
    · exact ⟨w₁, rfl⟩
    · exact ⟨w₁⁻¹, map_inv α w₁⟩
    · rcases hy with ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
  · rintro _ ⟨w, rfl⟩
    let k : ℤ := degInt c w
    let u : weilSubgroup c := w * (w₁ ^ k)⁻¹
    have hu_deg : degInt c u = 0 := by
      have hk : degInt c (w₁ ^ k) = k := by
        calc degInt c (w₁ ^ k) = (degHom c (w₁ ^ k)).toAdd := rfl
          _ = k • (degHom c w₁).toAdd := by rw [map_zpow, toAdd_zpow]
          _ = k := by rw [degHom_apply, hw₁, zsmul_eq_mul, Int.cast_id, mul_one]
      change degInt c (w * (w₁ ^ k)⁻¹) = 0
      rw [degInt_mul, degInt_inv, hk, add_neg_cancel]
    have hu_ker : u ∈ (degHom c).ker := by
      rw [MonoidHom.mem_ker]
      exact Multiplicative.ext hu_deg
    have hu_mem : α u ∈ Subgroup.closure (S : Set (H ⋊[φH] Δ)) := by
      refine Subgroup.subset_closure ?_
      simp only [S, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_range]
      right; right
      exact ⟨⟨α u, ⟨u, hu_ker, rfl⟩⟩, rfl⟩
    have hw₁_mem : α w₁ ∈ Subgroup.closure (S : Set (H ⋊[φH] Δ)) :=
      Subgroup.subset_closure (by simp [S])
    have hw_eq : w = u * w₁ ^ k := by
      simp [u]
    rw [hw_eq, map_mul, map_zpow]
    exact Subgroup.mul_mem _ hu_mem (Subgroup.zpow_mem _ hw₁_mem k)

theorem abstract_iso_preserves_finite_and_fg {M : Type*} [Group M]
    (ψ : (H ⋊[φH] Δ) →* M) (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    (hfin : Finite (((degHom c).ker).map (cocycleSectionHom c p φG φH d))) :
    Finite (((degHom c).ker).map (ψ.comp (cocycleSectionHom c p φG φH d))) ∧
      Subgroup.FG (ψ.comp (cocycleSectionHom c p φG φH d)).range := by
  classical
  have hmap_eq : ((degHom c).ker).map (ψ.comp (cocycleSectionHom c p φG φH d)) =
      (((degHom c).ker).map (cocycleSectionHom c p φG φH d)).map ψ :=
    (Subgroup.map_map _ _ _).symm
  have hfin' : Finite (((degHom c).ker).map (ψ.comp (cocycleSectionHom c p φG φH d))) := by
    rw [hmap_eq]
    have : Finite (((degHom c).ker).map (cocycleSectionHom c p φG φH d)) := hfin
    let g : (((degHom c).ker).map (cocycleSectionHom c p φG φH d)) →
        ((((degHom c).ker).map (cocycleSectionHom c p φG φH d)).map ψ) :=
      fun x => ⟨ψ x.1, ⟨x.1, x.2, rfl⟩⟩
    refine Finite.of_surjective g ?_
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hfg : Subgroup.FG (cocycleSectionHom c p φG φH d).range :=
    cocycle_range_fg c p φG φH d w₁ hw₁ hfin
  have hfg' : Subgroup.FG (ψ.comp (cocycleSectionHom c p φG φH d)).range := by
    rw [MonoidHom.range_comp]
    change IsMulFG (((cocycleSectionHom c p φG φH d).range).map ψ)
    rw [Subgroup.isMulFG_iff]
    rcases Subgroup.isMulFG_iff.mp hfg with ⟨S, hS⟩
    refine ⟨S.image ψ, ?_⟩
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS]
  exact ⟨hfin', hfg'⟩

end DescentAndFiniteness

section SampleZ2

/-- Nontrivial sign cocycle on `Multiplicative (ZMod 2)` valued in `ℤˣ`. -/
def sampleZ2Cocycle :
    WeilCocycleData
      ((1 : ℤˣ →* MulAut ℤˣ).comp (1 : weilSubgroup (1 : Multiplicative (ZMod 2) →* _) →* ℤˣ))
      ((1 : ℤˣ →* MulAut ℤˣ).comp (1 : weilSubgroup (1 : Multiplicative (ZMod 2) →* _) →* ℤˣ)) where
  f := 1
  a w := if w.1 = 1 then 1 else -1
  cocycle w u := by
    have h1 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hw := h1 w.1.toAdd
    have hu := h1 u.1.toAdd
    change (if w.1 * u.1 = 1 then (1 : ℤˣ) else -1) =
      (if w.1 = 1 then (1 : ℤˣ) else -1) * (if u.1 = 1 then (1 : ℤˣ) else -1)
    rcases hw with hw0 | hw1 <;> rcases hu with hu0 | hu1
    · have hw' : w.1 = 1 := Multiplicative.ext hw0
      have hu' : u.1 = 1 := Multiplicative.ext hu0
      simp [hw', hu']
    · have hw' : w.1 = 1 := Multiplicative.ext hw0
      have hu' : u.1 ≠ 1 := fun h => by
        have := congrArg Multiplicative.toAdd h
        rw [hu1, toAdd_one] at this
        exact one_ne_zero this
      simp [hw', hu']
    · have hw' : w.1 ≠ 1 := fun h => by
        have := congrArg Multiplicative.toAdd h
        rw [hw1, toAdd_one] at this
        exact one_ne_zero this
      have hu' : u.1 = 1 := Multiplicative.ext hu0
      simp [hw', hu']
    · have hw' : w.1 ≠ 1 := fun h => by
        have := congrArg Multiplicative.toAdd h
        rw [hw1, toAdd_one] at this
        exact one_ne_zero this
      have hu' : u.1 ≠ 1 := fun h => by
        have := congrArg Multiplicative.toAdd h
        rw [hu1, toAdd_one] at this
        exact one_ne_zero this
      have hwu : w.1 * u.1 = 1 := by
        apply Multiplicative.ext
        rw [toAdd_mul, hw1, hu1, toAdd_one]
        decide
      simp [hw', hu', hwu]
  intertwine w g := by
    simp

theorem sample_z2_cocycle_finite :
    Finite (((degHom (1 : Multiplicative (ZMod 2) →* Multiplicative ProfiniteInt)).ker).map
      (cocycleSectionHom (1 : Multiplicative (ZMod 2) →* Multiplicative ProfiniteInt)
        (1 : weilSubgroup (1 : Multiplicative (ZMod 2) →* _) →* ℤˣ) 1 1 sampleZ2Cocycle)) := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have : IsTopologicalGroup (Multiplicative (ZMod 2)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let ι : (ℤˣ ⋊[(1 : ℤˣ →* MulAut ℤˣ)] ℤˣ) →* (ℝ × ℝ) :=
    { toFun := fun x => (((x.left : ℤ) : ℝ), ((x.right : ℤ) : ℝ))
      map_one' := by simp
      map_mul' := fun x y => by
        ext <;> simp }
  have hι : Function.Injective ι := by
    intro x y hxy
    have h1 : (((x.left : ℤ) : ℝ)) = (((y.left : ℤ) : ℝ)) := congrArg Prod.fst hxy
    have h2 : (((x.right : ℤ) : ℝ)) = (((y.right : ℤ) : ℝ)) := congrArg Prod.snd hxy
    exact SemidirectProduct.ext
      (Units.ext (Int.cast_injective h1))
      (Units.ext (Int.cast_injective h2))
  exact geomKer_cocycle_image_finite
    (1 : Multiplicative (ZMod 2) →* Multiplicative ProfiniteInt)
    (1 : weilSubgroup (1 : Multiplicative (ZMod 2) →* _) →* ℤˣ)
    (1 : ℤˣ →* MulAut ℤˣ) (1 : ℤˣ →* MulAut ℤˣ) sampleZ2Cocycle
    (isClosed_discrete _) ι hι continuous_of_discreteTopology

end SampleZ2

end Liuxiv.ProfiniteCocycleFiniteness
