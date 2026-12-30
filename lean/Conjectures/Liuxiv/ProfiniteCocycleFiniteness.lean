import Conjectures.Liuxiv.WeilGroupDegree
import Conjectures.Liuxiv.LGroupHomomorphism
import Conjectures.Liuxiv.ProfiniteLinearImage
import Mathlib.GroupTheory.Finiteness

/-!
# Finiteness for the cocycle section on the Weil group
Liu, liuxiv:2612.0205v2, Proposition 2.5, Step 1 (p. 15).
The topology is used only on the kernel in the ambient group.
-/

open Liuxiv.WeilGroupDegree Liuxiv.LGroupHomomorphism Liuxiv.ProfiniteLinearImage
  SemidirectProduct

namespace Liuxiv.ProfiniteCocycleFiniteness

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt)
  (p : weilSubgroup c →* Δ) (φG : Δ →* MulAut G) (φH : Δ →* MulAut H)
  (d : WeilCocycleData (φG.comp p) (φH.comp p))

private theorem ker_zeroDim [TopologicalSpace Γ] [ZeroDimensionalSpace Γ] :
    ZeroDimensionalSpace c.ker := by
  have hb := (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen (X := Γ)).mp inferInstance
  apply zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr
  apply TopologicalSpace.IsTopologicalBasis.of_isOpen_of_subset
    (fun _ h => IsClopen.isOpen h) (hb.induced (Subtype.val : c.ker → Γ))
  rintro _ ⟨s, hs, rfl⟩
  exact IsClopen.preimage hs continuous_subtype_val

def geomKerToWeil : c.ker →* weilSubgroup c where
  toFun g := ⟨g.val, 0, by rw [show c g.val = 1 from g.property]; simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem geomKerToWeil_val (g : c.ker) : (geomKerToWeil c g).1 = g.1 := rfl

theorem degInt_geomKerToWeil (g : c.ker) : degInt c (geomKerToWeil c g) = 0 :=
  (degInt_eq_zero_iff c _).mpr g.property

theorem geomKerToWeil_mem_degKer (g : c.ker) : geomKerToWeil c g ∈ (degHom c).ker := by
  apply Multiplicative.toAdd.injective
  exact degInt_geomKerToWeil c g

def geomKerEquivWeilKer : c.ker ≃* (degHom c).ker where
  toFun g := ⟨geomKerToWeil c g, geomKerToWeil_mem_degKer c g⟩
  invFun w := ⟨w.val.val, (degInt_eq_zero_iff c w.val).mp
    (congrArg Multiplicative.toAdd (show degHom c w.val = 1 from w.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem geomKerEquivWeilKer_val (g : c.ker) : ((geomKerEquivWeilKer c g).1 : weilSubgroup c) =
    geomKerToWeil c g := rfl

def cocycleSectionHom : weilSubgroup c →* H ⋊[φH] Δ where
  toFun w := ⟨d.a w, p w⟩
  map_one' := by rw [cocycle_one d, map_one]; rfl
  map_mul' w u := by rw [d.cocycle, map_mul]; rfl

theorem cocycleSectionHom_apply (w : weilSubgroup c) : cocycleSectionHom c p φG φH d w =
    ⟨d.a w, p w⟩ := rfl

noncomputable def geomAlphaKer : Subgroup (weilSubgroup c) :=
  (degHom c).ker ⊓ (cocycleSectionHom c p φG φH d).ker

theorem geomAlphaKer_normal : (geomAlphaKer c p φG φH d).Normal := by
  unfold geomAlphaKer
  infer_instance

theorem cocycle_constant_on_cosets {w u : weilSubgroup c} (hu : u ∈ geomAlphaKer c p φG φH d) :
    cocycleSectionHom c p φG φH d (u * w) = cocycleSectionHom c p φG φH d w ∧
    cocycleSectionHom c p φG φH d (w * u) = cocycleSectionHom c p φG φH d w := by
  have h : cocycleSectionHom c p φG φH d u = 1 := hu.2
  rw [map_mul, map_mul, h, one_mul, mul_one]
  exact ⟨rfl, rfl⟩

section Topology

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem geomKer_openNormal_le_ker
    (hclosed : IsClosed (c.ker : Set Γ)) (ι : (H ⋊[φH] Δ) →* A) (hι : Function.Injective ι)
    (hcont : Continuous (fun g : c.ker => ι (cocycleSectionHom c p φG φH d (geomKerToWeil c g)))) :
    ∃ N : OpenNormalSubgroup c.ker, N.toOpenSubgroup.toSubgroup ≤
      ((cocycleSectionHom c p φG φH d).comp (geomKerToWeil c)).ker := by
  have := ker_zeroDim c
  have : CompactSpace c.ker := isCompact_iff_compactSpace.mp hclosed.isCompact
  exact exists_openNormal_le_ker ι hι _ hcont

theorem geomKer_cocycle_image_finite
    (hclosed : IsClosed (c.ker : Set Γ)) (ι : (H ⋊[φH] Δ) →* A) (hι : Function.Injective ι)
    (hcont : Continuous (fun g : c.ker => ι (cocycleSectionHom c p φG φH d (geomKerToWeil c g)))) :
    Finite (((degHom c).ker).map (cocycleSectionHom c p φG φH d)) := by
  have := ker_zeroDim c
  have : CompactSpace c.ker := isCompact_iff_compactSpace.mp hclosed.isCompact
  let α := cocycleSectionHom c p φG φH d
  have hf := finite_range ι hι (α.comp (geomKerToWeil c)) hcont
  apply Set.finite_coe_iff.mpr
  apply hf.subset
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨(geomKerEquivWeilKer c).symm ⟨w, hw⟩, rfl⟩

theorem cocycle_a_image_finite_on_geom
    (hclosed : IsClosed (c.ker : Set Γ)) (ι : (H ⋊[φH] Δ) →* A) (hι : Function.Injective ι)
    (hcont : Continuous (fun g : c.ker => ι (cocycleSectionHom c p φG φH d (geomKerToWeil c g)))) :
    (Set.range (fun g : (degHom c).ker => d.a g.1)).Finite := by
  have hf := geomKer_cocycle_image_finite c p φG φH d hclosed ι hι hcont
  let T := (degHom c).ker.map (cocycleSectionHom c p φG φH d)
  apply (Set.finite_range (fun x : T => x.val.left)).subset
  rintro _ ⟨w, rfl⟩
  exact ⟨⟨_, w.val, w.property, rfl⟩, rfl⟩

theorem cocycle_unramified_cofinite {Place : Type*}
    (hclosed : IsClosed (c.ker : Set Γ)) (ι : (H ⋊[φH] Δ) →* A) (hι : Function.Injective ι)
    (hcont : Continuous (fun g : c.ker => ι (cocycleSectionHom c p φG φH d (geomKerToWeil c g))))
    (I : Place → Subgroup c.ker)
    (hI : ∀ N : OpenNormalSubgroup c.ker, {v | ¬ I v ≤ N.toOpenSubgroup.toSubgroup}.Finite) :
    {v : Place | ∃ g ∈ I v, cocycleSectionHom c p φG φH d (geomKerToWeil c g) ≠ 1}.Finite ∧
    {v : Place | ∃ g ∈ I v, d.a (geomKerToWeil c g) ≠ 1}.Finite := by
  have := ker_zeroDim c
  have : CompactSpace c.ker := isCompact_iff_compactSpace.mp hclosed.isCompact
  have hf := finite_ramification ι hι I hI (geomKerToWeil c)
    (cocycleSectionHom c p φG φH d) hcont
  refine ⟨hf, hf.subset ?_⟩
  rintro v ⟨g, hg, hne⟩
  exact ⟨g, hg, fun h => hne (congrArg SemidirectProduct.left h)⟩

end Topology

abbrev inertiaNormalClosure {Place : Type*} (U : Set Place) (I : Place → Subgroup c.ker) :
    Subgroup (weilSubgroup c) :=
  Subgroup.normalClosure (⋃ v ∈ U, ((I v).map (geomKerToWeil c) : Set (weilSubgroup c)))

theorem inertiaNormalClosure_le_ker {Place : Type*} (U : Set Place) (I : Place → Subgroup c.ker)
    (hunram : ∀ v ∈ U, ∀ g ∈ I v, cocycleSectionHom c p φG φH d (geomKerToWeil c g) = 1) :
    inertiaNormalClosure c U I ≤ (cocycleSectionHom c p φG φH d).ker := by
  apply Subgroup.normalClosure_le_normal
  intro w hw
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hw
  obtain ⟨hU, g, hg, rfl⟩ := Set.mem_iUnion.mp hv
  exact hunram v hU g hg

def cocycleDescentToWU {Place : Type*} (U : Set Place) (I : Place → Subgroup c.ker)
    (hunram : ∀ v ∈ U, ∀ g ∈ I v, cocycleSectionHom c p φG φH d (geomKerToWeil c g) = 1) :
    (weilSubgroup c ⧸ inertiaNormalClosure c U I) →* H ⋊[φH] Δ :=
  QuotientGroup.lift _ _ (inertiaNormalClosure_le_ker c p φG φH d U I hunram)

theorem cocycleDescentToWU_mk {Place : Type*} (U : Set Place) (I : Place → Subgroup c.ker)
    (hunram : ∀ v ∈ U, ∀ g ∈ I v, cocycleSectionHom c p φG φH d (geomKerToWeil c g) = 1)
    (w : weilSubgroup c) :
    cocycleDescentToWU c p φG φH d U I hunram (QuotientGroup.mk w) = cocycleSectionHom c p φG φH d w := rfl

private theorem descent_unique {Place : Type*} (U : Set Place) (I : Place → Subgroup c.ker)
    (hunram : ∀ v ∈ U, ∀ g ∈ I v, cocycleSectionHom c p φG φH d (geomKerToWeil c g) = 1)
    (f : (weilSubgroup c ⧸ inertiaNormalClosure c U I) →* H ⋊[φH] Δ)
    (hf : ∀ w, f (QuotientGroup.mk w) = cocycleSectionHom c p φG φH d w) :
    f = cocycleDescentToWU c p φG φH d U I hunram :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext hf)

theorem cocycle_range_fg (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    (hfin : Finite (((degHom c).ker).map (cocycleSectionHom c p φG φH d))) :
    Subgroup.FG (cocycleSectionHom c p φG φH d).range := by
  let α := cocycleSectionHom c p φG φH d
  let T := ((degHom c).ker.map α : Set (H ⋊[φH] Δ))
  let S := insert (α w₁) (insert (α w₁⁻¹) T)
  have ht : T.Finite := hfin
  apply (Subgroup.fg_iff _).mpr
  refine ⟨S, le_antisymm ?_ ?_, (ht.insert _).insert _⟩
  · apply (Subgroup.closure_le _).mpr
    rintro y (rfl | rfl | ⟨w, _, rfl⟩)
    · exact ⟨w₁, rfl⟩
    · exact ⟨w₁⁻¹, rfl⟩
    · exact ⟨w, rfl⟩
  · rintro _ ⟨w, rfl⟩
    let n := degInt c w
    have hk : w / w₁ ^ n ∈ (degHom c).ker := by
      apply Multiplicative.toAdd.injective
      rw [map_div, map_zpow, toAdd_div, toAdd_zpow, degHom_apply, degHom_apply, hw₁,
        zsmul_eq_mul, Int.cast_id, mul_one, toAdd_one]
      exact sub_self _
    have h : α (w / w₁ ^ n) ∈ Subgroup.closure S :=
      Subgroup.subset_closure (Or.inr (Or.inr ⟨_, hk, rfl⟩))
    have h₁ : α w₁ ∈ Subgroup.closure S := Subgroup.subset_closure (Or.inl rfl)
    have hm := (Subgroup.closure S).mul_mem h ((Subgroup.closure S).zpow_mem h₁ n)
    rwa [← map_zpow, ← map_mul, div_mul_cancel] at hm

theorem abstract_iso_preserves_finite_and_fg {M : Type*} [Group M] (ψ : (H ⋊[φH] Δ) →* M)
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    (hfin : Finite (((degHom c).ker).map (cocycleSectionHom c p φG φH d))) :
    Finite (((degHom c).ker).map (ψ.comp (cocycleSectionHom c p φG φH d))) ∧
    Subgroup.FG (ψ.comp (cocycleSectionHom c p φG φH d)).range := by
  rw [← Subgroup.map_map, MonoidHom.range_comp]
  constructor
  · exact Set.finite_coe_iff.mpr (Set.Finite.image _ (Set.finite_coe_iff.mp hfin))
  · have hf := cocycle_range_fg c p φG φH d w₁ hw₁ hfin
    obtain ⟨s, hs, h⟩ := (Subgroup.fg_iff _).mp hf
    exact (Subgroup.fg_iff _).mpr ⟨ψ '' s, by rw [← MonoidHom.map_closure, hs], h.image _⟩

def sampleZ2Cocycle :
    WeilCocycleData
      ((1 : ℤˣ →* MulAut ℤˣ).comp (1 : weilSubgroup (1 : Multiplicative (ZMod 2) →* _) →* ℤˣ))
      ((1 : ℤˣ →* MulAut ℤˣ).comp (1 : weilSubgroup (1 : Multiplicative (ZMod 2) →* _) →* ℤˣ)) where
  f := 1
  a w := if w.val = 1 then 1 else -1
  cocycle x y := by
    have h : ∀ u v : Multiplicative (ZMod 2),
        (if u * v = 1 then (1 : ℤˣ) else -1) =
          (if u = 1 then 1 else -1) * (if v = 1 then 1 else -1) := by decide
    exact h x.val y.val
  intertwine w g := by simp

theorem sample_z2_cocycle_finite :
    Finite (((degHom (1 : Multiplicative (ZMod 2) →* Multiplicative ProfiniteInt)).ker).map
      (cocycleSectionHom (1 : Multiplicative (ZMod 2) →* Multiplicative ProfiniteInt)
        (1 : weilSubgroup (1 : Multiplicative (ZMod 2) →* _) →* ℤˣ) 1 1 sampleZ2Cocycle)) := by
  let C := Multiplicative (ZMod 2)
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  let j : (ℤˣ ⋊[(1 : ℤˣ →* MulAut ℤˣ)] ℤˣ) →* ℝ × ℝ :=
    { toFun := fun x => ((x.left.val : ℝ), (x.right.val : ℝ))
      map_one' := by simp
      map_mul' := by intro x y; simp [Prod.mk_mul_mk] }
  have hj : Function.Injective j := by
    intro x y he
    exact SemidirectProduct.ext
      (Units.ext (Int.cast_injective (α := ℝ) (congrArg Prod.fst he)))
      (Units.ext (Int.cast_injective (α := ℝ) (congrArg Prod.snd he)))
  exact geomKer_cocycle_image_finite _ _ _ _ sampleZ2Cocycle
    (isClosed_discrete _) j hj continuous_of_discreteTopology

end Liuxiv.ProfiniteCocycleFiniteness
