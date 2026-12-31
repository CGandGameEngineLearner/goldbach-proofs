import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.Topology.Algebra.OpenSubgroup

namespace LanglandsBCKit.GlobalInterfaces

/-! Smooth complex representations as a full subcategory. Morphisms are
all equivariant linear maps. The carriers have no chosen topology. -/

noncomputable section
namespace LanglandsBCGlobal

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

def Smooth (ρ : Representation ℂ G V) : Prop :=
  ∀ x : V, ∃ U : OpenSubgroup G, ∀ g ∈ U, ρ g x = x

def smoothObjects (G : Type u) [Group G] [TopologicalSpace G] :
    CategoryTheory.ObjectProperty (Rep.{v} ℂ G) := fun X => Smooth X.ρ

def irreducibles (G : Type u) [Group G] [TopologicalSpace G] :
    CategoryTheory.ObjectProperty (Rep.{v} ℂ G) :=
  fun X => Smooth X.ρ ∧ Representation.IsIrreducible X.ρ

abbrev SmoothRep (G : Type u) [Group G] [TopologicalSpace G] :=
  (smoothObjects.{u,v} G).FullSubcategory

abbrev Irrep (G : Type u) [Group G] [TopologicalSpace G] :=
  (irreducibles.{u,v} G).FullSubcategory

abbrev Irr (G : Type u) [Group G] [TopologicalSpace G] :=
  Quotient (CategoryTheory.isIsomorphicSetoid (Irrep.{u,v} G))

abbrev BernsteinCenter (G : Type u) [Group G] [TopologicalSpace G] :=
  CategoryTheory.CatCenter (SmoothRep.{u,v} G)

abbrev Smooth.asObject {ρ : Representation ℂ G V} (h : Smooth ρ) : SmoothRep.{u,v} G :=
  ⟨Rep.of ρ, h⟩

def Irrep.smoothObject (X : Irrep.{u,v} G) : SmoothRep.{u,v} G :=
  ⟨X.obj, X.property.1⟩

def Irrep.isoClass (X : Irrep.{u,v} G) : Irr.{u,v} G := Quotient.mk _ X

theorem Irrep.classEq (X Y : Irrep.{u,v} G) :
    X.isoClass = Y.isoClass ↔ Nonempty (X.obj.ρ.Equiv Y.obj.ρ) := by
  constructor
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    exact ⟨Representation.equivOfIso ((irreducibles G).ι.mapIso e)⟩
  · rintro ⟨e⟩
    exact Quotient.sound (show Nonempty (CategoryTheory.Iso X Y) from
      ⟨(irreducibles G).isoMk (Rep.mkIso e)⟩)

theorem Irrep.classEqOfMap (X Y : Irrep.{u,v} G)
    (f : X.obj.ρ.IntertwiningMap Y.obj.ρ) (hf : f ≠ 0) : X.isoClass = Y.isoClass := by
  let _ : Representation.IsIrreducible X.obj.ρ := X.property.2
  let _ : Representation.IsIrreducible Y.obj.ρ := Y.property.2
  exact (X.classEq Y).mpr
    ⟨f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf)⟩

def smoothHom (X Y : SmoothRep.{u,v} G) :
    Quiver.Hom X Y ≃ X.obj.ρ.IntertwiningMap Y.obj.ρ :=
  (smoothObjects G).fullyFaithfulι.homEquiv.trans Rep.homEquiv

theorem smoothHomApply {X Y : SmoothRep.{u,v} G} (f : Quiver.Hom X Y) :
    smoothHom X Y f = f.hom.hom := rfl

theorem smoothExt {X Y : SmoothRep.{u,v} G} {f g : Quiver.Hom X Y}
    (h : ∀ x : X.obj.V, f.hom.hom x = g.hom.hom x) : f = g :=
  (smoothHom X Y).injective (Representation.IntertwiningMap.ext (LinearMap.ext h))

theorem Smooth.compactOpen [IsTopologicalGroup G] {ρ : Representation ℂ G V}
    (h : Smooth ρ) (c : ∃ K : OpenSubgroup G, IsCompact (K : Set G)) (x : V) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ g ∈ K, ρ g x = x := by
  obtain ⟨U, hu⟩ := h x
  obtain ⟨K, hk⟩ := c
  exact ⟨K ⊓ U, hk.inter_right U.isClosed, fun g hg => hu g hg.2⟩

end LanglandsBCGlobal
end

end LanglandsBCKit.GlobalInterfaces
