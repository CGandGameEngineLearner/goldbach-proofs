import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeLinks
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeAverage
import Mathlib.CategoryTheory.Center.Preadditive

namespace LanglandsBCKit.LocalInterfaces

/-! Smooth irreducibles of a group with a compact open subgroup.
Maximal right ideals of compact induction endomorphisms are identified
by relations involving maps of compact inductions alone. -/

noncomputable section
namespace LanglandsBCLocal.Coset.Hecke

open Representation LanglandsBCLocal.Compact
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K L : Level G} {V : Type u} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

theorem projective {W : Type u} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ G W} (s : LanglandsBCLocal.Smooth ρ)
    (f : ρ.IntertwiningMap τ) (r : Test L τ) (v : V)
    (h : f v = r (delta L.val)) : ∃ a : Test L ρ, f.comp a = r := by
  refine ⟨extend L.val (ρ := ρ) (projectFixed s (K := L.val.toSubgroup) L.property v), ?_⟩
  apply detect L.val
  rw [IntertwiningMap.comp_apply, extendDelta]
  refine projectConst s (K := L.val.toSubgroup) L.property f.toLinearMap v _ ?_
  intro g hg
  change f (ρ g v) = _
  rw [f.isIntertwining, h, ← r.isIntertwining, fixed _ _ hg]

theorem lifts [ρ.IsIrreducible] : LiftTests K L ρ := by
  intro t ht r
  obtain ⟨v,hv⟩ := ((IsIrreducible.surjective_or_eq_zero t).resolve_right ht) (r (delta L.val))
  exact projective (smooth K.val) t r v hv

theorem linkIff {X Y : Irrep.{u,u} G} (f : Test K X.obj.ρ) (g : Test L Y.obj.ρ)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    Link (annihilator f) (annihilator g) ↔ X.isoClass = Y.isoClass := by
  let _ := X.property.2
  let _ := Y.property.2
  rw [Irrep.classEq]
  exact ⟨equivOfLinked _ _ (compression K) hf hg lifts,
    fun ⟨e⟩ => linkedOfEquiv _ _ hf hg lifts lifts e⟩

variable (x : Labels G)

abbrev subspace := recover (averageEnd x.1) x.2.val

theorem coatom : IsCoatom (subspace x) := (compression x.1).maximalKernel x.2.val x.2.property

abbrev model := simple (subspace x) (coatom x)
abbrev vector : Test x.1 (model x).obj.ρ := quotientMap (subspace x)
theorem vectorNonzero : vector x ≠ 0 := quotientNonzero _ (coatom x)
theorem ideal : annihilator (vector x) = x.2.val := by
  change corner x.1 (kernel (quotientMap (subspace x))) = _
  rw [kernelQuotient]
  exact (compression x.1).retract _

def realize : Irr.{u,u} G := (model x).isoClass

theorem sameClass (y : Labels G) : Linked x y ↔ realize x = realize y := by
  have h := linkIff (X := model x) (Y := model y)
    (vector x) (vector y) (vectorNonzero x) (vectorNonzero y)
  rw [ideal, ideal] at h
  exact h

theorem spectrumSurjective (c : Nonempty (Level G)) :
    Function.Surjective (realize (G := G)) := by
  intro z
  induction z using Quotient.inductionOn with
  | _ X =>
    let _ := X.property.2
    let _ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) X.obj.ρ.asModule
    obtain ⟨w,hw⟩ := exists_ne (0 : X.obj.ρ.asModule)
    obtain ⟨K,f,hf⟩ := represents c X.smoothObject (X.obj.ρ.asModuleEquiv w)
    change Test K X.obj.ρ at f
    have hne : f ≠ 0 := by
      intro e
      apply hw
      apply X.obj.ρ.asModuleEquiv.injective
      rw [map_zero, ← hf, e]
      rfl
    let t : Labels G := ⟨K,annihilator f,(compression K).maximalIdeal _ (maximal f hne)⟩
    refine ⟨t,(linkIff (X := model t) (Y := X) (vector t) f (vectorNonzero t) hne).mp ?_⟩
    rw [ideal]
    exact (sameClass t t).mpr rfl

def linkSetoid (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Setoid (Labels G) where
  r := Linked
  iseqv :=
    ⟨fun a => (sameClass a a).mpr rfl, fun {a b} h => (sameClass b a).mpr ((sameClass a b).mp h).symm,
      fun {a b d} h k => (sameClass a d).mpr (((sameClass a b).mp h).trans ((sameClass b d).mp k))⟩

def classification (c : Nonempty (Level G)) :
    Quotient (linkSetoid G) ≃ Irr.{u,u} G :=
  Equiv.ofBijective (Quotient.lift realize (fun a b h => (sameClass a b).mp h))
    ⟨fun x y => Quotient.inductionOn₂ x y fun a b h => Quotient.sound ((sameClass a b).mpr h),
      fun z => by
        obtain ⟨t,ht⟩ := spectrumSurjective c z
        exact ⟨Quotient.mk _ t,ht⟩⟩

/-! Centrality inside each Hecke algebra together with compatibility
for inclusions suffices. A transition splits by compact averaging.
The ring operations come from endomorphisms of Mathlib modules. -/

section Center

theorem splitTransition (h : K.val ≤ L.val) :
    ∃ a : Test L (action K.val), (transition h).comp a = IntertwiningMap.id _ :=
  projective (smooth K.val) (transition h) (L := L) (IntertwiningMap.id _)
    (delta K.val) (transitionDelta h)

def Coherent (z : ∀ J : Level G, End J) : Prop :=
  (∀ (J : Level G) (a : End J), z J * a = a * z J) ∧
  ∀ (J M : Level G) (le : J.val ≤ M.val), (z M).comp (transition le) = (transition le).comp (z J)

theorem coherentIff (z : ∀ J : Level G, End J) :
    Coherent z ↔ ∀ (K L : Level G) (f : Test K (action L.val)), (z L).comp f = f.comp (z K) := by
  constructor
  · rintro ⟨central,compatible⟩ K L f
    let J := commonLevel K L
    have jk : J.val ≤ K.val := inf_le_left
    have jl : J.val ≤ L.val := inf_le_right
    let p := transition jk
    let q := transition jl
    obtain ⟨s,hs⟩ := splitTransition jl
    have split (v) : q (s v) = v := DFunLike.congr_fun hs v
    let u : End J := s.comp (f.comp p)
    have left (v) : z L (q v) = q (z J v) := DFunLike.congr_fun (compatible J L jl) v
    have right (v) : z K (p v) = p (z J v) := DFunLike.congr_fun (compatible J K jk) v
    have comm (v) : z J (u v) = u (z J v) := DFunLike.congr_fun (central J u) v
    have eq (v) : q (u v) = f (p v) := split _
    apply detect K.val
    have el : p (delta J.val) = delta K.val := transitionDelta jk
    change z L (f (delta K.val)) = f (z K (delta K.val))
    rw [← el, ← eq, left, comm, eq, right]
  · intro h
    exact ⟨fun J a => h J J a,fun J M e => h J M (transition e)⟩

abbrev Components (G : Type u) [Group G] [TopologicalSpace G] :=
  ∀ K : Level G, Module.End (MonoidAlgebra ℂ G) (Space K)

def centerHom : BernsteinCenter.{u,u} G →+* Components G where
  toFun b K := linear K ((restrict b).val K)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def fromComponents (v : Components G) (K : Level G) : End K :=
  (IntertwiningMap.equivLinearMapAsModule (action K.val) (action K.val)).symm (v K)

theorem restrictionAt (b : BernsteinCenter.{u,u} G) :
    fromComponents (centerHom b) = (restrict b).val := by
  funext K
  exact (IntertwiningMap.equivLinearMapAsModule _ _).symm_apply_apply _

variable (c : Nonempty (Level G))

include c

theorem injectiveCenter : Function.Injective (centerHom (G := G)) := by
  intro a b h
  apply restrictInjective c
  apply Subtype.ext
  rw [← restrictionAt,← restrictionAt,h]

theorem centerImage (v : Components G) :
    v ∈ (centerHom (G := G)).range ↔ Coherent (fromComponents v) := by
  constructor
  · rintro ⟨b,rfl⟩
    rw [restrictionAt,coherentIff]
    exact (restrict b).property
  · intro h
    let z : Family G := ⟨_,(coherentIff _).mp h⟩
    refine ⟨assemble z c,?_⟩
    change (fun K => linear K ((restrict (assemble z c)).val K)) = _
    rw [restrictAssemble]
    funext K
    exact (IntertwiningMap.equivLinearMapAsModule _ _).apply_symm_apply _

abbrev compatibleRing (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subring (Components G) := (centerHom (G := G)).range

def centerRing : BernsteinCenter.{u,u} G ≃+* compatibleRing G :=
  RingEquiv.ofBijective (centerHom (G := G)).rangeRestrict
    ⟨fun _ _ e => injectiveCenter c (congrArg Subtype.val e),RingHom.rangeRestrict_surjective _⟩

end Center

end LanglandsBCLocal.Coset.Hecke
end

end LanglandsBCKit.LocalInterfaces
