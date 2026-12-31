import Conjectures.Liuxiv.FrobeniusCosetDescent
import Conjectures.Liuxiv.GeometricInertiaControl
import Conjectures.Liuxiv.FunctorialityFromReciprocity
import Conjectures.Liuxiv.ProfiniteCocycleFiniteness

namespace Liuxiv.LocalCompatibility
open LGroupHomomorphism FrobeniusCosetDescent GeometricInertiaControl
open FunctorialityFromReciprocity WeilGroupDegree ProfiniteCocycleFiniteness

section Local
variable {W L Δ G H : Type*} [Group W] [Group L] [Group Δ] [Group G] [Group H]
  (p : W →* Δ) (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)
  (d : WeilCocycleData (φ.comp p) (τ.comp p)) (j : L →* W)
  (I : Subgroup L) [I.Normal]

/-- Inertia needs to be normal locally only. -/
def localData : WeilCocycleData ((φ.comp p).comp j) ((τ.comp p).comp j) where
  f := d.f
  a g := d.a (j g)
  cocycle w u := by rw [map_mul]; exact d.cocycle _ _
  intertwine w g := d.intertwine _ _

/-- Every source class, including ones given without a representative. -/
theorem transfer_eq_rFrobClass
    (hG : I ≤ ((φ.comp p).comp j).ker) (hH : I ≤ ((τ.comp p).comp j).ker)
    (ha : ∀ g ∈ I, d.a (j g) = 1)
    (w : L) (s : Quot (TwistedConj φ (p (j w)))) :
    transfer (localData p φ τ d j) I hG hH ha (QuotientGroup.mk' I w) s =
      rFrobClass p φ τ d (j w) s := by
  induction s using Quot.inductionOn with
  | h a => rfl

theorem change_lift
    (hG : I ≤ ((φ.comp p).comp j).ker) (hH : I ≤ ((τ.comp p).comp j).ker)
    (ha : ∀ g ∈ I, d.a (j g) = 1)
    {w v : L} (hw : QuotientGroup.mk' I w = QuotientGroup.mk' I v)
    {x y : G} (hxy : TwistedConj φ (p (j w)) x y) :
    TwistedConj τ (p (j v)) (cosetMap d (j w) x) (cosetMap d (j v) y) :=
  transfer_well_defined (localData p φ τ d j) I hG hH ha hw hxy

end Local

theorem good_cofinite {Γ Δ G H Place A : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]
    [NormedRing A] [NormedAlgebra ℝ A]
    (c : Γ →* Multiplicative ProfiniteInt)
    (p : weilSubgroup c →* Δ) (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)
    (d : WeilCocycleData (φ.comp p) (τ.comp p))
    (ι : (H ⋊[τ] Δ) →* A) (hι : Function.Injective ι)
    (hc : Continuous fun g : c.ker => ι (cocycleSectionHom c p φ τ d (geomKerToWeil c g)))
    (I : Place → Subgroup c.ker)
    (hI : ∀ N : OpenNormalSubgroup Γ, {v | ¬ (I v).map c.ker.subtype ≤ N.toSubgroup}.Finite)
    (Gu Hu sph : Place → Prop)
    (hG : {v | ¬ Gu v}.Finite) (hH : {v | ¬ Hu v}.Finite) (hs : {v | ¬ sph v}.Finite) :
    (goodPlaces12 Gu Hu (fun v => ∀ w ∈ (I v).map (geomKerToWeil c), d.a w = 1) sph)ᶜ.Finite := by
  have hb := finite_bad_places c.ker I (geomKerToWeil c)
    (cocycleSectionHom c p φ τ d) ι hι hc hI
  apply (((hG.union hH).union hs).union hb).subset
  intro v hv
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  apply hv
  refine ⟨hn.1.1.1, hn.1.1.2, ?_, hn.1.2⟩
  rintro _ ⟨g, hg, rfl⟩
  have he : cocycleSectionHom c p φ τ d (geomKerToWeil c g) = 1 := by
    by_contra h
    exact hn.2 ⟨g,hg,h⟩
  exact congrArg SemidirectProduct.left he

#print axioms transfer_eq_rFrobClass
#print axioms change_lift
#print axioms good_cofinite
end Liuxiv.LocalCompatibility
