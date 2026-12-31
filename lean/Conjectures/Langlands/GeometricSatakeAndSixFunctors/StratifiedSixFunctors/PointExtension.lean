import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.PointTower


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open LAdic LAdicTower Six.IntegralHeart
open scoped Classical
namespace EtalePoint
open EtaleOps (site continuousSite)
open EtaleSheaves (etaleProperty siteContinuous)
open scoped LFInfra.StratifiedSixFunctors.EtaleOps LFInfra.StratifiedSixFunctors.EtaleSheaves
variable {X U Z : Scheme.{0}} (j : U ⟶ X)

open Opposite
open scoped LFInfra.StratifiedSixFunctors.EtalePoint

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Restriction to an étale covering family detects equality in abelian sheaves. -/
theorem cover_ext {ι : Type} {W : ι → Scheme.{0}} (a : ∀ i, W i ⟶ X)
    [∀ i, Etale (a i)] (cover : ∀ x : X, ∃ i, x ∈ Set.range (a i))
    {F G : AbSh X} {p q : F ⟶ G}
    (h : ∀ i, (restrict (a i)).map p = (restrict (a i)).map q) : p = q := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  let A (i) := (site (a i)).obj T.unop
  let B (i) : X.Etale := (MorphismProperty.Over.map (P := etaleProperty) ⊤
    (f := a i) inferInstance).obj (A i)
  let u (i) : B i ⟶ T.unop :=
    MorphismProperty.Over.homMk (pullback.fst T.unop.hom (a i)) pullback.condition
  have hu : Sieve.ofArrows _ u ∈ X.smallEtaleTopology T.unop := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff u).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,y,e⟩ := cover (T.unop.hom x)
    obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback T.unop.hom (a i)) x y e.symm
    exact Set.mem_iUnion.mpr ⟨i,z,hz⟩
  apply G.property.hom_ext_ofArrows u hu
  intro i
  have e : p.hom.app (op (B i)) = q.hom.app (op (B i)) :=
    NatTrans.congr_app (congrArg (fun k => k.hom) (h i)) (op (A i))
  exact (p.hom.naturality (u i).op).symm.trans
    ((congrArg (fun r => F.obj.map (u i).op ≫ r) e).trans (q.hom.naturality (u i).op))

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cover_iso {ι : Type} {W : ι → Scheme.{0}} (a : ∀ i, W i ⟶ X)
    [∀ i, Etale (a i)] (cover : ∀ x : X, ∃ i, x ∈ Set.range (a i))
    {F G : AbSh X} (p : F ⟶ G) (h : ∀ i, IsIso ((restrict (a i)).map p)) :
    IsIso p := by
  have m : Mono p := ⟨fun f g e => cover_ext a cover fun i => by
    rw [← cancel_mono ((restrict (a i)).map p),← CategoryTheory.Functor.map_comp,e,
      CategoryTheory.Functor.map_comp]⟩
  have r : Epi p := ⟨fun f g e => cover_ext a cover fun i => by
    rw [← cancel_epi ((restrict (a i)).map p),← CategoryTheory.Functor.map_comp,e,
      CategoryTheory.Functor.map_comp]⟩
  exact Balanced.isIso_of_mono_of_epi p

variable [IsOpenImmersion j] [IsClosedImmersion j] (C : Coeff) (m : ℕ)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The adjunction unit is invertible on the skyscraper. This gives a concrete
comparison to proper pushforward of the integral line at each finite level. -/
theorem supported : IsIso ((adjunction j).unit.app ((sky j C).F m)) := by
  let i := (complement j).ι
  let W : Bool → Scheme.{0} := fun b => cond b U (complement j).toScheme
  let a : ∀ b, W b ⟶ X := fun b => Bool.casesOn (motive := fun b => W b ⟶ X) b i j
  have : ∀ b, Etale (a b) := fun b => by
    cases b; exact (inferInstanceAs (Etale i)); exact (inferInstanceAs (Etale j))
  have cov : Set.range i = (Set.range j)ᶜ := Scheme.Opens.range_ι _
  refine cover_iso a ?_ _ ?_
  · intro x
    by_cases h : x ∈ Set.range j
    · exact ⟨true,h⟩
    exact ⟨false,show x ∈ Set.range i from cov.symm ▸ (show x ∈ (Set.range j)ᶜ from h)⟩
  intro b
  cases b
  · have d : Disjoint (Set.range i) (Set.range j) := by rw [cov]; exact disjoint_compl_left
    exact (off j C i d m).isIso (away j i d _) _
  have := counit j
  let F := (sky j C).F m
  have e := (adjunction j).left_triangle_components F
  change IsIso ((restrict j).map ((adjunction j).unit.app F))
  exact isIso_of_comp_hom_eq_id ((adjunction j).counit.app ((restrict j).obj F)) e

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def directIso : (sky j C).F m ≅ (direct j).obj ((constant C.l U).F m) :=
  letI := supported j C m
  asIso ((adjunction j).unit.app ((sky j C).F m)) ≪≫
    (direct j).mapIso (reduceIso j _ _ _ ≪≫ (reduceF C U m).mapIso (here j _))

end EtalePoint

end LFInfra.StratifiedSixFunctors
end
