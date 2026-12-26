import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberGeo
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.OpenClosed.Supported
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.LowerStarOpenStalk
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.StalkCardinality
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGlue
section
section
open CategoryTheory CategoryTheory.Limits
namespace AstraGlue
noncomputable section
variable {C : Type*} [Category* C] [Abelian C]
    {X : Type*} {D : X → Type*} [∀ x, Category* (D x)] [∀ x, Abelian (D x)]
    (P : ∀ x, C ⥤ D x) [∀ x, (P x).PreservesZeroMorphisms]
    (detect : ∀ {U V : C} (f : U ⟶ V), (∀ x, (P x).map f = 0) → f = 0)
    {U V W : C} {ι : Type} {T : ι → C}
include detect in
theorem epi (a : U ⟶ V) (ha : ∀ x, Epi ((P x).map a)) : Epi a := by
  constructor
  intro Z g h e
  apply sub_eq_zero.mp
  apply detect
  intro x
  apply (cancel_epi ((P x).map a)).mp
  rw [comp_zero, ← Functor.map_comp, Preadditive.comp_sub, e, sub_self, Functor.map_zero]
include detect in
theorem jointly (a : U ⟶ V) (b : U ⟶ W) (ha : ∀ x, Epi ((P x).map a))
    (e : ∀ x, (P x).obj V ≅ (P x).obj W)
    (h : ∀ x, (P x).map a ≫ (e x).hom = (P x).map b) :
    Nonempty (V ≅ W) := by
  have : Epi a := epi P @detect _ ha
  have : Epi b := epi P @detect _ fun x => by rw [←h]; infer_instance
  have k : kernel.ι a ≫ b = 0 := by
    apply detect
    intro x
    rw [Functor.map_comp, ←h, ←Category.assoc, ←Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]
  have l : kernel.ι b ≫ a = 0 := by
    apply detect
    intro x
    apply (cancel_mono (e x).hom).mp
    rw [Functor.map_comp, Category.assoc, h, ←Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]
  exact ⟨⟨Abelian.epiDesc a b k, Abelian.epiDesc b a l,
    (cancel_epi a).mp (by rw [←Category.assoc, Abelian.comp_epiDesc, Abelian.comp_epiDesc, Category.comp_id]),
    (cancel_epi b).mp (by rw [←Category.assoc, Abelian.comp_epiDesc, Abelian.comp_epiDesc, Category.comp_id])⟩⟩

include detect in
theorem pieces [HasCoproduct T] [∀ x, PreservesColimit (Discrete.functor T) (P x)]
    (a : ∀ i, T i ⟶ V) (b : ∀ i, T i ⟶ W)
    (ha : ∀ x, ∃ i, IsIso ((P x).map (a i)))
    (e : ∀ x, (P x).obj V ≅ (P x).obj W)
    (h : ∀ x i, (P x).map (a i) ≫ (e x).hom = (P x).map (b i)) :
    Nonempty (V ≅ W) := by
  refine jointly P @detect (Sigma.desc a) (Sigma.desc b) ?_ e ?_
  · intro x
    obtain ⟨i,hi⟩ := ha x
    have u : (P x).map (Sigma.ι T i) ≫ (P x).map (Sigma.desc a) = (P x).map (a i) := by
      rw [←Functor.map_comp, Sigma.ι_desc]
    exact epi_of_epi_fac u
  · intro x
    apply (isColimitOfPreserves (P x) (colimit.isColimit (Discrete.functor T))).hom_ext
    intro i
    change (P x).map (Sigma.ι T i.as) ≫ _ = (P x).map (Sigma.ι T i.as) ≫ _
    rw [←Category.assoc, ←Functor.map_comp, Sigma.ι_desc, ←Functor.map_comp, Sigma.ι_desc, h]

end
end AstraGlue

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraChart
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraK2
noncomputable section



variable {Y : Scheme}


set_option maxHeartbeats 900000 in
theorem detect {M N : (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))} (z : M ⟶ N) (h : ∀ y : Y, (Y.algClosurePoint y)^*[(ModuleCat.{1} (AstraPower.R 0))].map z = 0) : z = 0 := by
  have a : IsZero (image z) :=
    isZero_of_forall_isZero_upperStar_algClosurePoint (AstraPower.R 0) _ fun x =>
      im_zero (Y.algClosurePoint x)^*[(ModuleCat.{1} (AstraPower.R 0))] z (h x)
  exact map_im_zero (𝟭 _) z a
variable (U : Y.Opens)


set_option maxHeartbeats 900000 in
noncomputable def chartMap (B : Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))) (v : 𝟙_ _ ≅ ((U.ι))^*[(ModuleCat.{1} (AstraPower.R 0))].obj B) : (((U.ι))_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)) ⟶ B :=
  ((openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) (U.ι)).homEquiv _ _).symm v.hom

set_option maxHeartbeats 900000 in
theorem inChart (B : Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))) (v : 𝟙_ _ ≅ ((U.ι))^*[(ModuleCat.{1} (AstraPower.R 0))].obj B) (y : Y) (hy : y ∈ U) :
    IsIso ((Y.algClosurePoint y)^*[(ModuleCat.{1} (AstraPower.R 0))].map (chartMap U B v)) := by
  let a := openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) (U.ι)
  let f := chartMap U B v
  have e : a.unit.app (𝟙_ _) ≫ ((U.ι))^*[(ModuleCat.{1} (AstraPower.R 0))].map f = v.hom := (a.homEquiv _ _).apply_symm_apply _
  have : IsIso (a.unit.app (𝟙_ _) ≫ ((U.ι))^*[(ModuleCat.{1} (AstraPower.R 0))].map f) := by rw [e]; infer_instance
  have : IsIso (((U.ι))^*[(ModuleCat.{1} (AstraPower.R 0))].map f) := IsIso.of_isIso_comp_left (a.unit.app (𝟙_ _)) _
  let b := Y.algClosurePoint y
  have h : (IsLocalRing.closedPoint _ : Spec (.of (AlgebraicClosure (Y.residueField y)))) ∈
      Set.range (pullback.snd (U.ι) b) := by
    rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
    have hz : b (IsLocalRing.closedPoint _) = y := Scheme.algClosurePoint_base _ _ _
    exact (congrArg (fun t : Y => t ∈ U) hz).mpr hy
  obtain ⟨w, -⟩ := h
  have : Nonempty (pullback (U.ι) b : Scheme) := ⟨w⟩
  obtain ⟨u,hu⟩ := (pullback.snd (U.ι) b).exists_comp_eq_id_of_isAlgClosed
  let t := u ≫ pullback.fst (U.ι) b
  have ht : t ≫ (U.ι) = Y.algClosurePoint y := by
    unfold t
    rw [Category.assoc, pullback.condition, ← Category.assoc, hu, Category.id_comp]
  rw [←ht]
  let d := upperStarComp (ModuleCat.{1} (AstraPower.R 0)) t (U.ι)
  have l : IsIso ((t ≫ (U.ι))^*[(ModuleCat.{1} (AstraPower.R 0))].map f ≫ d.hom.app B) := by
    rw [d.hom.naturality, Functor.comp_map]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (d.hom.app B)

set_option maxHeartbeats 900000 in
theorem outChart (y : Y) (hy : y ∉ U) : IsZero ((Y.algClosurePoint y)^*[(ModuleCat.{1} (AstraPower.R 0))].obj (((U.ι))_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _))) := by
  apply isZero_upperStar_openImmersionLowerShriek_of_disjoint_range
  rw [Scheme.Opens.range_ι]
  apply Set.disjoint_left.mpr
  rintro _ h ⟨p,rfl⟩
  exact hy ((Scheme.algClosurePoint_base Y y p) ▸ h)


end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraZariski
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraK2
noncomputable section



variable {Y : Scheme}

set_option maxHeartbeats 1450000 in
theorem glued {ι : Type} (U : ι → Y.Opens) (B : (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))
    (h : ∀ y : Y, ∃ i, y ∈ U i) (v : ∀ i, 𝟙_ _ ≅ ((U i).ι)^*[(ModuleCat.{1} (AstraPower.R 0))].obj B) :
    Nonempty (B ≅ 𝟙_ _) := by
  let P := fun y : Y => (Y.algClosurePoint y)^*[(ModuleCat.{1} (AstraPower.R 0))]
  let T := fun i => ((U i).ι)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)
  let w := fun i => Functor.Monoidal.εIso ((U i).ι)^*[(ModuleCat.{1} (AstraPower.R 0))]
  let a : ∀ i, T i ⟶ 𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))) := fun i => chartMap (U i) _ (w i)
  let b : ∀ i, T i ⟶ B := fun i => chartMap (U i) _ (v i)
  have u : ∀ y : Y, Nonempty ((P y).obj (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) ≅ (P y).obj B) := by
    intro y
    obtain ⟨i,hi⟩ := h y
    have : IsIso ((P y).map (a i)) := inChart (U i) _ (w i) y hi
    have : IsIso ((P y).map (b i)) := inChart (U i) _ (v i) y hi
    exact ⟨(asIso ((P y).map (a i))).symm ≪≫ asIso ((P y).map (b i))⟩
  let e := fun y => (u y).some
  refine Nonempty.map (fun e : 𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))) ≅ B => e.symm) ?_
  refine AstraGlue.pieces (D := fun y : Y =>
    Sheaf (Spec (.of (AlgebraicClosure (Y.residueField y)))).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))
    P (fun m hm => detect m hm) a b ?_ e ?_
  · intro y
    obtain ⟨i,hi⟩ := h y
    exact ⟨i,inChart (U i) _ (w i) y hi⟩
  · intro y i
    by_cases hi : y ∈ U i
    · have : IsIso ((P y).map (a i)) := inChart (U i) _ (w i) y hi
      have : IsIso ((P y).map (b i)) := inChart (U i) _ (v i) y hi
      let d := (Functor.Monoidal.εIso (P y)).symm
      exact AstraIncComplex.eq_of_isIso_constantSheaf_A₂
        (asIso ((P y).map (a i)) ≪≫ d) ((e y).symm ≪≫ d) _ _
    · exact (outChart (U i) y hi).eq_of_src _ _

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraNoSpike
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraDeform
noncomputable section

set_option maxHeartbeats 650000 in
theorem monoAdj {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (a : L ⊣ R) (M : C) : Mono (L.map (a.unit.app M)) :=
  by
    have h : L.map (a.unit.app M) ≫ a.counit.app (L.obj M) = 𝟙 (L.obj M) :=
      a.left_triangle_components M
    constructor
    intro Z x y e
    have z := congrArg (fun w => w ≫ a.counit.app (L.obj M)) e
    rw [Category.assoc,Category.assoc,h] at z
    exact (Category.comp_id x).symm.trans (z.trans (Category.comp_id y))
variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {k : Type} [Field k] {Y U : Scheme.{0}}
    (g : Y ⟶ Spec (.of k)) [HasCompactification g] [QuasiCompact g]
    (b : Spec (.of k) ⟶ Y) [IsClosedImmersion b] (hb : b ≫ g = 𝟙 _)
    (j : U ⟶ Y) [IsOpenImmersion j] (h : Set.range b.base = (Set.range j.base)ᶜ)

include hb h in
set_option maxHeartbeats 650000 in
theorem noSpike (M : Sheaf Y.smallEtaleTopology (ModuleCat.{1} Λ))
    (hm : IsZero ((astraH (ModuleCat.{1} Λ) g 0).obj M)) :
    Mono ((upperStarLowerStarAdjunction (ModuleCat.{1} Λ) j).unit.app M) := by
  let a := upperStarLowerStarAdjunction (ModuleCat.{1} Λ) j
  let i := a.unit.app M
  let u := kernel.ι i
  have : Mono ((j)^*[(ModuleCat.{1} Λ)].map i) := monoAdj a M
  have hz : IsZero ((j)^*[(ModuleCat.{1} Λ)].obj (kernel i)) := by
    have he : (j)^*[(ModuleCat.{1} Λ)].map u = 0 := by
      rw [← cancel_mono ((j)^*[(ModuleCat.{1} Λ)].map i),← Functor.map_comp,kernel.condition,Functor.map_zero,zero_comp]
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono ((j)^*[(ModuleCat.{1} Λ)].map u)).mp
    rw [he,comp_zero,comp_zero]
  obtain ⟨V,⟨e⟩⟩ := mem_essImage_lowerStar_of_isZero_upperStar (i:=b) h hz
  let sc := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
  have ses : sc.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel sc (cokernelIsCokernel u))
      inferInstance inferInstance
  obtain ⟨_,_,_,_,_,_,_,_,ex,_⟩ := astraFront (ModuleCat.{1} Λ) g ses 0
  have := geAll Λ g ((sing Λ Y).obj (cokernel u)) 0 inferInstance
  have hz' : IsZero ((astraH (ModuleCat.{1} Λ) g (0-1)).obj (cokernel u)) :=
    DerivedCategory.isZero_of_isGE _ 0 _ (by decide)
  have hk : IsZero ((astraH (ModuleCat.{1} Λ) g 0).obj (kernel i)) :=
    ex.isZero_X₂ (hz'.eq_of_src _ _) (hm.eq_of_tgt _ _)
  obtain ⟨p⟩ := pointPush Λ g b hb V
  have hv : IsZero V := hk.of_iso (((astraH (ModuleCat.{1} Λ) g 0).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctor _ 0).mapIso p ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app V).symm)
  have hk' : IsZero (kernel i) := ((b)_*[(ModuleCat.{1} Λ)].map_isZero hv).of_iso e.symm
  exact Preadditive.mono_of_kernel_zero (hk'.eq_of_src _ _)

end
end AstraDeform

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraStalkBound
section
section
universe u
open CategoryTheory Limits Opposite
namespace AlgebraicGeometry
open Scheme
namespace Etale
variable {Λ : Type (u + 1)} [Ring Λ]
variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

set_option maxHeartbeats 1000000 in
theorem cardinal_sheafFiber_lowerStar
    (hX : ∀ (W : X.Etale) (w : W.left), IsDomain (W.left.presheaf.stalk w))
    [IsLocallyNoetherian X] (F : Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    [IsLocallyConstantSheaf F] (B : ℕ)
    (hB : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ U),
      Finite (ToType ((pointSmallEtale s).sheafFiber.obj F)) ∧
        Nat.card (ToType ((pointSmallEtale s).sheafFiber.obj F)) ≤ B)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    Nat.card (ToType ((pointSmallEtale s).sheafFiber.obj ((j)_*[ModuleCat.{u + 1} Λ].obj F))) ≤ max B 1 := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  let Φ := pointSmallEtale s
  let J := (j)_*[ModuleCat.{u + 1} Λ].obj F

  have key (E : Φ.fiber.Elements) : ∃ (W : X.Etale) (w : Φ.fiber.obj W) (k : W ⟶ E.1),
      Φ.fiber.map k w = E.2 ∧ IrreducibleSpace W.left := by
    obtain @⟨V, v⟩ := E
    have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (Y := X) V.hom
    obtain ⟨O, hO, hOirr⟩ := exists_isOpen_irreducibleSpace_of_isDomain_stalk (hX V)
      (v.left (IsLocalRing.closedPoint Ω))
    obtain ⟨v', hv'⟩ := exists_pointSmallEtale_fiber_ofOpens s v O (by
      rintro _ ⟨z, rfl⟩
      have : Subsingleton (Spec (.of Ω)) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
      rwa [@Subsingleton.elim (Spec (.of Ω)) this z (IsLocalRing.closedPoint Ω)])
    exact ⟨Etale.ofOpens V O, v', Etale.ofOpensι V O, hv', hOirr⟩
  classical
  have : Finite (ToType (Φ.sheafFiber.obj J)) := finite_sheafFiber_lowerStar j hX F B hB s
  letI : Fintype (ToType (Φ.sheafFiber.obj J)) := Fintype.ofFinite _
  let T : Finset (ToType (Φ.sheafFiber.obj J)) := Finset.univ

  have hrep (p : ToType (Φ.sheafFiber.obj J)) :
      ∃ (E : Φ.fiber.Elements) (σ : ToType (J.obj.obj (op E.1))),
      Φ.toPresheafFiber E.1 E.2 J.obj σ = p := by
    obtain ⟨V, v, σ, hσ⟩ := Φ.toPresheafFiber_jointly_surjective p
    exact ⟨Φ.fiber.elementsMk V v, σ, hσ⟩
  choose E σ hσ using hrep
  classical
  obtain ⟨E₀, hE₀⟩ := IsCofiltered.inf_objs_exists (T.image E)
  obtain ⟨W, w, k, hk, hW⟩ := key E₀
  let f (p : T) : E₀ ⟶ E p := (hE₀ (Finset.mem_image_of_mem E p.2)).some

  let r (p : T) : ToType (J.obj.obj (op W)) := J.obj.map (k ≫ (f p).1).op (σ p)
  have hr (p : T) : Φ.toPresheafFiber W w J.obj (r p) = p.1 := by
    have := Φ.toPresheafFiber_w_apply (k ≫ (f p).1) w J.obj (σ p)
    rw [CategoryTheory.Functor.map_comp_apply, hk, (f p).2] at this
    exact this.trans (hσ p)
  have hrinj : Function.Injective r := fun p q h ↦ Subtype.ext ((hr p).symm.trans
    ((congrArg _ h).trans (hr q)))
  obtain ⟨hfin, hcard⟩ := finite_and_natCard_le_of_irreducibleSpace j F B hB W
  have hcard' : Nat.card (ToType (J.obj.obj (op W))) ≤ max B 1 := hcard
  have : Finite (ToType (J.obj.obj (op W))) := hfin
  have := Nat.card_le_card_of_injective r hrinj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_univ] at this
  rw [Nat.card_eq_fintype_card]
  exact this.trans hcard'



end Etale
end AlgebraicGeometry

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBottomGeo
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraDeform
noncomputable section

variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {k : Type} [Field k] [IsAlgClosed k] {X Y U : Scheme.{0}}
    (f : X ⟶ Y) [HasCompactification f]
    (g : Y ⟶ Spec (.of k)) [HasCompactification g] [QuasiCompact g] [HasCompactification (f ≫ g)]
    (b : Spec (.of k) ⟶ Y) [IsClosedImmersion b] (hb : b ≫ g = 𝟙 _)
    (j : U ⟶ Y) [IsOpenImmersion j] (h : Set.range b.base = (Set.range j.base)ᶜ)

include hb h in
set_option maxHeartbeats 1200000 in
theorem bottomBound [IsLocallyNoetherian Y]
    (hy : ∀ (W : Y.Etale) (w : W.left), IsDomain (W.left.presheaf.stalk w))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) (m : ℤ)
    (hf : ∀ i : ℤ, i < m → IsZero ((astraH (ModuleCat.{1} Λ) f i).obj F))
    (hz : IsZero ((astraH (ModuleCat.{1} Λ) (f ≫ g) m).obj F))
    [IsLocallyConstantSheaf ((j)^*[(ModuleCat.{1} Λ)].obj ((astraH (ModuleCat.{1} Λ) f m).obj F))] (B : ℕ)
    (hB : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ U),
      Finite (ToType ((pointSmallEtale s).sheafFiber.obj ((j)^*[(ModuleCat.{1} Λ)].obj ((astraH (ModuleCat.{1} Λ) f m).obj F)))) ∧
        Nat.card (ToType ((pointSmallEtale s).sheafFiber.obj ((j)^*[(ModuleCat.{1} Λ)].obj ((astraH (ModuleCat.{1} Λ) f m).obj F)))) ≤ B) :
    Nat.card (ToType ((pointSmallEtale b).sheafFiber.obj ((astraH (ModuleCat.{1} Λ) f m).obj F))) ≤ max B 1 := by
  let M := (astraH (ModuleCat.{1} Λ) f m).obj F
  let N := (j)^*[(ModuleCat.{1} Λ)].obj M
  have := noSpike Λ g b hb j h M (bottom Λ f g F m hf hz)
  let u := (pointSmallEtale b).sheafFiber.map ((upperStarLowerStarAdjunction (ModuleCat.{1} Λ) j).unit.app M)
  have : Finite (ToType ((pointSmallEtale b).sheafFiber.obj (((j)^*[(ModuleCat.{1} Λ)] ⋙ (j)_*[(ModuleCat.{1} Λ)]).obj M))) := finite_sheafFiber_lowerStar j hy N B hB b
  have hi := (ModuleCat.mono_iff_injective u).mp (by infer_instance)
  exact (@Nat.card_le_card_of_injective _ _ this u hi).trans
    (cardinal_sheafFiber_lowerStar j hy N B hB b)
include hb h in
set_option maxHeartbeats 1200000 in
theorem bottomGeo  [IsLocallyNoetherian Y]
    (hy : ∀ (W : Y.Etale) (w : W.left), IsDomain (W.left.presheaf.stalk w))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) (m : ℤ)
    (hf : ∀ i : ℤ, i < m → IsZero ((astraH (ModuleCat.{1} Λ) f i).obj F))
    (hz : IsZero ((astraH (ModuleCat.{1} Λ) (f ≫ g) m).obj F))
    [IsLocallyConstantSheaf ((j)^*[(ModuleCat.{1} Λ)].obj ((astraH (ModuleCat.{1} Λ) f m).obj F))] (B : ℕ)
    {T : Scheme.{0}} {i : T ⟶ X} {p : T ⟶ Spec (.of k)} [HasCompactification p] [QuasiCompact p]
    (sq : IsPullback i p f b)
    (hB : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ U),
      ∃ (V : Scheme.{0}) (v : V ⟶ X) (a : V ⟶ Spec (.of Ω)) (_ha : HasCompactification a) (_hq : QuasiCompact a),
      IsPullback v a f (s ≫ j) ∧
      Finite (ToType (H_c(a)[(ModuleCat.{1} Λ)](m).obj ((sing Λ V).obj ((v)^*[(ModuleCat.{1} Λ)].obj F)))) ∧
      Nat.card (ToType (H_c(a)[(ModuleCat.{1} Λ)](m).obj ((sing Λ V).obj ((v)^*[(ModuleCat.{1} Λ)].obj F)))) ≤ B) :
    Nat.card (ToType (H_c(p)[(ModuleCat.{1} Λ)](m).obj ((sing Λ T).obj ((i)^*[(ModuleCat.{1} Λ)].obj F)))) ≤ max B 1 := by
  obtain ⟨e⟩ := fiberGeo Λ sq F m
  refine (Nat.card_congr e.symm.toLinearEquiv.toEquiv).le.trans
    (bottomBound Λ f g b hb j h hy F m hf hz B (boundOfCharts Λ j _ B ?_))
  intro Ω _ _ s
  obtain ⟨V,v,a,ha,hq,sq',hu,hv⟩ := hB Ω s
  obtain ⟨e'⟩ := fiberGeo Λ sq' F m
  exact ⟨Finite.of_equiv _ e'.symm.toLinearEquiv.toEquiv,
    (Nat.card_congr e'.toLinearEquiv.toEquiv).le.trans hv⟩

end
end AstraDeform

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraChartIso
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
namespace AstraDeform
theorem chartIso {Λ : Type 1} [Ring Λ] {X : Scheme.{0}} [IrreducibleSpace X]
    (I : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) [IsLocallyConstantSheaf I]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    {Ω' : Type} [Field Ω'] [IsSepClosed Ω'] (s' : Spec (.of Ω') ⟶ X) :
    Nonempty ((pointSmallEtale s).sheafFiber.obj I ≅ (pointSmallEtale s').sheafFiber.obj I) := by
  obtain ⟨U, hu, hx, N, hN⟩ := exists_isOpen_nonempty_sheafFiber_iso I (s.base (IsLocalRing.closedPoint Ω))
  obtain ⟨V, hv, hy, M, hM⟩ := exists_isOpen_nonempty_sheafFiber_iso I (s'.base (IsLocalRing.closedPoint Ω'))
  obtain ⟨z, _, hzu, hzv⟩ := (IrreducibleSpace.isIrreducible_univ X).2 U V hu hv
    ⟨_, Set.mem_univ _, hx⟩ ⟨_, Set.mem_univ _, hy⟩
  obtain ⟨u⟩ := hN _ s hx
  obtain ⟨v⟩ := hM _ s' hy
  obtain ⟨a⟩ := hN _ (X.algClosurePoint z) (by erw [algClosurePoint_base]; exact hzu)
  obtain ⟨b⟩ := hM _ (X.algClosurePoint z) (by erw [algClosurePoint_base]; exact hzv)
  exact ⟨u ≪≫ a.symm ≪≫ b ≪≫ v.symm⟩

end AstraDeform

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOnePoint
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraDeform
noncomputable section

variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {k : Type} [Field k] [IsAlgClosed k] {X Y U : Scheme.{0}}
    (f : X ⟶ Y) [HasCompactification f]
    (g : Y ⟶ Spec (.of k)) [HasCompactification g] [QuasiCompact g] [HasCompactification (f ≫ g)]
    (b : Spec (.of k) ⟶ Y) [IsClosedImmersion b] (hb : b ≫ g = 𝟙 _)
    (j : U ⟶ Y) [IsOpenImmersion j] (h : Set.range b.base = (Set.range j.base)ᶜ)

include hb h in
set_option maxHeartbeats 1200000 in
theorem onePoint [IrreducibleSpace U] [IsLocallyNoetherian Y]
    (hy : ∀ (W : Y.Etale) (w : W.left), IsDomain (W.left.presheaf.stalk w))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) (m : ℤ)
    (hf : ∀ i : ℤ, i < m → IsZero ((astraH (ModuleCat.{1} Λ) f i).obj F))
    (hz : IsZero ((astraH (ModuleCat.{1} Λ) (f ≫ g) m).obj F))
    [IsLocallyConstantSheaf ((j)^*[(ModuleCat.{1} Λ)].obj ((astraH (ModuleCat.{1} Λ) f m).obj F))] 
    {T : Scheme.{0}} {i : T ⟶ X} {p : T ⟶ Spec (.of k)} [HasCompactification p] [QuasiCompact p]
    (sq : IsPullback i p f b)

    (s : Spec (.of k) ⟶ U)
    {V : Scheme.{0}} {v : V ⟶ X} {a : V ⟶ Spec (.of k)} [HasCompactification a] [QuasiCompact a]
    (sq' : IsPullback v a f (s ≫ j))
    (hfin : Finite (ToType (H_c(a)[(ModuleCat.{1} Λ)](m).obj ((sing Λ V).obj ((v)^*[(ModuleCat.{1} Λ)].obj F))))) :
    Nat.card (ToType (H_c(p)[(ModuleCat.{1} Λ)](m).obj ((sing Λ T).obj ((i)^*[(ModuleCat.{1} Λ)].obj F)))) ≤
      Nat.card (ToType (H_c(a)[(ModuleCat.{1} Λ)](m).obj ((sing Λ V).obj ((v)^*[(ModuleCat.{1} Λ)].obj F)))) := by
  let M := (astraH (ModuleCat.{1} Λ) f m).obj F
  let N := (j)^*[(ModuleCat.{1} Λ)].obj M
  let C := H_c(a)[(ModuleCat.{1} Λ)](m).obj ((sing Λ V).obj ((v)^*[(ModuleCat.{1} Λ)].obj F))
  obtain ⟨e⟩ := fiberGeo Λ sq F m
  obtain ⟨e'⟩ := fiberGeo Λ sq' F m
  have hn : 1 ≤ Nat.card (ToType C) := Nat.card_pos
  refine (Nat.card_congr e.symm.toLinearEquiv.toEquiv).le.trans
    ((bottomBound Λ f g b hb j h hy F m hf hz (Nat.card (ToType C)) ?_).trans (max_le le_rfl hn))
  intro Ω _ _ t
  obtain ⟨u⟩ := chartIso N t s
  let w := u ≪≫ (upperStarCompSheafFiberIso (ModuleCat.{1} Λ) j s).app M ≪≫ e'
  exact ⟨Finite.of_equiv _ w.symm.toLinearEquiv.toEquiv,
    (Nat.card_congr w.toLinearEquiv.toEquiv).le⟩

end
end AstraDeform

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisAmp
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open AstraGWX
namespace AstraK2
noncomputable section

variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {X Y Z : Scheme}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasCompactification f] [HasCompactification g] [HasCompactification (f ≫ g)]

set_option maxHeartbeats 870000 in
theorem axisAmp (h : affineFibers f 1)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) (d : F ⟶ F) (hd : d ≫ d = (2:ℕ) • d)
    (hz : ∀ (j : ℤ) (t : Y),
      (2:ℕ) • (Y.algClosurePoint t)^*[(ModuleCat.{1} Λ)].map ((astraH (ModuleCat.{1} Λ) f j).map d) = 0) (q : ℤ) :
    (32:ℕ) • (astraH (ModuleCat.{1} Λ) (f ≫ g) q).map d = 0 := by
  have a := relativeAmp Λ f 1 h F
  refine AstraNil.composite Λ f g 0 2 q F a.1 a.2 d hd 1 ?_
  intro j _ _
  have : (astraH (ModuleCat.{1} Λ) g (q-j)).Additive := by unfold astraH; infer_instance
  rw [← Functor.map_nsmul]
  have z : (2^1:ℕ) • (astraH (ModuleCat.{1} Λ) f j).map d = 0 := by
    apply mapZero Λ
    intro t
    rw [Functor.map_nsmul,pow_one]
    exact hz j t
  rw [z,Functor.map_zero]

end
end AstraK2

end
end
