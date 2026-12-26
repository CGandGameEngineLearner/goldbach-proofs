import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.FiniteComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.ConstantSheafEnd
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Finite.Isotypic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.Basic

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXFiniteAPI
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_GWXOnePointD1Stalk
section
section





open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Etale


namespace GouGWXOnePointD1Stalk


noncomputable section


universe u


section TwoTermStalkIdentity


variable {Λ : Type (u + 1)} [CommRing Λ]




def lowerStarConstantSheafPullback {Y Z P : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) (π : P ⟶ Z) (h : π ≫ p = q) :
    (p)_*[ModuleCat Λ].obj (𝟙_ _) ⟶ (q)_*[ModuleCat Λ].obj (𝟙_ _) :=
  (p)_*[ModuleCat Λ].map (Functor.LaxMonoidal.ε (π)_*[ModuleCat Λ]) ≫
    (Etale.lowerStarComp (ModuleCat Λ) π p q h.symm).hom.app (𝟙_ _)



def constantSheafStalkTransition {Z P : Scheme.{u}} (π : P ⟶ Z) [IsFinite π]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ P) :
    (pointSmallEtale (s ≫ π)).sheafFiber.obj (𝟙_ (Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ))) ⟶
      (pointSmallEtale s).sheafFiber.obj (𝟙_ (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :=
  (pointSmallEtale (s ≫ π)).sheafFiber.map
      (Functor.LaxMonoidal.ε (π)_*[ModuleCat.{u + 1} Λ]) ≫
    Etale.stalkRestrict (ModuleCat.{u + 1} Λ) π (s ≫ π) ⟨s, rfl⟩ (𝟙_ _)




lemma sheafFiber_map_lowerStarConstantSheafPullback_stalkRestrict {Y Z P : Scheme.{u}}
    (p : Z ⟶ Y) [IsFinite p] (q : P ⟶ Y) [IsFinite q]
    (π : P ⟶ Z) [IsFinite π] (h : π ≫ p = q)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (s : Scheme.Hom.GeometricFiber q y) :
    (pointSmallEtale y).sheafFiber.map (lowerStarConstantSheafPullback (Λ := Λ) p q π h) ≫
        Etale.stalkRestrict (ModuleCat.{u + 1} Λ) q y s (𝟙_ _) =
      Etale.stalkRestrict (ModuleCat.{u + 1} Λ) p y
          ⟨s.1 ≫ π, by rw [Category.assoc, h, s.2]⟩ (𝟙_ _) ≫
        constantSheafStalkTransition (Λ := Λ) π s.1 := by
  dsimp [lowerStarConstantSheafPullback, constantSheafStalkTransition]
  rw [Functor.map_comp, Category.assoc,
    Etale.sheafFiber_map_lowerStarComp_hom_app_stalkRestrict (ModuleCat.{u + 1} Λ) π p q h.symm
      y s,
    ← Category.assoc, ← Etale.stalkRestrict_naturality, Category.assoc]





def orderedD1 {Y Z P : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) (π₁ π₂ : P ⟶ Z)
    (h₁ : π₁ ≫ p = q) (h₂ : π₂ ≫ p = q) :
    (p)_*[ModuleCat Λ].obj (𝟙_ _) ⟶ (q)_*[ModuleCat Λ].obj (𝟙_ _) :=
  lowerStarConstantSheafPullback (Λ := Λ) p q π₁ h₁ +
    lowerStarConstantSheafPullback (Λ := Λ) p q π₂ h₂






theorem sheafFiber_map_orderedD1_stalkRestrict {Y Z P : Scheme.{u}}
    (p : Z ⟶ Y) [IsFinite p] (q : P ⟶ Y) [IsFinite q]
    (π₁ π₂ : P ⟶ Z) [IsFinite π₁] [IsFinite π₂]
    (h₁ : π₁ ≫ p = q) (h₂ : π₂ ≫ p = q)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (s : Scheme.Hom.GeometricFiber q y) :
    (pointSmallEtale y).sheafFiber.map (orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂) ≫
        Etale.stalkRestrict (ModuleCat.{u + 1} Λ) q y s (𝟙_ _) =
      Etale.stalkRestrict (ModuleCat.{u + 1} Λ) p y
          ⟨s.1 ≫ π₁, by rw [Category.assoc, h₁, s.2]⟩ (𝟙_ _) ≫
        constantSheafStalkTransition (Λ := Λ) π₁ s.1 +
      Etale.stalkRestrict (ModuleCat.{u + 1} Λ) p y
          ⟨s.1 ≫ π₂, by rw [Category.assoc, h₂, s.2]⟩ (𝟙_ _) ≫
        constantSheafStalkTransition (Λ := Λ) π₂ s.1 := by
  have hadd : (pointSmallEtale y).sheafFiber.map (orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂) =
      (pointSmallEtale y).sheafFiber.map (lowerStarConstantSheafPullback (Λ := Λ) p q π₁ h₁) +
      (pointSmallEtale y).sheafFiber.map (lowerStarConstantSheafPullback (Λ := Λ) p q π₂ h₂) := by
    let α₁ := (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft
      (lowerStarConstantSheafPullback (Λ := Λ) p q π₁ h₁).hom
    let α₂ := (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft
      (lowerStarConstantSheafPullback (Λ := Λ) p q π₂ h₂).hom
    have hwhisk : (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft
        (orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂).hom = α₁ + α₂ := by
      ext j; rfl
    have hcolim : colimMap (α₁ + α₂) = colimMap α₁ + colimMap α₂ :=
      colimit.hom_ext fun j ↦ by
        rw [Preadditive.comp_add, ι_colimMap, ι_colimMap, ι_colimMap]
        exact Preadditive.add_comp _ _ _ _ _ _
    exact (congrArg colimMap hwhisk).trans hcolim
  rw [hadd, Preadditive.add_comp,
    sheafFiber_map_lowerStarConstantSheafPullback_stalkRestrict p q π₁ h₁ y s,
    sheafFiber_map_lowerStarConstantSheafPullback_stalkRestrict p q π₂ h₂ y s]







theorem stalkIsoPi_orderedD1_comp_pi {Y Z P : Scheme.{u}}
    (p : Z ⟶ Y) [IsFinite p] (q : P ⟶ Y) [IsFinite q]
    (π₁ π₂ : P ⟶ Z) [IsFinite π₁] [IsFinite π₂]
    (h₁ : π₁ ≫ p = q) (h₂ : π₂ ≫ p = q)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (s : Scheme.Hom.GeometricFiber q y) :
    (Etale.stalkIsoPi (ModuleCat.{u + 1} Λ) p y (𝟙_ _)).inv ≫
        (pointSmallEtale y).sheafFiber.map (orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂) ≫
        (Etale.stalkIsoPi (ModuleCat.{u + 1} Λ) q y (𝟙_ _)).hom ≫
        Pi.π (fun s' : Scheme.Hom.GeometricFiber q y ↦
          (pointSmallEtale s'.1).sheafFiber.obj (𝟙_ _)) s =
      Pi.π (fun t : Scheme.Hom.GeometricFiber p y ↦
          (pointSmallEtale t.1).sheafFiber.obj (𝟙_ _))
          ⟨s.1 ≫ π₁, by rw [Category.assoc, h₁, s.2]⟩ ≫
        constantSheafStalkTransition (Λ := Λ) π₁ s.1 +
      Pi.π (fun t : Scheme.Hom.GeometricFiber p y ↦
          (pointSmallEtale t.1).sheafFiber.obj (𝟙_ _))
          ⟨s.1 ≫ π₂, by rw [Category.assoc, h₂, s.2]⟩ ≫
        constantSheafStalkTransition (Λ := Λ) π₂ s.1 := by
  rw [Etale.stalkIsoPi_hom, Pi.lift_comp_π,
    sheafFiber_map_orderedD1_stalkRestrict p q π₁ π₂ h₁ h₂ y s,
    Preadditive.comp_add]
  have hpi : ∀ t : Scheme.Hom.GeometricFiber p y,
      (Etale.stalkIsoPi (ModuleCat.{u + 1} Λ) p y (𝟙_ _)).inv ≫
        Etale.stalkRestrict (ModuleCat.{u + 1} Λ) p y t (𝟙_ _) =
      Pi.π (fun t' : Scheme.Hom.GeometricFiber p y ↦
        (pointSmallEtale t'.1).sheafFiber.obj (𝟙_ _)) t := by
    intro t
    have h1 := Pi.lift_comp_π (fun t' : Scheme.Hom.GeometricFiber p y ↦
        Etale.stalkRestrict (ModuleCat.{u + 1} Λ) p y t' (𝟙_ _)) t
    rw [← h1, ← Etale.stalkIsoPi_hom, Iso.inv_hom_id_assoc]
  congr 1 <;> rw [← Category.assoc, hpi]




lemma lowerStarConstantSheafPullback_comp_section {Y Z P : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) (π : P ⟶ Z) (Δ : Z ⟶ P)
    (h : π ≫ p = q) (hΔπ : Δ ≫ π = 𝟙 Z) :
    lowerStarConstantSheafPullback (Λ := Λ) p q π h ≫
      lowerStarConstantSheafPullback (Λ := Λ) q p Δ (by rw [← h, ← Category.assoc, hΔπ, Category.id_comp]) =
      𝟙 ((p)_*[ModuleCat Λ].obj (𝟙_ _)) := by
  have hΔq : Δ ≫ q = p := by rw [← h, ← Category.assoc, hΔπ, Category.id_comp]
  have key := congr_app (Etale.lowerStarComp_assoc' (ModuleCat Λ) Δ π p (𝟙 Z) q p
    hΔπ.symm h.symm (Category.id_comp p).symm) (𝟙_ _)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at key
  have hstep : lowerStarConstantSheafPullback (Λ := Λ) p q π h ≫
      lowerStarConstantSheafPullback (Λ := Λ) q p Δ hΔq =
      (p)_*[ModuleCat Λ].map (Functor.LaxMonoidal.ε (𝟙 Z)_*[ModuleCat Λ]) ≫
        (Etale.lowerStarComp (ModuleCat Λ) (𝟙 Z) p p (Category.id_comp p).symm).hom.app (𝟙_ _) := by
    dsimp [lowerStarConstantSheafPullback]
    rw [Etale.ε_lowerStar_comp Δ π (𝟙 Z) hΔπ.symm]
    simp only [Functor.map_comp, Category.assoc, key]
    rw [← NatTrans.naturality_assoc]
    rfl
  rw [hstep, Etale.ε_lowerStar_id, Etale.lowerStarComp_id_left]
  simp [← Functor.map_comp]





theorem orderedD1_comp_diagonal_eq_zero {Y Z P : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) (π₁ π₂ : P ⟶ Z) (Δ : Z ⟶ P)
    (h₁ : π₁ ≫ p = q) (h₂ : π₂ ≫ p = q)
    (hΔ₁ : Δ ≫ π₁ = 𝟙 Z) (hΔ₂ : Δ ≫ π₂ = 𝟙 Z)
    (h2 : (2 : Λ) = 0) :
    orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂ ≫
      lowerStarConstantSheafPullback (Λ := Λ) q p Δ
        (by rw [← h₁, ← Category.assoc, hΔ₁, Category.id_comp]) = 0 := by
  dsimp [orderedD1]
  rw [Preadditive.add_comp,
    lowerStarConstantSheafPullback_comp_section p q π₁ Δ h₁ hΔ₁,
    lowerStarConstantSheafPullback_comp_section p q π₂ Δ h₂ hΔ₂]
  have hadd : (𝟙 ((p)_*[ModuleCat Λ].obj (𝟙_ _)) + 𝟙 ((p)_*[ModuleCat Λ].obj (𝟙_ _))) =
      (2 : ℕ) • 𝟙 ((p)_*[ModuleCat Λ].obj (𝟙_ _)) := by
    rw [two_smul]
  rw [hadd]
  ext ⟨U⟩ x
  change (2 : ℕ) • x = 0
  rw [← Nat.cast_smul_eq_nsmul Λ 2 x]
  simp [h2]


end TwoTermStalkIdentity


section DistinctLabeledOpenStalks


variable (A : Type (u + 2)) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [HasSmallSiteSheafify A]


omit [HasSmallSiteSheafify A] in




lemma isZero_sheafFiber_openImmersionLowerShriek_outside {U P : Scheme.{u}}
    (j : U ⟶ P) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ P) (hs : s.base (IsLocalRing.closedPoint Ω) ∉ Set.range j.base)
    (F : Sheaf U.smallEtaleTopology A) :
    IsZero ((pointSmallEtale s).sheafFiber.obj ((j)_!open[A].obj F)) :=
  (Etale.isZero_uliftSheafFiber_openImmersionLowerShriek_obj A j s hs F).of_iso
    ((((pointSmallEtale s).uliftSheafFiberIso.{u + 1} A).app ((j)_!open[A].obj F)).symm)


omit [HasSmallSiteSheafify A] in



def sheafFiber_openImmersionLowerShriek_insideIso {U P : Scheme.{u}}
    (j : U ⟶ P) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (sU : Spec (.of Ω) ⟶ U) (F : Sheaf U.smallEtaleTopology A) :
    (pointSmallEtale (sU ≫ j)).sheafFiber.obj ((j)_!open[A].obj F) ≅
      (pointSmallEtale sU).sheafFiber.obj F :=
  ((((pointSmallEtale (sU ≫ j)).uliftSheafFiberIso.{u + 1} A).app ((j)_!open[A].obj F)).symm) ≪≫
    ((Etale.openImmersionLowerShriekCompUliftSheafFiberIso A j sU).app F) ≪≫
    (((pointSmallEtale sU).uliftSheafFiberIso.{u + 1} A).app F)









def finiteOpenLowerShriekStalkIsoPi {U X V Y : Scheme.{u}}
    {jX : U ⟶ X} {v : U ⟶ V} {vbar : X ⟶ Y} {jY : V ⟶ Y}
    [IsOpenImmersion jX] [IsOpenImmersion jY] [IsFinite vbar]
    {FC : A → A → Type (u + 2)} {CC : A → Type (u + 1)}
    [∀ P Q, FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory A FC]
    [(forget A).ReflectsIsomorphisms]
    [PreservesFilteredColimitsOfSize.{u + 1, u + 1} (forget A)]
    [∀ Z : Scheme.{u}, Z.smallEtaleTopology.HasSheafCompose (forget A)]
    (sq : IsPullback jX v vbar jY)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (y : Spec (.of Ω) ⟶ Y) (F : Sheaf U.smallEtaleTopology A) :
    (pointSmallEtale y).sheafFiber.obj ((jY)_!open[A].obj ((v)_*[A].obj F)) ≅
      ∏ᶜ fun s : Scheme.Hom.GeometricFiber vbar y ↦
        (pointSmallEtale s.1).sheafFiber.obj ((jX)_!open[A].obj F) :=
  have := Etale.isIso_finiteOpenComparison_app A sq F
  (pointSmallEtale y).sheafFiber.mapIso (asIso ((Etale.finiteOpenComparison A sq).app F)) ≪≫
    Etale.stalkIsoPi A vbar y ((jX)_!open[A].obj F)


end DistinctLabeledOpenStalks


end


end GouGWXOnePointD1Stalk
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_GWXOnePointD1FactorAndDescent
section
section





open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Etale
open GouGWXOnePointD1Stalk


namespace GouGWXOnePointD1FactorAndDescent


noncomputable section


universe u


variable {Λ : Type (u + 1)} [CommRing Λ]








def isLimit_kernelFork_of_isIso_uliftSheafFiber_lift {S : Scheme.{u}}
    {K X Y : Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    (f : K ⟶ X) (g : X ⟶ Y) (hfg : f ≫ g = 0)
    (h : ∀ x : S, IsIso ((S.uliftPointSmallEtale x).sheafFiber.map (kernel.lift g f hfg))) :
    IsLimit (KernelFork.ofι f hfg) := by
  haveI : IsIso (kernel.lift g f hfg) :=
    Scheme.isIso_of_isIso_sheafFiber_map (kernel.lift g f hfg) h
  refine IsLimit.ofIsoLimit (limit.isLimit (parallelPair g 0)) ?_
  refine Fork.ext (asIso (kernel.lift g f hfg)).symm ?_
  simp


lemma isIso_stalk_ε_comp_stalkRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (u : Scheme.Hom.GeometricFiber f y) :
    IsIso ((pointSmallEtale y).sheafFiber.map (Functor.LaxMonoidal.ε (f)_*[ModuleCat.{u + 1} Λ]) ≫
      Etale.stalkRestrict (ModuleCat.{u + 1} Λ) f y u (𝟙_ _)) := by
  rcases u with ⟨u, rfl⟩
  exact Etale.isIso_sheafFiber_map_ε_comp_stalkRestrict f u


private lemma preservesKernel_iso_hom_comp_ι {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {X Y : C} (g : X ⟶ Y) [HasKernel g] [HasKernel (F.map g)] [PreservesLimit (parallelPair g 0) F] :
    (PreservesKernel.iso F g).hom ≫ kernel.ι (F.map g) = F.map (kernel.ι g) := by
  simp [PreservesKernel.iso]







lemma openImmersionCounit_comp_ε_eq_zero {U Z P : Scheme.{u}}
    (j : U ⟶ P) [IsOpenImmersion j] (Δ : Z ⟶ P)
    (hdisj : Disjoint (Set.range j.base) (Set.range Δ.base)) :
    (Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        (𝟙_ (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))) ≫
      Functor.LaxMonoidal.ε (Δ)_*[ModuleCat.{u + 1} Λ] = 0 := by
  let A := ModuleCat.{u + 1} Λ
  have hzero : IsZero ((Etale.openImmersionRestriction A j).obj ((Δ)_*[A].obj (𝟙_ _))) :=
    Etale.isZero_openImmersionRestriction_lowerStar A Δ j hdisj.symm (𝟙_ _)
  have hsub1 : Subsingleton ((j)^*[A].obj (𝟙_ _) ⟶
      (Etale.openImmersionRestriction A j).obj ((Δ)_*[A].obj (𝟙_ _))) :=
    ⟨fun a b ↦ hzero.eq_of_tgt a b⟩
  have hsub2 : Subsingleton ((j)_!open[A].obj ((j)^*[A].obj (𝟙_ _)) ⟶ (Δ)_*[A].obj (𝟙_ _)) :=
    ((Etale.openImmersionLowerShriekAdjunction A j).homEquiv _ _).subsingleton
  exact hsub2.elim _ _







def isLimit_kernelFork_openImmersionCounit {U Z P : Scheme.{u}}
    (j : U ⟶ P) [IsOpenImmersion j] (Δ : Z ⟶ P) [IsFinite Δ]
    (π : P ⟶ Z) (hΔπ : Δ ≫ π = 𝟙 Z)
    (hdisj : Disjoint (Set.range j.base) (Set.range Δ.base))
    (hLift : ∀ x : P, (P.algClosurePoint x).base (IsLocalRing.closedPoint _) ∉ Set.range j.base →
      ∃ t : Spec (.of (AlgebraicClosure (P.residueField x))) ⟶ Z, t ≫ Δ = P.algClosurePoint x) :
    IsLimit (KernelFork.ofι
      ((Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        (𝟙_ (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))))
      (openImmersionCounit_comp_ε_eq_zero (Λ := Λ) j Δ hdisj)) := by
  let A := ModuleCat.{u + 1} Λ
  let ι := (Etale.openImmersionLowerShriekUpperStarAdjunction A j).counit.app (𝟙_ _)
  let εΔ := Functor.LaxMonoidal.ε (Δ)_*[A]
  let h0 := openImmersionCounit_comp_ε_eq_zero (Λ := Λ) j Δ hdisj
  refine isLimit_kernelFork_of_isIso_uliftSheafFiber_lift ι εΔ h0 fun x ↦ ?_
  let s := P.algClosurePoint x
  let F := ((pointSmallEtale s).ulift.{u + 1}).sheafFiber (A := A)
  have : PreservesFiniteLimits F := inferInstance
  by_cases hs : s.base (IsLocalRing.closedPoint _) ∈ Set.range j.base
  ·                                                                                  
    have hIso_jι : IsIso ((j)^*[A].map ι) := by
      have htri := (Etale.openImmersionLowerShriekUpperStarAdjunction A j).right_triangle_components
        (Y := (𝟙_ (Sheaf P.smallEtaleTopology A)))
      have : IsIso ((Etale.openImmersionLowerShriekUpperStarAdjunction A j).unit.app _ ≫
          (j)^*[A].map ι) := by
        rw [htri]; exact IsIso.id _
      exact IsIso.of_isIso_comp_left
        ((Etale.openImmersionLowerShriekUpperStarAdjunction A j).unit.app _) ((j)^*[A].map ι)
    have hIso_Fι : IsIso (F.map ι) := by
      let t := IsOpenImmersion.lift j s (Scheme.range_base_subset_of_closedPoint_mem s hs)
      have ht : t ≫ j = s := IsOpenImmersion.lift_fac j s _
      have h := Etale.isIso_uliftSheafFiber_comp_map_of_isIso_upperStar_map A j ι hIso_jι t
      rwa [ht] at h
    have hEmpty : IsEmpty (Scheme.Hom.GeometricFiber Δ s) := by
      refine ⟨fun t ↦ ?_⟩
      have hmem : s.base (IsLocalRing.closedPoint _) ∈ Set.range Δ.base := by
        refine ⟨t.1.base (IsLocalRing.closedPoint _), ?_⟩
        exact congrArg (fun f : Spec _ ⟶ P ↦ f.base (IsLocalRing.closedPoint _)) t.2
      exact Set.disjoint_left.mp hdisj hs hmem
    have hZero_Δ : IsZero (F.obj ((Δ)_*[A].obj (𝟙_ _))) := by
      have e₁ : F.obj ((Δ)_*[A].obj (𝟙_ _)) ≅ (pointSmallEtale s).sheafFiber.obj ((Δ)_*[A].obj (𝟙_ _)) :=
        ((pointSmallEtale s).uliftSheafFiberIso.{u + 1} A).app _
      have e₂ := Etale.stalkIsoPi A Δ s (𝟙_ _)
      have hZeroPi : IsZero (∏ᶜ fun t : Scheme.Hom.GeometricFiber Δ s ↦
          (pointSmallEtale t.1).sheafFiber.obj (𝟙_ (Sheaf Z.smallEtaleTopology A))) :=
        (IsZero.iff_id_eq_zero _).mpr (by apply Pi.hom_ext; intro t; exact hEmpty.elim t)
      exact hZeroPi.of_iso (e₁ ≪≫ e₂)
    have hZero_Fε : F.map εΔ = 0 := hZero_Δ.eq_of_tgt _ _
    have hIso_ki : IsIso (F.map (kernel.ι εΔ)) := by
      have hIso_k : IsIso (kernel.ι (F.map εΔ)) := by
        refine ⟨⟨kernel.lift (F.map εΔ) (𝟙 _) (by simp [hZero_Fε]), ?_, ?_⟩⟩
        · apply equalizer.hom_ext; simp
        · simp
      have he : (PreservesKernel.iso F εΔ).hom ≫ kernel.ι (F.map εΔ) = F.map (kernel.ι εΔ) :=
        preservesKernel_iso_hom_comp_ι F εΔ
      rw [← he]
      infer_instance
    have hcomp : IsIso (F.map (kernel.lift εΔ ι h0) ≫ F.map (kernel.ι εΔ)) := by
      rw [← F.map_comp, kernel.lift_ι]; exact hIso_Fι
    exact IsIso.of_isIso_comp_right (F.map (kernel.lift εΔ ι h0)) (F.map (kernel.ι εΔ))
  ·                                                                                        

    have hZero_src : IsZero (F.obj ((j)_!open[A].obj ((j)^*[A].obj (𝟙_ _)))) :=
      Etale.isZero_uliftSheafFiber_openImmersionLowerShriek_obj A j s hs _
    obtain ⟨t₀, ht₀⟩ := hLift x hs
    have hUnique : Unique (Scheme.Hom.GeometricFiber Δ s) :=
      { default := ⟨t₀, ht₀⟩
        uniq := fun t ↦ by
          apply Subtype.ext
          have h1 : t.1 ≫ Δ ≫ π = t₀ ≫ Δ ≫ π := by
            rw [← Category.assoc, ← Category.assoc, t.2, ht₀]
          simpa [hΔπ] using h1 }
    have hIso_stalk : IsIso ((pointSmallEtale s).sheafFiber.map εΔ) := by
      have hcomp : (pointSmallEtale s).sheafFiber.map εΔ ≫
          (Etale.stalkIsoPi A Δ s (𝟙_ (Sheaf Z.smallEtaleTopology A))).hom ≫
          Pi.π (fun t : Scheme.Hom.GeometricFiber Δ s ↦
            (pointSmallEtale t.1).sheafFiber.obj (𝟙_ (Sheaf Z.smallEtaleTopology A))) ⟨t₀, ht₀⟩ =
          (pointSmallEtale s).sheafFiber.map εΔ ≫
            Etale.stalkRestrict A Δ s ⟨t₀, ht₀⟩ (𝟙_ (Sheaf Z.smallEtaleTopology A)) := by
        rw [Etale.stalkIsoPi_hom, Pi.lift_comp_π]
      have hIso_π : IsIso (Pi.π (fun t : Scheme.Hom.GeometricFiber Δ s ↦
          (pointSmallEtale t.1).sheafFiber.obj (𝟙_ (Sheaf Z.smallEtaleTopology A))) ⟨t₀, ht₀⟩) := by
        refine ⟨⟨Pi.lift fun t ↦ eqToHom (by rw [Subsingleton.elim t ⟨t₀, ht₀⟩]), ?_, ?_⟩⟩
        · apply Pi.hom_ext; intro t
          rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
          have ht : t = ⟨t₀, ht₀⟩ := Subsingleton.elim _ _
          subst ht; simp
        · simp
      have hIso_rhs : IsIso ((pointSmallEtale s).sheafFiber.map εΔ ≫
          Etale.stalkRestrict A Δ s ⟨t₀, ht₀⟩ (𝟙_ (Sheaf Z.smallEtaleTopology A))) :=
        isIso_stalk_ε_comp_stalkRestrict (Λ := Λ) Δ s ⟨t₀, ht₀⟩
      have hIso_all : IsIso ((pointSmallEtale s).sheafFiber.map εΔ ≫
          ((Etale.stalkIsoPi A Δ s (𝟙_ (Sheaf Z.smallEtaleTopology A))).hom ≫
            Pi.π (fun t : Scheme.Hom.GeometricFiber Δ s ↦
              (pointSmallEtale t.1).sheafFiber.obj (𝟙_ (Sheaf Z.smallEtaleTopology A))) ⟨t₀, ht₀⟩)) := by
        rwa [hcomp]
      exact IsIso.of_isIso_comp_right ((pointSmallEtale s).sheafFiber.map εΔ)
        ((Etale.stalkIsoPi A Δ s (𝟙_ (Sheaf Z.smallEtaleTopology A))).hom ≫
          Pi.π (fun t : Scheme.Hom.GeometricFiber Δ s ↦
            (pointSmallEtale t.1).sheafFiber.obj (𝟙_ (Sheaf Z.smallEtaleTopology A))) ⟨t₀, ht₀⟩)
    have hIso_Fε : IsIso (F.map εΔ) := by
      have e_iso := (pointSmallEtale s).uliftSheafFiberIso.{u + 1} A
      have hnat : F.map εΔ ≫ (e_iso.app _).hom = (e_iso.app _).hom ≫ (pointSmallEtale s).sheafFiber.map εΔ :=
        e_iso.hom.naturality εΔ
      have : IsIso (F.map εΔ ≫ (e_iso.app _).hom) := by
        rw [hnat]; infer_instance
      exact IsIso.of_isIso_comp_right (F.map εΔ) (e_iso.app _).hom
    have hZero_tgt : IsZero (F.obj (kernel εΔ)) := by
      have : Mono (F.map εΔ) := inferInstance
      have hZeroK : IsZero (kernel (F.map εΔ)) :=
        (IsZero.iff_id_eq_zero _).mpr (by
          rw [← cancel_mono (kernel.ι (F.map εΔ)), Category.id_comp, Limits.zero_comp,
            ← cancel_mono (F.map εΔ), kernel.condition, Limits.zero_comp])
      exact hZeroK.of_iso (PreservesKernel.iso F εΔ)
    exact ⟨⟨hZero_tgt.to_ _, hZero_src.eq_of_src _ _, hZero_tgt.eq_of_src _ _⟩⟩








def orderedD1ToOpen {Y Z P U : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) (π₁ π₂ : P ⟶ Z) (Δ : Z ⟶ P) [IsFinite Δ]
    (j : U ⟶ P) [IsOpenImmersion j]
    (h₁ : π₁ ≫ p = q) (h₂ : π₂ ≫ p = q)
    (hΔ₁ : Δ ≫ π₁ = 𝟙 Z) (hΔ₂ : Δ ≫ π₂ = 𝟙 Z)
    (hdisj : Disjoint (Set.range j.base) (Set.range Δ.base))
    (hLift : ∀ x : P, (P.algClosurePoint x).base (IsLocalRing.closedPoint _) ∉ Set.range j.base →
      ∃ t : Spec (.of (AlgebraicClosure (P.residueField x))) ⟶ Z, t ≫ Δ = P.algClosurePoint x)
    (h2 : (2 : Λ) = 0) :
    (p)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _) ⟶
      (q)_*[ModuleCat.{u + 1} Λ].obj
        ((j)_!open[ModuleCat.{u + 1} Λ].obj ((j)^*[ModuleCat.{u + 1} Λ].obj (𝟙_ _))) := by
  let A := ModuleCat.{u + 1} Λ
  have : PreservesLimits (q)_*[A] := (Etale.upperStarLowerStarAdjunction A q).rightAdjoint_preservesLimits
  let eK := IsLimit.conePointUniqueUpToIso
    (isLimit_kernelFork_openImmersionCounit (Λ := Λ) j Δ π₁ hΔ₁ hdisj hLift)
    (limit.isLimit (parallelPair (Functor.LaxMonoidal.ε (Δ)_*[A]) 0))
  have hΔq : Δ ≫ q = p := by rw [← h₁, ← Category.assoc, hΔ₁, Category.id_comp]
  have hcomp0 : orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂ ≫
      (q)_*[A].map (Functor.LaxMonoidal.ε (Δ)_*[A]) = 0 := by
    have hdiag := orderedD1_comp_diagonal_eq_zero (Λ := Λ) p q π₁ π₂ Δ h₁ h₂ hΔ₁ hΔ₂ h2
    dsimp [lowerStarConstantSheafPullback] at hdiag
    have : IsIso ((Etale.lowerStarComp A Δ q p hΔq.symm).hom.app (𝟙_ _)) := inferInstance
    rw [← cancel_mono ((Etale.lowerStarComp A Δ q p hΔq.symm).hom.app (𝟙_ _)),
      Category.assoc, Limits.zero_comp]
    exact hdiag
  exact kernel.lift ((q)_*[A].map (Functor.LaxMonoidal.ε (Δ)_*[A]))
      (orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂) hcomp0 ≫
    (PreservesKernel.iso (q)_*[A] (Functor.LaxMonoidal.ε (Δ)_*[A])).inv ≫
    (q)_*[A].map eK.inv


@[simp]
lemma orderedD1ToOpen_comp_counit {Y Z P U : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) (π₁ π₂ : P ⟶ Z) (Δ : Z ⟶ P) [IsFinite Δ]
    (j : U ⟶ P) [IsOpenImmersion j]
    (h₁ : π₁ ≫ p = q) (h₂ : π₂ ≫ p = q)
    (hΔ₁ : Δ ≫ π₁ = 𝟙 Z) (hΔ₂ : Δ ≫ π₂ = 𝟙 Z)
    (hdisj : Disjoint (Set.range j.base) (Set.range Δ.base))
    (hLift : ∀ x : P, (P.algClosurePoint x).base (IsLocalRing.closedPoint _) ∉ Set.range j.base →
      ∃ t : Spec (.of (AlgebraicClosure (P.residueField x))) ⟶ Z, t ≫ Δ = P.algClosurePoint x)
    (h2 : (2 : Λ) = 0) :
    orderedD1ToOpen (Λ := Λ) p q π₁ π₂ Δ j h₁ h₂ hΔ₁ hΔ₂ hdisj hLift h2 ≫
      (q)_*[ModuleCat.{u + 1} Λ].map
        ((Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
          (𝟙_ _)) =
      orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂ := by
  let A := ModuleCat.{u + 1} Λ
  have : PreservesLimits (q)_*[A] := (Etale.upperStarLowerStarAdjunction A q).rightAdjoint_preservesLimits
  dsimp [orderedD1ToOpen]
  let eK := IsLimit.conePointUniqueUpToIso
    (isLimit_kernelFork_openImmersionCounit (Λ := Λ) j Δ π₁ hΔ₁ hdisj hLift)
    (limit.isLimit (parallelPair (Functor.LaxMonoidal.ε (Δ)_*[A]) 0))
  have heK : eK.inv ≫
      (Etale.openImmersionLowerShriekUpperStarAdjunction A j).counit.app (𝟙_ _) =
      kernel.ι (Functor.LaxMonoidal.ε (Δ)_*[A]) := by
    have h := IsLimit.conePointUniqueUpToIso_inv_comp
      (isLimit_kernelFork_openImmersionCounit (Λ := Λ) j Δ π₁ hΔ₁ hdisj hLift)
      (limit.isLimit (parallelPair (Functor.LaxMonoidal.ε (Δ)_*[A]) 0))
      WalkingParallelPair.zero
    simpa [eK] using h
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, heK,
    ← preservesKernel_iso_hom_comp_ι (q)_*[A] (Functor.LaxMonoidal.ε (Δ)_*[A]),
    Iso.inv_hom_id_assoc, kernel.lift_ι]






lemma ε_comp_sub_involution_eq_zero {U I : Scheme.{u}}
    (ϖ : U ⟶ I) (σ : U ⟶ U) (hσ : σ ≫ ϖ = ϖ) :
    Functor.LaxMonoidal.ε (ϖ)_*[ModuleCat.{u + 1} Λ] ≫
      (𝟙 ((ϖ)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _)) -
        Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ) = 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
  rw [Etale.lowerStarConstantSheafEndOfOver_eq]
  exact Etale.ε_lowerStar_comp (Λ := Λ) σ ϖ ϖ hσ.symm






def isLimit_kernelFork_S2Invariants {U I : Scheme.{u}}
    (ϖ : U ⟶ I) [IsFinite ϖ] (σ : U ⟶ U) [IsFinite σ] (hσ : σ ≫ ϖ = ϖ)
    (hNonempty : ∀ x : I, Nonempty (Scheme.Hom.GeometricFiber ϖ (I.algClosurePoint x)))
    (hTrans : ∀ (x : I) (u₁ u₂ : Scheme.Hom.GeometricFiber ϖ (I.algClosurePoint x)),
      u₂ = u₁ ∨ u₂.1 = u₁.1 ≫ σ) :
    IsLimit (KernelFork.ofι
      (Functor.LaxMonoidal.ε (ϖ)_*[ModuleCat.{u + 1} Λ])
      (ε_comp_sub_involution_eq_zero (Λ := Λ) ϖ σ hσ)) := by
  let A := ModuleCat.{u + 1} Λ
  let εϖ := Functor.LaxMonoidal.ε (ϖ)_*[A]
  let diffσ := 𝟙 ((ϖ)_*[A].obj (𝟙_ _)) - Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ
  let h0 := ε_comp_sub_involution_eq_zero (Λ := Λ) ϖ σ hσ
  refine isLimit_kernelFork_of_isIso_uliftSheafFiber_lift εϖ diffσ h0 fun x ↦ ?_
  let y := I.algClosurePoint x
  let F := ((pointSmallEtale y).ulift.{u + 1}).sheafFiber (A := A)
  have : PreservesFiniteLimits F := inferInstance
  have e_iso := ((pointSmallEtale y).uliftSheafFiberIso.{u + 1} A)
  obtain ⟨u₀⟩ := hNonempty x
  let θ₀ : (pointSmallEtale y).sheafFiber.obj (𝟙_ _) ⟶ (pointSmallEtale u₀.1).sheafFiber.obj (𝟙_ _) :=
    (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u₀ (𝟙_ _)
  have : IsIso θ₀ := isIso_stalk_ε_comp_stalkRestrict ϖ y u₀
  let proj : F.obj (kernel diffσ) ⟶ F.obj (𝟙_ _) :=
    F.map (kernel.ι diffσ) ≫ (e_iso.app _).hom ≫
      Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) ≫ inv θ₀ ≫ (e_iso.app _).inv
  change IsIso (F.map (kernel.lift diffσ εϖ h0))
  refine ⟨⟨proj, ?_, ?_⟩⟩
  · dsimp [proj]
    rw [← Category.assoc, ← F.map_comp, kernel.lift_ι,
      e_iso.hom.naturality_assoc εϖ]
    have hθ₀ : (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) = θ₀ := rfl
    rw [← Category.assoc ((pointSmallEtale y).sheafFiber.map εϖ), hθ₀,
      IsIso.hom_inv_id_assoc, e_iso.hom_inv_id_app _]
  · have : Mono (F.map (kernel.ι diffσ)) := by
      have he : (PreservesKernel.iso F diffσ).hom ≫ kernel.ι (F.map diffσ) =
          F.map (kernel.ι diffσ) := preservesKernel_iso_hom_comp_ι F diffσ
      rw [← he]; infer_instance
    rw [← cancel_mono (F.map (kernel.ι diffσ)), Category.id_comp, Category.assoc,
      ← F.map_comp, kernel.lift_ι]
    rw [← cancel_mono ((e_iso.app ((ϖ)_*[A].obj (𝟙_ _))).hom),
      ← cancel_mono ((Etale.stalkIsoPi A ϖ y (𝟙_ _)).hom)]
    apply Pi.hom_ext
    intro u
    simp only [Category.assoc, Etale.stalkIsoPi_hom, Pi.lift_comp_π]
    rcases hTrans x u₀ u with rfl | huσ
    · dsimp [proj]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        e_iso.hom.naturality_assoc εϖ,
        ← Category.assoc (e_iso.inv.app _), e_iso.inv_hom_id_app, Category.id_comp]
      have hθ₀ : (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u (𝟙_ _) = θ₀ := rfl
      rw [hθ₀, IsIso.inv_hom_id, Category.comp_id]
    · have hdiff0 : F.map (kernel.ι diffσ) ≫ (e_iso.app _).hom ≫
          (pointSmallEtale y).sheafFiber.map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ) =
          F.map (kernel.ι diffσ) ≫ (e_iso.app _).hom := by
        have hk0 : F.map (kernel.ι diffσ) ≫ F.map diffσ = 0 := by
          rw [← F.map_comp, kernel.condition, F.map_zero]
        have hnat : F.map diffσ ≫ (e_iso.app _).hom =
            (e_iso.app _).hom ≫ (pointSmallEtale y).sheafFiber.map diffσ :=
          e_iso.hom.naturality diffσ
        have hadd : (pointSmallEtale y).sheafFiber.map diffσ =
            𝟙 _ - (pointSmallEtale y).sheafFiber.map
              (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ) := by
          let α₁ := (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft
            (𝟙 (((ϖ)_*[A].obj (𝟙_ _)).obj))
          let α₂ := (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft
            (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ).hom
          have hwhisk : (Functor.Elements.π (pointSmallEtale y).fiber).op.whiskerLeft diffσ.hom =
              α₁ - α₂ := by ext j; rfl
          have hcolim : colimMap (α₁ - α₂) = colimMap α₁ - colimMap α₂ :=
            colimit.hom_ext fun j ↦ by
              rw [Preadditive.comp_sub, ι_colimMap, ι_colimMap, ι_colimMap]
              exact Preadditive.sub_comp _ _ _
          have h1 : colimMap α₁ = 𝟙 _ := colimit.hom_ext fun j ↦ by simp [α₁]
          exact ((congrArg colimMap hwhisk).trans hcolim).trans (by rw [h1]; rfl)
        have hsub0 : F.map (kernel.ι diffσ) ≫ (e_iso.app _).hom -
            F.map (kernel.ι diffσ) ≫ (e_iso.app _).hom ≫
              (pointSmallEtale y).sheafFiber.map
                (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ) = 0 := by
          calc F.map (kernel.ι diffσ) ≫ (e_iso.app _).hom -
                F.map (kernel.ι diffσ) ≫ (e_iso.app _).hom ≫
                  (pointSmallEtale y).sheafFiber.map
                    (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ)
              = F.map (kernel.ι diffσ) ≫ (e_iso.app _).hom ≫
                  (𝟙 _ - (pointSmallEtale y).sheafFiber.map
                    (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ)) := by
                rw [Preadditive.comp_sub, Category.comp_id, Preadditive.comp_sub]
            _ = F.map (kernel.ι diffσ) ≫ (e_iso.app _).hom ≫
                  (pointSmallEtale y).sheafFiber.map diffσ := by rw [← hadd]
            _ = F.map (kernel.ι diffσ) ≫ F.map diffσ ≫ (e_iso.app _).hom := by rw [← hnat]
            _ = 0 := by rw [← Category.assoc, hk0, Limits.zero_comp]
        exact (sub_eq_zero.mp hsub0).symm
      have hEnd := Etale.sheafFiber_map_lowerStarConstantSheafEndOfOver_stalkRestrict
        (Λ := Λ) ϖ σ hσ y u₀
      have hu_eq : (⟨u₀.1 ≫ σ, by rw [Category.assoc, hσ, u₀.2]⟩ : Scheme.Hom.GeometricFiber ϖ y) = u :=
        Subtype.ext huσ.symm
      have hθ : (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) =
          (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u (𝟙_ _) ≫
            (pointSmallEtale u.1).sheafFiber.map (Functor.LaxMonoidal.ε (σ)_*[A]) ≫
              Etale.stalkRestrict A σ u.1 ⟨u₀.1, huσ.symm⟩ (𝟙_ _) := by
        have hcomp_ε := ε_comp_sub_involution_eq_zero (Λ := Λ) ϖ σ hσ
        have hε_eq : εϖ ≫ Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ = εϖ := by
          rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hcomp_ε
          exact hcomp_ε.symm
        calc (pointSmallEtale y).sheafFiber.map εϖ ≫ Etale.stalkRestrict A ϖ y u₀ (𝟙_ _)
            = (pointSmallEtale y).sheafFiber.map
                (εϖ ≫ Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ) ≫
                Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) := by rw [hε_eq]
          _ = (pointSmallEtale y).sheafFiber.map εϖ ≫
                (pointSmallEtale y).sheafFiber.map
                  (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ) ≫
                Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) := by rw [Functor.map_comp, Category.assoc]
          _ = (pointSmallEtale y).sheafFiber.map εϖ ≫
                Etale.stalkRestrict A ϖ y ⟨u₀.1 ≫ σ, by rw [Category.assoc, hσ, u₀.2]⟩ (𝟙_ _) ≫
                (pointSmallEtale (u₀.1 ≫ σ)).sheafFiber.map (Functor.LaxMonoidal.ε (σ)_*[A]) ≫
                Etale.stalkRestrict A σ (u₀.1 ≫ σ) ⟨u₀.1, rfl⟩ (𝟙_ _) := by rw [hEnd]
          _ = _ := by
              cases hu_eq
              rfl
      let τ : (pointSmallEtale u.1).sheafFiber.obj (𝟙_ _) ⟶
          (pointSmallEtale u₀.1).sheafFiber.obj (𝟙_ _) :=
        (pointSmallEtale u.1).sheafFiber.map (Functor.LaxMonoidal.ε (σ)_*[A]) ≫
          Etale.stalkRestrict A σ u.1 ⟨u₀.1, huσ.symm⟩ (𝟙_ _)
      have : IsIso τ := isIso_stalk_ε_comp_stalkRestrict σ u.1 ⟨u₀.1, huσ.symm⟩
      rw [← cancel_mono τ]
      dsimp [proj]
      simp only [Category.assoc]
      rw [e_iso.hom.naturality_assoc εϖ, e_iso.inv_hom_id_app_assoc]
      have hθ' : (pointSmallEtale y).sheafFiber.map εϖ ≫
          Etale.stalkRestrict A ϖ y u (𝟙_ _) ≫ τ = θ₀ := hθ.symm
      rw [hθ', IsIso.inv_hom_id, Category.comp_id]
      have hEnd' : (pointSmallEtale y).sheafFiber.map
          (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ hσ) ≫
          Etale.stalkRestrict A ϖ y u₀ (𝟙_ _) =
          Etale.stalkRestrict A ϖ y u (𝟙_ _) ≫ τ := by
        cases hu_eq
        exact hEnd
      rw [← hEnd']
      have hdiff0' := congrArg (· ≫ Etale.stalkRestrict A ϖ y u₀ (𝟙_ _)) hdiff0
      simpa [Category.assoc] using hdiff0'.symm







def isLimit_mapKernelFork_openImmersionLowerShriek {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j]
    {K F G : Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    (f : K ⟶ F) (g : F ⟶ G) (hfg : f ≫ g = 0)
    (hlim : IsLimit (KernelFork.ofι f hfg)) :
    IsLimit (KernelFork.ofι
      ((j)_!open[ModuleCat.{u + 1} Λ].map f)
      (by rw [← Functor.map_comp, hfg, Functor.map_zero])) := by
  let A := ModuleCat.{u + 1} Λ
  have hcomp0 : (j)_!open[A].map f ≫ (j)_!open[A].map g = 0 := by
    rw [← Functor.map_comp, hfg, Functor.map_zero]
  refine isLimit_kernelFork_of_isIso_uliftSheafFiber_lift
    ((j)_!open[A].map f) ((j)_!open[A].map g) hcomp0 fun x ↦ ?_
  let s := X.algClosurePoint x
  let S := ((pointSmallEtale s).ulift.{u + 1}).sheafFiber (A := A)
  have : PreservesFiniteLimits S := inferInstance
  by_cases hs : s.base (IsLocalRing.closedPoint _) ∈ Set.range j.base
  · let t := IsOpenImmersion.lift j s (Scheme.range_base_subset_of_closedPoint_mem s hs)
    have ht : t ≫ j = s := IsOpenImmersion.lift_fac j s _
    let T := ((pointSmallEtale t).ulift.{u + 1}).sheafFiber (A := A)
    have : PreservesFiniteLimits T := inferInstance
    let e : (j)_!open[A] ⋙ S ≅ T :=
      (Functor.isoWhiskerLeft (j)_!open[A] (eqToIso (by rw [ht]))) ≪≫
        Etale.openImmersionLowerShriekCompUliftSheafFiberIso A j t
    let eK : K ≅ kernel g := IsLimit.conePointUniqueUpToIso hlim (limit.isLimit (parallelPair g 0))
    have heK : eK.hom ≫ kernel.ι g = f := by
      simp [eK]
    have hIso_Tf : IsIso (kernel.lift (T.map g) (T.map f) (by rw [← T.map_comp, hfg, T.map_zero])) := by
      have heq : kernel.lift (T.map g) (T.map f) (by rw [← T.map_comp, hfg, T.map_zero]) =
          T.map eK.hom ≫ (PreservesKernel.iso T g).hom := by
        apply equalizer.hom_ext
        rw [kernel.lift_ι, Category.assoc, preservesKernel_iso_hom_comp_ι, ← T.map_comp, heK]
      rw [heq]; infer_instance
    let liftS := kernel.lift (S.map ((j)_!open[A].map g)) (S.map ((j)_!open[A].map f))
      (by rw [← S.map_comp, hcomp0, S.map_zero])
    have hIso_liftS : IsIso liftS := by
      have hcomm : liftS ≫ kernel.map (S.map ((j)_!open[A].map g)) (T.map g)
          (e.app F).hom (e.app G).hom (e.hom.naturality g) =
          (e.app K).hom ≫ kernel.lift (T.map g) (T.map f)
            (by rw [← T.map_comp, hfg, T.map_zero]) := by
        apply equalizer.hom_ext
        simp only [liftS, Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
        exact e.hom.naturality f
      have : IsIso (kernel.map (S.map ((j)_!open[A].map g)) (T.map g)
          (e.app F).hom (e.app G).hom (e.hom.naturality g)) := by
        refine ⟨⟨kernel.map (T.map g) (S.map ((j)_!open[A].map g))
            (e.app F).inv (e.app G).inv (e.inv.naturality g), ?_, ?_⟩⟩ <;>
          (apply equalizer.hom_ext; simp)
      have : IsIso (liftS ≫ kernel.map (S.map ((j)_!open[A].map g)) (T.map g)
          (e.app F).hom (e.app G).hom (e.hom.naturality g)) := by
        rw [hcomm]; infer_instance
      exact IsIso.of_isIso_comp_right liftS (kernel.map (S.map ((j)_!open[A].map g)) (T.map g) (e.app F).hom (e.app G).hom (e.hom.naturality g))
    have hcomp : S.map (kernel.lift ((j)_!open[A].map g) ((j)_!open[A].map f) hcomp0) ≫
        (PreservesKernel.iso S ((j)_!open[A].map g)).hom = liftS := by
      apply equalizer.hom_ext
      rw [Category.assoc, preservesKernel_iso_hom_comp_ι, ← S.map_comp, kernel.lift_ι,
        kernel.lift_ι]
    have : IsIso (S.map (kernel.lift ((j)_!open[A].map g) ((j)_!open[A].map f) hcomp0) ≫
        (PreservesKernel.iso S ((j)_!open[A].map g)).hom) := by
      rw [hcomp]; exact hIso_liftS
    change IsIso (S.map (kernel.lift ((j)_!open[A].map g) ((j)_!open[A].map f) hcomp0))
    exact IsIso.of_isIso_comp_right (S.map (kernel.lift ((j)_!open[A].map g) ((j)_!open[A].map f) hcomp0)) (PreservesKernel.iso S ((j)_!open[A].map g)).hom
  · have hZeroK : IsZero (S.obj ((j)_!open[A].obj K)) :=
      Etale.isZero_uliftSheafFiber_openImmersionLowerShriek_obj A j s hs K
    have hZeroF : IsZero (S.obj ((j)_!open[A].obj F)) :=
      Etale.isZero_uliftSheafFiber_openImmersionLowerShriek_obj A j s hs F
    have hZeroKer : IsZero (S.obj (kernel ((j)_!open[A].map g))) := by
      have : Mono (S.map (kernel.ι ((j)_!open[A].map g))) := by
        have he := preservesKernel_iso_hom_comp_ι S ((j)_!open[A].map g)
        rw [← he]; infer_instance
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (S.map (kernel.ι ((j)_!open[A].map g)))]
      exact hZeroF.eq_of_tgt _ _
    exact ⟨⟨hZeroKer.to_ _, hZeroK.eq_of_src _ _, hZeroKer.eq_of_src _ _⟩⟩








lemma lowerStarConstantSheafPullback_congr {Y Z P : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) {f₁ f₂ : P ⟶ Z} (hf : f₁ = f₂)
    (h₁ : f₁ ≫ p = q) (h₂ : f₂ ≫ p = q) :
    lowerStarConstantSheafPullback (Λ := Λ) p q f₁ h₁ =
      lowerStarConstantSheafPullback (Λ := Λ) p q f₂ h₂ := by
  subst hf
  rfl



lemma lowerStarConstantSheafPullback_comp {Y Z P Q : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) (r : Q ⟶ Y) (f : P ⟶ Z) (g : Q ⟶ P) (fg : Q ⟶ Z)
    (hf : f ≫ p = q) (hg : g ≫ q = r) (hfg : g ≫ f = fg) :
    lowerStarConstantSheafPullback (Λ := Λ) p q f hf ≫
      lowerStarConstantSheafPullback (Λ := Λ) q r g hg =
      lowerStarConstantSheafPullback (Λ := Λ) p r fg (by rw [← hfg, Category.assoc, hf, hg]) := by
  have hfgp : fg ≫ p = r := by rw [← hfg, Category.assoc, hf, hg]
  have hkey := congr_app (Etale.lowerStarComp_assoc' (ModuleCat Λ) g f p fg q r
    hfg.symm hf.symm hfgp.symm) (𝟙_ _)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hkey
  dsimp [lowerStarConstantSheafPullback]
  rw [Etale.ε_lowerStar_comp g f fg hfg.symm]
  simp only [Functor.map_comp, Category.assoc, hkey]
  rw [← NatTrans.naturality_assoc]
  rfl



lemma orderedD1_comp_swap {Y Z P : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) (π₁ π₂ : P ⟶ Z) (σ_P : P ⟶ P)
    (h₁ : π₁ ≫ p = q) (h₂ : π₂ ≫ p = q)
    (hσ₁ : σ_P ≫ π₁ = π₂) (hσ₂ : σ_P ≫ π₂ = π₁) :
    orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂ ≫
      Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) q σ_P
        (calc σ_P ≫ q = σ_P ≫ (π₁ ≫ p) := by rw [h₁]
          _ = (σ_P ≫ π₁) ≫ p := by rw [Category.assoc]
          _ = q := by rw [hσ₁, h₂]) =
      orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂ := by
  have hσq : σ_P ≫ q = q := calc
    σ_P ≫ q = σ_P ≫ (π₁ ≫ p) := by rw [h₁]
    _ = (σ_P ≫ π₁) ≫ p := by rw [Category.assoc]
    _ = q := by rw [hσ₁, h₂]
  have hEnd : Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) q σ_P hσq =
      lowerStarConstantSheafPullback (Λ := Λ) q q σ_P hσq := by
    rw [Etale.lowerStarConstantSheafEndOfOver_eq]
    rfl
  dsimp [orderedD1]
  rw [hEnd, Preadditive.add_comp,
    lowerStarConstantSheafPullback_comp p q q π₁ σ_P π₂ h₁ hσq hσ₁,
    lowerStarConstantSheafPullback_comp p q q π₂ σ_P π₁ h₂ hσq hσ₂,
    (add_comm)]



private lemma upperStarLowerStar_unit_comp_εIso_inv {X Y : Scheme.{u}} (g : X ⟶ Y) :
    let A := ModuleCat.{u + 1} Λ
    (Etale.upperStarLowerStarAdjunction A g).unit.app (𝟙_ _) ≫
      (g)_*[A].map (Functor.Monoidal.εIso (g)^*[A]).inv =
    Functor.LaxMonoidal.ε (g)_*[A] := by
  intro A
  exact (Etale.upperStarLowerStarAdjunction A g).unit_app_unit_comp_map_η






lemma baseChangeMap_comm_endOfOver {U P I₂ P_bar : Scheme.{u}}
    {j_U : U ⟶ P} {ϖ : U ⟶ I₂} {ϖ_bar : P ⟶ P_bar} {j_I : I₂ ⟶ P_bar}
    (sq : CommSq j_U ϖ ϖ_bar j_I)
    (σ_U : U ⟶ U) (hσ_U : σ_U ≫ ϖ = ϖ)
    (σ_P : P ⟶ P) (hσ_P : σ_P ≫ ϖ_bar = ϖ_bar)
    (hσj : σ_U ≫ j_U = j_U ≫ σ_P) :
    let A := ModuleCat.{u + 1} Λ
    let e_jU := (Functor.Monoidal.εIso (j_U)^*[A])
    (Etale.baseChangeMap A sq).app (𝟙_ _) ≫
      (ϖ)_*[A].map e_jU.inv ≫
      Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ_U hσ_U =
    (j_I)^*[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ_bar σ_P hσ_P) ≫
      (Etale.baseChangeMap A sq).app (𝟙_ _) ≫
      (ϖ)_*[A].map e_jU.inv := by
  intro A e_jU
  let adj := Etale.upperStarLowerStarAdjunction A j_I
  apply (adj.homEquiv _ _).injective
  have hBC_tr :
      adj.homEquiv _ _ ((Etale.baseChangeMap A sq).app (𝟙_ _) ≫ (ϖ)_*[A].map e_jU.inv) =
      lowerStarConstantSheafPullback (Λ := Λ) ϖ_bar (j_U ≫ ϖ_bar) j_U rfl ≫
        (Etale.lowerStarComp A ϖ j_I (j_U ≫ ϖ_bar) sq.w).inv.app (𝟙_ _) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      Etale.baseChangeMap_app_eq A sq (𝟙_ _)]
    simp only [Functor.map_comp, Category.assoc]
    have hnat_u1 := adj.unit.naturality ((ϖ_bar)_*[A].map ((Etale.upperStarLowerStarAdjunction A j_U).unit.app (𝟙_ _)))
    have hnat_u2 := adj.unit.naturality ((Etale.lowerStarComp A j_U ϖ_bar).hom.app ((j_U)^*[A].obj (𝟙_ _)))
    have hnat_u3 := adj.unit.naturality ((Etale.lowerStarComp A ϖ j_I (j_U ≫ ϖ_bar) sq.w).inv.app ((j_U)^*[A].obj (𝟙_ _)))
    dsimp [Functor.comp_map] at hnat_u1 hnat_u2 hnat_u3
    rw [← Category.assoc (adj.unit.app _), ← hnat_u1, Category.assoc,
      ← Category.assoc (adj.unit.app _), ← hnat_u2, Category.assoc,
      ← Category.assoc (adj.unit.app _), ← hnat_u3, Category.assoc,
      ← Category.assoc (adj.unit.app _), adj.right_triangle_components]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [Category.id_comp]
    have hnat1 := (Etale.lowerStarComp A ϖ j_I (j_U ≫ ϖ_bar) sq.w).inv.naturality e_jU.inv
    have hnat2 := (Etale.lowerStarComp A j_U ϖ_bar).hom.naturality e_jU.inv
    dsimp [Functor.comp_map] at hnat1 hnat2
    rw [← hnat1, ← Category.assoc ((Etale.lowerStarComp A j_U ϖ_bar).hom.app _), ← hnat2,
      ← Category.assoc ((ϖ_bar)_*[A].map _), ← Category.assoc ((ϖ_bar)_*[A].map _), ← Functor.map_comp,
      upperStarLowerStar_unit_comp_εIso_inv (Λ := Λ) j_U]
    rfl
  have h1 : σ_U ≫ (j_U ≫ ϖ_bar) = j_U ≫ ϖ_bar := by
    rw [sq.w, ← Category.assoc, hσ_U]
  have hLHS :
      adj.homEquiv _ _ ((Etale.baseChangeMap A sq).app (𝟙_ _) ≫
        (ϖ)_*[A].map e_jU.inv ≫
        Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ_U hσ_U) =
      lowerStarConstantSheafPullback (Λ := Λ) ϖ_bar (j_U ≫ ϖ_bar) (σ_U ≫ j_U)
          (by rw [Category.assoc, h1]) ≫
        (Etale.lowerStarComp A ϖ j_I (j_U ≫ ϖ_bar) sq.w).inv.app (𝟙_ _) := by
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right, hBC_tr, Category.assoc]
    have hcomp_eq : (Etale.lowerStarComp A ϖ j_I (j_U ≫ ϖ_bar) sq.w).inv.app (𝟙_ _) ≫
        (j_I)_*[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ_U hσ_U) =
        lowerStarConstantSheafPullback (Λ := Λ) (j_U ≫ ϖ_bar) (j_U ≫ ϖ_bar) σ_U h1 ≫
        (Etale.lowerStarComp A ϖ j_I (j_U ≫ ϖ_bar) sq.w).inv.app (𝟙_ _) := by
      rw [Etale.lowerStarConstantSheafEndOfOver_eq]
      change ((Etale.lowerStarComp A ϖ j_I (j_U ≫ ϖ_bar) sq.w).app (𝟙_ _)).inv ≫ _ =
        _ ≫ ((Etale.lowerStarComp A ϖ j_I (j_U ≫ ϖ_bar) sq.w).app (𝟙_ _)).inv
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      have key := congr_app (Etale.lowerStarComp_assoc' A σ_U ϖ j_I ϖ (j_U ≫ ϖ_bar) (j_U ≫ ϖ_bar)
        hσ_U.symm sq.w sq.w) (𝟙_ _)
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at key
      dsimp [lowerStarConstantSheafPullback]
      rw [Functor.map_comp, Category.assoc, key]
      rw [← (Etale.lowerStarComp A ϖ j_I (j_U ≫ ϖ_bar) sq.w).hom.naturality_assoc]
      rfl
    rw [hcomp_eq, ← Category.assoc,
      lowerStarConstantSheafPullback_comp ϖ_bar (j_U ≫ ϖ_bar) (j_U ≫ ϖ_bar) j_U σ_U (σ_U ≫ j_U)
        rfl h1 rfl]
  have hRHS :
      adj.homEquiv _ _ ((j_I)^*[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ_bar σ_P hσ_P) ≫
        (Etale.baseChangeMap A sq).app (𝟙_ _) ≫
        (ϖ)_*[A].map e_jU.inv) =
      lowerStarConstantSheafPullback (Λ := Λ) ϖ_bar (j_U ≫ ϖ_bar) (j_U ≫ σ_P)
          (by rw [Category.assoc, hσ_P]) ≫
        (Etale.lowerStarComp A ϖ j_I (j_U ≫ ϖ_bar) sq.w).inv.app (𝟙_ _) := by
    rw [Adjunction.homEquiv_naturality_left, hBC_tr, ← Category.assoc]
    have hEndP : Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ_bar σ_P hσ_P =
        lowerStarConstantSheafPullback (Λ := Λ) ϖ_bar ϖ_bar σ_P hσ_P := by
      rw [Etale.lowerStarConstantSheafEndOfOver_eq]; rfl
    rw [hEndP, lowerStarConstantSheafPullback_comp ϖ_bar ϖ_bar (j_U ≫ ϖ_bar) σ_P j_U (j_U ≫ σ_P)
      hσ_P rfl rfl]
  rw [hLHS, hRHS]
  congr 1
  exact lowerStarConstantSheafPullback_congr ϖ_bar (j_U ≫ ϖ_bar) hσj _ _




lemma finiteOpenComparison_comp_counit_comm_endOfOver {U P I₂ P_bar : Scheme.{u}}
    {j_U : U ⟶ P} {ϖ : U ⟶ I₂} {ϖ_bar : P ⟶ P_bar} {j_I : I₂ ⟶ P_bar}
    [IsOpenImmersion j_U] [IsOpenImmersion j_I] [IsFinite ϖ] [IsFinite ϖ_bar]
    (sq : IsPullback j_U ϖ ϖ_bar j_I)
    (σ_U : U ⟶ U) (hσ_U : σ_U ≫ ϖ = ϖ)
    (σ_P : P ⟶ P) (hσ_P : σ_P ≫ ϖ_bar = ϖ_bar)
    (hσj : σ_U ≫ j_U = j_U ≫ σ_P) :
    let A := ModuleCat.{u + 1} Λ
    let e_jU := (Functor.Monoidal.εIso (j_U)^*[A])
    let ψ : (j_I)_!open[A].obj ((ϖ)_*[A].obj (𝟙_ _)) ⟶ (ϖ_bar)_*[A].obj (𝟙_ _) :=
      (Etale.finiteOpenComparison A sq).app (𝟙_ _) ≫
        (ϖ_bar)_*[A].map ((j_U)_!open[A].map e_jU.hom ≫
          (Etale.openImmersionLowerShriekUpperStarAdjunction A j_U).counit.app (𝟙_ _))
    (j_I)_!open[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ_U hσ_U) ≫ ψ =
      ψ ≫ Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ_bar σ_P hσ_P := by
  intro A e_jU ψ
  have := Etale.isIso_baseChangeMap_of_isFinite A sq
  let adjI := Etale.openImmersionLowerShriekUpperStarAdjunction A j_I
  let adjU := Etale.openImmersionLowerShriekUpperStarAdjunction A j_U
  apply (adjI.homEquiv _ _).injective
  have hψ_tr : adjI.homEquiv _ _ ψ =
      (ϖ)_*[A].map e_jU.hom ≫ inv ((Etale.baseChangeMap A sq.toCommSq).app (𝟙_ _)) := by
    dsimp [ψ]
    have hcomp_tr : adjI.homEquiv _ _ ((Etale.finiteOpenComparison A sq).app (𝟙_ _)) =
        (Etale.finiteOpenComparisonAux A sq).app (𝟙_ _) := by
      rw [Adjunction.homEquiv_unit]
      dsimp [Etale.finiteOpenComparison]
      rw [Functor.map_comp, ← Category.assoc]
      have hnu := adjI.unit.naturality ((Etale.finiteOpenComparisonAux A sq).app (𝟙_ _))
      dsimp [Functor.comp_map] at hnu
      rw [← hnu, Category.assoc, adjI.right_triangle_components, Category.comp_id]
    change adjI.homEquiv _ _ (((Etale.finiteOpenComparison A sq).app (𝟙_ _)) ≫ _) = _
    rw [Adjunction.homEquiv_naturality_right]
    rw [hcomp_tr]
    dsimp [Etale.finiteOpenComparisonAux]
    have hnat_app : (inv (Etale.baseChangeMap A sq.toCommSq)).app ((j_U)_!open[A].obj (𝟙_ _)) ≫
        (j_I)^*[A].map ((ϖ_bar)_*[A].map ((j_U)_!open[A].map e_jU.hom ≫ adjU.counit.app (𝟙_ _))) =
        (ϖ)_*[A].map ((j_U)^*[A].map ((j_U)_!open[A].map e_jU.hom ≫ adjU.counit.app (𝟙_ _))) ≫
          inv ((Etale.baseChangeMap A sq.toCommSq).app (𝟙_ _)) := by
      have h := (inv (Etale.baseChangeMap A sq.toCommSq)).naturality
        ((j_U)_!open[A].map e_jU.hom ≫ adjU.counit.app (𝟙_ _))
      dsimp at h
      have happ : (inv (Etale.baseChangeMap A sq.toCommSq)).app (𝟙_ _) =
          inv ((Etale.baseChangeMap A sq.toCommSq).app (𝟙_ _)) := by
        rw [← cancel_mono ((Etale.baseChangeMap A sq.toCommSq).app (𝟙_ _)),
          IsIso.inv_hom_id]
        exact congr_app (IsIso.inv_hom_id (Etale.baseChangeMap A sq.toCommSq)) (𝟙_ _)
      rw [← happ]
      exact h.symm
    rw [Category.assoc, hnat_app, ← Category.assoc]
    congr 1
    rw [← Functor.map_comp]
    congr 1
    rw [Functor.map_comp, ← Category.assoc]
    have hnuU := adjU.unit.naturality e_jU.hom
    dsimp [Functor.comp_map] at hnuU
    rw [← hnuU, Category.assoc, adjU.right_triangle_components, Category.comp_id]
  have hL : adjI.homEquiv _ _ ((j_I)_!open[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ_U hσ_U) ≫ ψ) =
      Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ_U hσ_U ≫ adjI.homEquiv _ _ ψ :=
    Adjunction.homEquiv_naturality_left adjI _ ψ
  have hR : adjI.homEquiv _ _ (ψ ≫ Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ_bar σ_P hσ_P) =
      adjI.homEquiv _ _ ψ ≫ (j_I)^*[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ_bar σ_P hσ_P) :=
    Adjunction.homEquiv_naturality_right adjI ψ _
  rw [hL, hR, hψ_tr]
  rw [← cancel_mono ((Etale.baseChangeMap A sq.toCommSq).app (𝟙_ _)),
    Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← cancel_epi ((Etale.baseChangeMap A sq.toCommSq).app (𝟙_ _) ≫ (ϖ)_*[A].map e_jU.inv)]
  have hcancel : ((Etale.baseChangeMap A sq.toCommSq).app (𝟙_ _) ≫ (ϖ)_*[A].map e_jU.inv) ≫
      (ϖ)_*[A].map e_jU.hom ≫ inv ((Etale.baseChangeMap A sq.toCommSq).app (𝟙_ _)) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc ((ϖ)_*[A].map e_jU.inv), ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, IsIso.hom_inv_id]
  rw [← Category.assoc, ← Category.assoc, hcancel, Category.id_comp]
  have hcomm : (Etale.baseChangeMap A sq.toCommSq).app (𝟙_ _) ≫
      (ϖ)_*[A].map e_jU.inv ≫ Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ_U hσ_U =
      (j_I)^*[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ_bar σ_P hσ_P) ≫
        (Etale.baseChangeMap A sq.toCommSq).app (𝟙_ _) ≫ (ϖ)_*[A].map e_jU.inv :=
    baseChangeMap_comm_endOfOver (Λ := Λ) sq.toCommSq σ_U hσ_U σ_P hσ_P hσj
  have hcomm' := congrArg (· ≫ (ϖ)_*[A].map e_jU.hom) hcomm
  simp only [Category.assoc] at hcomm' ⊢
  rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id] at hcomm'
  dsimp only [Functor.comp_obj] at hcomm'
  rw [Category.comp_id] at hcomm'
  exact hcomm'






def unorderedD1 {Y Z P U I₂ P_bar : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) (π₁ π₂ : P ⟶ Z) (Δ : Z ⟶ P) [IsFinite Δ]
    (j_U : U ⟶ P) [IsOpenImmersion j_U]
    (ϖ : U ⟶ I₂) [IsFinite ϖ] (ϖ_bar : P ⟶ P_bar) [IsFinite ϖ_bar]
    (j_I : I₂ ⟶ P_bar) [IsOpenImmersion j_I] (q_bar : P_bar ⟶ Y)
    (sq : IsPullback j_U ϖ ϖ_bar j_I) (hϖq : ϖ_bar ≫ q_bar = q)
    (σ_U : U ⟶ U) [IsFinite σ_U] (hσ_U : σ_U ≫ ϖ = ϖ)
    (σ_P : P ⟶ P) (hσ_P : σ_P ≫ ϖ_bar = ϖ_bar) (hσj : σ_U ≫ j_U = j_U ≫ σ_P)
    (h₁ : π₁ ≫ p = q) (h₂ : π₂ ≫ p = q)
    (hσ₁ : σ_P ≫ π₁ = π₂) (hσ₂ : σ_P ≫ π₂ = π₁)
    (hΔ₁ : Δ ≫ π₁ = 𝟙 Z) (hΔ₂ : Δ ≫ π₂ = 𝟙 Z)
    (hdisj : Disjoint (Set.range j_U.base) (Set.range Δ.base))
    (hLift : ∀ x : P, (P.algClosurePoint x).base (IsLocalRing.closedPoint _) ∉ Set.range j_U.base →
      ∃ t : Spec (.of (AlgebraicClosure (P.residueField x))) ⟶ Z, t ≫ Δ = P.algClosurePoint x)
    (hNonempty : ∀ x : I₂, Nonempty (Scheme.Hom.GeometricFiber ϖ (I₂.algClosurePoint x)))
    (hTrans : ∀ (x : I₂) (u₁ u₂ : Scheme.Hom.GeometricFiber ϖ (I₂.algClosurePoint x)),
      u₂ = u₁ ∨ u₂.1 = u₁.1 ≫ σ_U)
    (h2 : (2 : Λ) = 0) :
    (p)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _) ⟶
      (q_bar)_*[ModuleCat.{u + 1} Λ].obj ((j_I)_!open[ModuleCat.{u + 1} Λ].obj (𝟙_ _)) := by
  let A := ModuleCat.{u + 1} Λ
  have : PreservesLimits (q_bar)_*[A] := (Etale.upperStarLowerStarAdjunction A q_bar).rightAdjoint_preservesLimits
  have : PreservesLimits (q)_*[A] := (Etale.upperStarLowerStarAdjunction A q).rightAdjoint_preservesLimits
  have := Etale.isIso_finiteOpenComparison_app A sq (𝟙_ _)
  let e_jU := (Functor.Monoidal.εIso (j_U)^*[A])
  let e_comp : (q_bar)_*[A].obj ((j_I)_!open[A].obj ((ϖ)_*[A].obj (𝟙_ _))) ≅
      (q)_*[A].obj ((j_U)_!open[A].obj ((j_U)^*[A].obj (𝟙_ _))) :=
    (q_bar)_*[A].mapIso (asIso ((Etale.finiteOpenComparison A sq).app (𝟙_ _))) ≪≫
      (Etale.lowerStarComp A ϖ_bar q_bar q hϖq.symm).app ((j_U)_!open[A].obj (𝟙_ _)) ≪≫
      (q)_*[A].mapIso ((j_U)_!open[A].mapIso e_jU)
  let diffσ := 𝟙 ((ϖ)_*[A].obj (𝟙_ _)) - Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ_U hσ_U
  let hlimI : IsLimit (KernelFork.ofι
      ((j_I)_!open[A].map (Functor.LaxMonoidal.ε (ϖ)_*[A]))
      (by rw [← Functor.map_comp, ε_comp_sub_involution_eq_zero (Λ := Λ) ϖ σ_U hσ_U, Functor.map_zero])) :=
    isLimit_mapKernelFork_openImmersionLowerShriek (Λ := Λ) j_I _ _ _
      (isLimit_kernelFork_S2Invariants (Λ := Λ) ϖ σ_U hσ_U hNonempty hTrans)
  let eDesc : (q_bar)_*[A].obj ((j_I)_!open[A].obj (𝟙_ _)) ≅
      kernel ((q_bar)_*[A].map ((j_I)_!open[A].map diffσ)) :=
    (q_bar)_*[A].mapIso (IsLimit.conePointUniqueUpToIso hlimI
        (limit.isLimit (parallelPair ((j_I)_!open[A].map diffσ) 0))) ≪≫
      PreservesKernel.iso (q_bar)_*[A] ((j_I)_!open[A].map diffσ)
  have hkill : orderedD1ToOpen (Λ := Λ) p q π₁ π₂ Δ j_U h₁ h₂ hΔ₁ hΔ₂ hdisj hLift h2 ≫
      e_comp.inv ≫ (q_bar)_*[A].map ((j_I)_!open[A].map diffσ) = 0 := by
    have hMono_counit : Mono ((q)_*[A].map
        ((Etale.openImmersionLowerShriekUpperStarAdjunction A j_U).counit.app (𝟙_ _))) := by
      let eK := IsLimit.conePointUniqueUpToIso
        (isLimit_kernelFork_openImmersionCounit (Λ := Λ) j_U Δ π₁ hΔ₁ hdisj hLift)
        (limit.isLimit (parallelPair (Functor.LaxMonoidal.ε (Δ)_*[A]) 0))
      have hfac : (Etale.openImmersionLowerShriekUpperStarAdjunction A j_U).counit.app (𝟙_ _) =
          eK.hom ≫ kernel.ι (Functor.LaxMonoidal.ε (Δ)_*[A]) := by
        have h := IsLimit.conePointUniqueUpToIso_hom_comp
          (isLimit_kernelFork_openImmersionCounit (Λ := Λ) j_U Δ π₁ hΔ₁ hdisj hLift)
          (limit.isLimit (parallelPair (Functor.LaxMonoidal.ε (Δ)_*[A]) 0))
          WalkingParallelPair.zero
        simpa [eK] using h.symm
      rw [hfac, Functor.map_comp, ← preservesKernel_iso_hom_comp_ι (q)_*[A]]
      infer_instance
    rw [← cancel_mono (e_comp.hom ≫ (q)_*[A].map
        ((Etale.openImmersionLowerShriekUpperStarAdjunction A j_U).counit.app (𝟙_ _))),
      Limits.zero_comp]
    have hσq : σ_P ≫ q = q := by rw [← hϖq, ← Category.assoc, hσ_P]
    have hcompat : (q_bar)_*[A].map ((j_I)_!open[A].map
          (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ_U hσ_U)) ≫
        e_comp.hom ≫
        (q)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A j_U).counit.app (𝟙_ _)) =
        e_comp.hom ≫
        (q)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A j_U).counit.app (𝟙_ _)) ≫
        Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) q σ_P hσq := by
      have hbase := congrArg ((q_bar)_*[A].map)
        (finiteOpenComparison_comp_counit_comm_endOfOver (Λ := Λ) sq σ_U hσ_U σ_P hσ_P hσj)
      have hstep : (q_bar)_*[A].map (Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ_bar σ_P hσ_P) ≫
          (Etale.lowerStarComp A ϖ_bar q_bar q hϖq.symm).hom.app (𝟙_ _) =
          (Etale.lowerStarComp A ϖ_bar q_bar q hϖq.symm).hom.app (𝟙_ _) ≫
            Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) q σ_P hσq := by
        rw [Etale.lowerStarConstantSheafEndOfOver_eq, Etale.lowerStarConstantSheafEndOfOver_eq]
        have key := congr_app (Etale.lowerStarComp_assoc' A σ_P ϖ_bar q_bar ϖ_bar q q
          hσ_P.symm hϖq.symm hϖq.symm) (𝟙_ _)
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at key
        rw [Functor.map_comp, Category.assoc, key]
        rw [← (Etale.lowerStarComp A ϖ_bar q_bar q hϖq.symm).hom.naturality_assoc]
        rfl
      have hcomp_counit : e_comp.hom ≫
          (q)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A j_U).counit.app (𝟙_ _)) =
          (q_bar)_*[A].map ((Etale.finiteOpenComparison A sq).app (𝟙_ _) ≫
            (ϖ_bar)_*[A].map ((j_U)_!open[A].map e_jU.hom ≫
              (Etale.openImmersionLowerShriekUpperStarAdjunction A j_U).counit.app (𝟙_ _))) ≫
          (Etale.lowerStarComp A ϖ_bar q_bar q hϖq.symm).hom.app (𝟙_ _) := by
        dsimp [e_comp]
        simp only [Functor.map_comp, Category.assoc]
        rw [← (Etale.lowerStarComp A ϖ_bar q_bar q hϖq.symm).hom.naturality_assoc,
          ← (Etale.lowerStarComp A ϖ_bar q_bar q hϖq.symm).hom.naturality]
        rfl
      rw [hcomp_counit, ← Category.assoc, ← Category.assoc, ← Functor.map_comp]
      rw [hbase, Functor.map_comp, Category.assoc, hstep, ← Category.assoc, ← hcomp_counit, Category.assoc]
    dsimp [diffσ]
    rw [Functor.map_sub, CategoryTheory.Functor.map_id, Functor.map_sub, CategoryTheory.Functor.map_id,
      Category.assoc, Category.assoc,
      Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Preadditive.comp_sub,
      hcompat]
    simp only [Iso.inv_hom_id_assoc]
    rw [← Category.assoc (orderedD1ToOpen _ _ _ _ _ _ _ _ _ _ _ _ _),
      orderedD1ToOpen_comp_counit,
      orderedD1_comp_swap p q π₁ π₂ σ_P h₁ h₂ hσ₁ hσ₂, sub_self]
  exact kernel.lift ((q_bar)_*[A].map ((j_I)_!open[A].map diffσ))
      (orderedD1ToOpen (Λ := Λ) p q π₁ π₂ Δ j_U h₁ h₂ hΔ₁ hΔ₂ hdisj hLift h2 ≫ e_comp.inv)
      (by simpa [Category.assoc] using hkill) ≫ eDesc.inv





theorem unorderedD1_comp_pullback_counit {Y Z P U I₂ P_bar : Scheme.{u}}
    (p : Z ⟶ Y) (q : P ⟶ Y) (π₁ π₂ : P ⟶ Z) (Δ : Z ⟶ P) [IsFinite Δ]
    (j_U : U ⟶ P) [IsOpenImmersion j_U]
    (ϖ : U ⟶ I₂) [IsFinite ϖ] (ϖ_bar : P ⟶ P_bar) [IsFinite ϖ_bar]
    (j_I : I₂ ⟶ P_bar) [IsOpenImmersion j_I] (q_bar : P_bar ⟶ Y)
    (sq : IsPullback j_U ϖ ϖ_bar j_I) (hϖq : ϖ_bar ≫ q_bar = q)
    (σ_U : U ⟶ U) [IsFinite σ_U] (hσ_U : σ_U ≫ ϖ = ϖ)
    (σ_P : P ⟶ P) (hσ_P : σ_P ≫ ϖ_bar = ϖ_bar) (hσj : σ_U ≫ j_U = j_U ≫ σ_P)
    (h₁ : π₁ ≫ p = q) (h₂ : π₂ ≫ p = q)
    (hσ₁ : σ_P ≫ π₁ = π₂) (hσ₂ : σ_P ≫ π₂ = π₁)
    (hΔ₁ : Δ ≫ π₁ = 𝟙 Z) (hΔ₂ : Δ ≫ π₂ = 𝟙 Z)
    (hdisj : Disjoint (Set.range j_U.base) (Set.range Δ.base))
    (hLift : ∀ x : P, (P.algClosurePoint x).base (IsLocalRing.closedPoint _) ∉ Set.range j_U.base →
      ∃ t : Spec (.of (AlgebraicClosure (P.residueField x))) ⟶ Z, t ≫ Δ = P.algClosurePoint x)
    (hNonempty : ∀ x : I₂, Nonempty (Scheme.Hom.GeometricFiber ϖ (I₂.algClosurePoint x)))
    (hTrans : ∀ (x : I₂) (u₁ u₂ : Scheme.Hom.GeometricFiber ϖ (I₂.algClosurePoint x)),
      u₂ = u₁ ∨ u₂.1 = u₁.1 ≫ σ_U)
    (h2 : (2 : Λ) = 0) :
    let A := ModuleCat.{u + 1} Λ
    let e_jU := (Functor.Monoidal.εIso (j_U)^*[A])
    unorderedD1 (Λ := Λ) p q π₁ π₂ Δ j_U ϖ ϖ_bar j_I q_bar sq hϖq σ_U hσ_U σ_P hσ_P hσj
        h₁ h₂ hσ₁ hσ₂ hΔ₁ hΔ₂ hdisj hLift hNonempty hTrans h2 ≫
      (q_bar)_*[A].map ((j_I)_!open[A].map (Functor.LaxMonoidal.ε (ϖ)_*[A])) ≫
      (q_bar)_*[A].map ((Etale.finiteOpenComparison A sq).app (𝟙_ _)) ≫
      (Etale.lowerStarComp A ϖ_bar q_bar q hϖq.symm).hom.app ((j_U)_!open[A].obj (𝟙_ _)) ≫
      (q)_*[A].map ((j_U)_!open[A].map e_jU.hom) ≫
      (q)_*[A].map ((Etale.openImmersionLowerShriekUpperStarAdjunction A j_U).counit.app (𝟙_ _)) =
      orderedD1 (Λ := Λ) p q π₁ π₂ h₁ h₂ := by
  intro A e_jU
  have : PreservesLimits (q_bar)_*[A] := (Etale.upperStarLowerStarAdjunction A q_bar).rightAdjoint_preservesLimits
  have := Etale.isIso_finiteOpenComparison_app A sq (𝟙_ _)
  unfold unorderedD1
  dsimp only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, asIso_inv]
  let diffσ := 𝟙 ((ϖ)_*[A].obj (𝟙_ _)) - Etale.lowerStarConstantSheafEndOfOver (Λ := Λ) ϖ σ_U hσ_U
  let hlimI : IsLimit (KernelFork.ofι
      ((j_I)_!open[A].map (Functor.LaxMonoidal.ε (ϖ)_*[A]))
      (by rw [← Functor.map_comp, ε_comp_sub_involution_eq_zero (Λ := Λ) ϖ σ_U hσ_U, Functor.map_zero])) :=
    isLimit_mapKernelFork_openImmersionLowerShriek (Λ := Λ) j_I _ _ _
      (isLimit_kernelFork_S2Invariants (Λ := Λ) ϖ σ_U hσ_U hNonempty hTrans)
  have heK : (IsLimit.conePointUniqueUpToIso hlimI
      (limit.isLimit (parallelPair ((j_I)_!open[A].map diffσ) 0))).inv ≫
      (j_I)_!open[A].map (Functor.LaxMonoidal.ε (ϖ)_*[A]) =
      kernel.ι ((j_I)_!open[A].map diffσ) := by
    simpa using IsLimit.conePointUniqueUpToIso_inv_comp hlimI
      (limit.isLimit (parallelPair ((j_I)_!open[A].map diffσ) 0)) WalkingParallelPair.zero
  rw [Category.assoc (kernel.lift _ _ _), Category.assoc ((PreservesKernel.iso (q_bar)_*[A] ((j_I)_!open[A].map diffσ)).inv),
    ← Category.assoc ((q_bar)_*[A].map _), ← Functor.map_comp, heK,
    ← preservesKernel_iso_hom_comp_ι (q_bar)_*[A],
    Category.assoc ((PreservesKernel.iso (q_bar)_*[A] ((j_I)_!open[A].map diffσ)).hom),
    Iso.inv_hom_id_assoc,
    ← Category.assoc (kernel.lift _ _ _), kernel.lift_ι]
  simp only [Category.assoc]
  rw [← Category.assoc ((q_bar)_*[A].map (inv _)), ← Functor.map_comp,
    IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc ((q)_*[A].map _), ← Functor.map_comp, ← Functor.map_comp]
  rw [← Functor.map_comp, e_jU.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    orderedD1ToOpen_comp_counit]


end


end GouGWXOnePointD1FactorAndDescent
end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraIncD1
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Polynomial MvPolynomial
open GouGWXOnePointD1Stalk GouGWXOnePointD1FactorAndDescent


namespace AstraIncD1



abbrev CoordX0 (k : Type*) [CommRing k] (L : ℕ × ℕ) := MvPolynomial ((Fin L.1 ⊕ Fin L.2)) k



abbrev AmbPoly0 (k : Type*) [CommRing k] (L : ℕ × ℕ) (j : ℕ) := MvPolynomial ((Fin L.1 ⊕ Fin L.2) ⊕ Fin j) k


noncomputable section


universe u


section RealGWXObject


variable {k : Type u} [Field k]
variable (L : ℕ × ℕ) {s : ℕ} (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)






def Wpoly0Poly (L : ℕ × ℕ) (j : ℕ) : (AmbPoly0 k L j)[X] :=
  ∑ ℓ : Fin L.1, Polynomial.monomial ℓ.1 (MvPolynomial.X (Sum.inl (Sum.inl ℓ)))



def Fpoly0Poly {L : ℕ × ℕ} {j s : ℕ} (a b : Fin s → k[X]) (i : Fin s) : (AmbPoly0 k L j)[X] :=
  (a i).map (MvPolynomial.C : k →+* AmbPoly0 k L j) * Wpoly0Poly (k := k) L j +
    (b i).map (MvPolynomial.C : k →+* AmbPoly0 k L j)


def Vpoly (L : ℕ × ℕ) (j : ℕ) : (AmbPoly0 k L j)[X] :=
  ∑ m : Fin L.2, Polynomial.monomial m.1 (MvPolynomial.X (Sum.inl (Sum.inr m)))

def Gpoly0Poly {L : ℕ × ℕ} {j s : ℕ} (a b : Fin s → k[X]) (i : Fin s) : (AmbPoly0 k L j)[X] :=
  (Fpoly0Poly (L := L) (j := j) a b i).derivative +
    (a i).map (MvPolynomial.C : k →+* AmbPoly0 k L j) * Vpoly L j


def markIdeal0Poly (j : ℕ) (ν : Fin j) : Ideal (AmbPoly0 k L j) :=
  (⨅ i : Fin s,
      Ideal.span (Set.insert
        ((Fpoly0Poly (k := k) (L := L) (j := j) a b i).eval (MvPolynomial.X (Sum.inr ν)))
        {(Gpoly0Poly (k := k) (L := L) (j := j) a b i).eval
          (MvPolynomial.X (Sum.inr ν))})) ⊓
    Ideal.span (Set.insert
      ((D.map (MvPolynomial.C : k →+* AmbPoly0 k L j)).eval (MvPolynomial.X (Sum.inr ν)))
      {(Fpoly0Poly (k := k) (L := L) (j := j) a b ⟨0, hs⟩).eval
        (MvPolynomial.X (Sum.inr ν))})



def incidencePolyIdeal0 (j : ℕ) : Ideal (AmbPoly0 k L j) :=
  ⨆ ν : Fin j, markIdeal0Poly (k := k) L a b D hs j ν



def reindexAmbPoly0 {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) :
    AmbPoly0 k L j₁ →ₐ[k] AmbPoly0 k L j₂ :=
  MvPolynomial.rename (Sum.map id f)


lemma map_Wpoly0Poly_reindex {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) :
    (Wpoly0Poly (k := k) L j₁).map (reindexAmbPoly0 (k := k) (L := L) f).toRingHom =
      Wpoly0Poly (k := k) L j₂ := by
  simp [Wpoly0Poly, reindexAmbPoly0, Polynomial.map_sum, Polynomial.map_monomial]


lemma map_Fpoly0Poly_reindex {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) (i : Fin s) :
    (Fpoly0Poly (k := k) (L := L) (j := j₁) a b i).map
        (reindexAmbPoly0 (k := k) (L := L) f).toRingHom =
      Fpoly0Poly (k := k) (L := L) (j := j₂) a b i := by
  have hC : (reindexAmbPoly0 (k := k) (L := L) f).toRingHom.comp
      (MvPolynomial.C : k →+* AmbPoly0 k L j₁) = (MvPolynomial.C : k →+* AmbPoly0 k L j₂) := by
    ext c; simp [reindexAmbPoly0]
  simp only [Fpoly0Poly, Polynomial.map_add, Polynomial.map_mul, map_Wpoly0Poly_reindex,
    Polynomial.map_map, hC]


lemma map_Gpoly0Poly_reindex {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) (i : Fin s) :
    (Gpoly0Poly (L := L) (j := j₁) a b i).map
        (reindexAmbPoly0 (k := k) (L := L) f).toRingHom =
      Gpoly0Poly (L := L) (j := j₂) a b i := by
  have hC : (reindexAmbPoly0 (k := k) (L := L) f).toRingHom.comp
      (MvPolynomial.C : k →+* AmbPoly0 k L j₁) = (MvPolynomial.C : k →+* AmbPoly0 k L j₂) := by
    ext c; simp [reindexAmbPoly0]
  unfold Gpoly0Poly
  rw [Polynomial.map_add, ← Polynomial.derivative_map, map_Fpoly0Poly_reindex,
    Polynomial.map_mul, Polynomial.map_map, hC]
  simp [Vpoly, reindexAmbPoly0, Polynomial.map_sum, Polynomial.map_monomial]


lemma map_markIdeal0Poly_reindex_le {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) (ν : Fin j₁) :
    Ideal.map (reindexAmbPoly0 (k := k) (L := L) f).toRingHom
        (markIdeal0Poly (k := k) L a b D hs j₁ ν) ≤
      markIdeal0Poly (k := k) L a b D hs j₂ (f ν) := by
  let φ := (reindexAmbPoly0 (k := k) (L := L) f).toRingHom
  have hX : φ (MvPolynomial.X (Sum.inr ν)) = MvPolynomial.X (Sum.inr (f ν)) := by
    simp [φ, reindexAmbPoly0]
  have hD : (D.map (MvPolynomial.C : k →+* AmbPoly0 k L j₁)).map φ =
      D.map (MvPolynomial.C : k →+* AmbPoly0 k L j₂) := by
    rw [Polynomial.map_map]; congr 1; ext c; simp [φ, reindexAmbPoly0]
  refine le_inf ?_ ?_
  · refine le_iInf fun i ↦ ?_
    refine le_trans (Ideal.map_mono (inf_le_left.trans (iInf_le _ i))) ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl
    · have hev : φ ((Fpoly0Poly (k := k) (L := L) (j := j₁) a b i).eval (MvPolynomial.X (Sum.inr ν))) =
          (Fpoly0Poly (k := k) (L := L) (j := j₂) a b i).eval (MvPolynomial.X (Sum.inr (f ν))) := by
        rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, map_Fpoly0Poly_reindex, hX]
      rw [hev]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · have hev : φ ((Gpoly0Poly (k := k) (L := L) (j := j₁) a b i).eval
            (MvPolynomial.X (Sum.inr ν))) =
          (Gpoly0Poly (k := k) (L := L) (j := j₂) a b i).eval
            (MvPolynomial.X (Sum.inr (f ν))) := by
        rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, map_Gpoly0Poly_reindex, hX]
      rw [hev]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · refine le_trans (Ideal.map_mono inf_le_right) ?_
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl
    · have hev : φ ((D.map (MvPolynomial.C : k →+* AmbPoly0 k L j₁)).eval
            (MvPolynomial.X (Sum.inr ν))) =
          (D.map (MvPolynomial.C : k →+* AmbPoly0 k L j₂)).eval (MvPolynomial.X (Sum.inr (f ν))) := by
        rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, hD, hX]
      rw [hev]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · have hev : φ ((Fpoly0Poly (k := k) (L := L) (j := j₁) a b ⟨0, hs⟩).eval
            (MvPolynomial.X (Sum.inr ν))) =
          (Fpoly0Poly (k := k) (L := L) (j := j₂) a b ⟨0, hs⟩).eval
            (MvPolynomial.X (Sum.inr (f ν))) := by
        rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, map_Fpoly0Poly_reindex, hX]
      rw [hev]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)


lemma map_incidencePolyIdeal0_reindex_le {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) :
    Ideal.map (reindexAmbPoly0 (k := k) (L := L) f).toRingHom
        (incidencePolyIdeal0 (k := k) L a b D hs j₁) ≤
      incidencePolyIdeal0 (k := k) L a b D hs j₂ := by
  rw [incidencePolyIdeal0, Ideal.map_iSup]
  exact iSup_le fun ν ↦ (map_markIdeal0Poly_reindex_le L a b D hs f ν).trans (le_iSup _ (f ν))






abbrev R_Z : Type u := AmbPoly0 k L 1 ⧸ incidencePolyIdeal0 (k := k) L a b D hs 1
abbrev R_P : Type u := AmbPoly0 k L 2 ⧸ incidencePolyIdeal0 (k := k) L a b D hs 2



def reindexQuotRingHom {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) :
    (AmbPoly0 k L j₁ ⧸ incidencePolyIdeal0 (k := k) L a b D hs j₁) →+*
      (AmbPoly0 k L j₂ ⧸ incidencePolyIdeal0 (k := k) L a b D hs j₂) :=
  Ideal.quotientMap _ (reindexAmbPoly0 (k := k) (L := L) f).toRingHom
    (by
      intro x hx
      exact map_incidencePolyIdeal0_reindex_le L a b D hs f (Ideal.mem_map_of_mem _ hx))


lemma reindexQuotRingHom_comp {j₁ j₂ j₃ : ℕ} (f : Fin j₁ → Fin j₂) (g : Fin j₂ → Fin j₃) :
    (reindexQuotRingHom (k := k) L a b D hs g).comp
        (reindexQuotRingHom (k := k) L a b D hs f) =
      reindexQuotRingHom (k := k) L a b D hs (g ∘ f) := by
  apply Ideal.Quotient.ringHom_ext
  ext v
  · simp [reindexQuotRingHom, reindexAmbPoly0]
  · cases v <;> simp [reindexQuotRingHom, reindexAmbPoly0]


lemma reindexQuotRingHom_id {j : ℕ} :
    reindexQuotRingHom (k := k) L a b D hs (id : Fin j → Fin j) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  ext v
  · simp [reindexQuotRingHom, reindexAmbPoly0]
  · cases v <;> simp [reindexQuotRingHom, reindexAmbPoly0]



def baseToQuot (j : ℕ) :
    CoordX0 k L →+* (AmbPoly0 k L j ⧸ incidencePolyIdeal0 (k := k) L a b D hs j) :=
  (Ideal.Quotient.mk _).comp (MvPolynomial.rename Sum.inl).toRingHom


lemma reindexQuotRingHom_comp_base {j₁ j₂ : ℕ} (f : Fin j₁ → Fin j₂) :
    (reindexQuotRingHom (k := k) L a b D hs f).comp
        (baseToQuot (k := k) L a b D hs j₁) =
      baseToQuot (k := k) L a b D hs j₂ := by
  ext v <;> simp [reindexQuotRingHom, baseToQuot, reindexAmbPoly0]






def π₁RingHom : R_Z (k := k) L a b D hs →+* R_P (k := k) L a b D hs :=
  reindexQuotRingHom L a b D hs (fun _ : Fin 1 ↦ (0 : Fin 2))


def π₂RingHom : R_Z (k := k) L a b D hs →+* R_P (k := k) L a b D hs :=
  reindexQuotRingHom L a b D hs (fun _ : Fin 1 ↦ (1 : Fin 2))


def ΔRingHom : R_P (k := k) L a b D hs →+* R_Z (k := k) L a b D hs :=
  reindexQuotRingHom L a b D hs (fun _ : Fin 2 ↦ (0 : Fin 1))


def swapFin2 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0


lemma swapFin2_comp_swapFin2 : swapFin2 ∘ swapFin2 = id := by
  funext i; fin_cases i <;> rfl


def σPRingHom : R_P (k := k) L a b D hs →+* R_P (k := k) L a b D hs :=
  reindexQuotRingHom L a b D hs swapFin2


lemma σPRingHom_comp_σPRingHom :
    (σPRingHom L a b D hs).comp (σPRingHom L a b D hs) = RingHom.id _ := by
  rw [σPRingHom, reindexQuotRingHom_comp, swapFin2_comp_swapFin2, reindexQuotRingHom_id]


lemma σPRingHom_apply_σPRingHom (r : R_P (k := k) L a b D hs) :
    σPRingHom L a b D hs (σPRingHom L a b D hs r) = r :=
  RingHom.congr_fun (σPRingHom_comp_σPRingHom L a b D hs) r


lemma ΔRingHom_comp_π₁ :
    (ΔRingHom L a b D hs).comp (π₁RingHom L a b D hs) = RingHom.id _ := by
  rw [ΔRingHom, π₁RingHom, reindexQuotRingHom_comp]
  have h : (fun _ : Fin 2 ↦ (0 : Fin 1)) ∘ (fun _ : Fin 1 ↦ (0 : Fin 2)) = id := by
    funext i; fin_cases i; rfl
  rw [h, reindexQuotRingHom_id]


lemma ΔRingHom_comp_π₂ :
    (ΔRingHom L a b D hs).comp (π₂RingHom L a b D hs) = RingHom.id _ := by
  rw [ΔRingHom, π₂RingHom, reindexQuotRingHom_comp]
  have h : (fun _ : Fin 2 ↦ (0 : Fin 1)) ∘ (fun _ : Fin 1 ↦ (1 : Fin 2)) = id := by
    funext i; fin_cases i; rfl
  rw [h, reindexQuotRingHom_id]


lemma σPRingHom_comp_π₁ :
    (σPRingHom L a b D hs).comp (π₁RingHom L a b D hs) = π₂RingHom L a b D hs := by
  rw [σPRingHom, π₁RingHom, π₂RingHom, reindexQuotRingHom_comp]; rfl


lemma σPRingHom_comp_π₂ :
    (σPRingHom L a b D hs).comp (π₂RingHom L a b D hs) = π₁RingHom L a b D hs := by
  rw [σPRingHom, π₂RingHom, π₁RingHom, reindexQuotRingHom_comp]; rfl



def x0P : R_P (k := k) L a b D hs :=
  Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (0 : Fin 2)))


def x1P : R_P (k := k) L a b D hs :=
  Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (1 : Fin 2)))


def δP : R_P (k := k) L a b D hs :=
  x0P L a b D hs - x1P L a b D hs


lemma σPRingHom_x0P : σPRingHom L a b D hs (x0P L a b D hs) = x1P L a b D hs := by
  simp [σPRingHom, x0P, x1P, reindexQuotRingHom, reindexAmbPoly0, swapFin2]


lemma σPRingHom_x1P : σPRingHom L a b D hs (x1P L a b D hs) = x0P L a b D hs := by
  simp [σPRingHom, x0P, x1P, reindexQuotRingHom, reindexAmbPoly0, swapFin2]


lemma σPRingHom_δP : σPRingHom L a b D hs (δP L a b D hs) = -(δP L a b D hs) := by
  rw [δP, map_sub, σPRingHom_x0P, σPRingHom_x1P, neg_sub]


lemma ΔRingHom_δP : ΔRingHom L a b D hs (δP L a b D hs) = 0 := by
  simp [ΔRingHom, δP, x0P, x1P, reindexQuotRingHom, reindexAmbPoly0]



def R_PbarSubring : Subring (R_P (k := k) L a b D hs) :=
  { carrier := {r | σPRingHom L a b D hs r = r}
    , mul_mem' {r₁ r₂} h₁ h₂ := by change σPRingHom L a b D hs (r₁ * r₂) = r₁ * r₂; rw [map_mul, h₁, h₂]
    , one_mem' := map_one _
    , add_mem' {r₁ r₂} h₁ h₂ := by change σPRingHom L a b D hs (r₁ + r₂) = r₁ + r₂; rw [map_add, h₁, h₂]
    , zero_mem' := map_zero _
    , neg_mem' {r} h := by change σPRingHom L a b D hs (-r) = -r; rw [map_neg, h] }


abbrev R_Pbar : Type u := R_PbarSubring (k := k) L a b D hs




def e1Pbar : R_Pbar (k := k) L a b D hs :=
  ⟨x0P L a b D hs + x1P L a b D hs, by
    change σPRingHom L a b D hs (x0P L a b D hs + x1P L a b D hs) = _
    rw [map_add, σPRingHom_x0P, σPRingHom_x1P, add_comm]⟩


def e2Pbar : R_Pbar (k := k) L a b D hs :=
  ⟨x0P L a b D hs * x1P L a b D hs, by
    change σPRingHom L a b D hs (x0P L a b D hs * x1P L a b D hs) = _
    rw [map_mul, σPRingHom_x0P, σPRingHom_x1P, mul_comm]⟩


def dPbar : R_Pbar (k := k) L a b D hs :=
  ⟨(δP L a b D hs) ^ 2, by
    change σPRingHom L a b D hs ((δP L a b D hs) ^ 2) = _
    rw [map_pow, σPRingHom_δP]; ring⟩



def ϖBarRingHom : R_Pbar (k := k) L a b D hs →+* R_P (k := k) L a b D hs :=
  (R_PbarSubring L a b D hs).subtype


def qBarRingHom : CoordX0 k L →+* R_Pbar (k := k) L a b D hs :=
  (baseToQuot L a b D hs 2).codRestrict (R_PbarSubring L a b D hs) fun f ↦ by
    change σPRingHom L a b D hs (baseToQuot L a b D hs 2 f) = baseToQuot L a b D hs 2 f
    exact RingHom.congr_fun (reindexQuotRingHom_comp_base L a b D hs swapFin2) f



lemma finite_ϖBarRingHom : (ϖBarRingHom (k := k) L a b D hs).Finite := by
  classical
  let _ : Algebra (R_Pbar (k := k) L a b D hs) (R_P (k := k) L a b D hs) :=
    (ϖBarRingHom L a b D hs).toAlgebra
  change Module.Finite (R_Pbar L a b D hs) (R_P L a b D hs)
  rw [Module.finite_def]
  refine ⟨{(1 : R_P L a b D hs), x0P L a b D hs}, ?_⟩
  rw [eq_top_iff]
  let S : Submodule (R_Pbar L a b D hs) (R_P L a b D hs) :=
    Submodule.span (R_Pbar L a b D hs) ({(1 : R_P L a b D hs), x0P L a b D hs} : Finset (R_P L a b D hs))
  have h1 : (1 : R_P L a b D hs) ∈ S := Submodule.subset_span (by simp)
  have hx0 : x0P L a b D hs ∈ S := Submodule.subset_span (by simp)
  have hx0sq : x0P L a b D hs * x0P L a b D hs ∈ S := by
    have hq : x0P L a b D hs * x0P L a b D hs =
        (e1Pbar L a b D hs) • x0P L a b D hs - (e2Pbar L a b D hs) • (1 : R_P L a b D hs) := by
      change x0P L a b D hs * x0P L a b D hs =
        (x0P L a b D hs + x1P L a b D hs) * x0P L a b D hs - (x0P L a b D hs * x1P L a b D hs) * 1
      ring
    rw [hq]
    exact S.sub_mem (S.smul_mem _ hx0) (S.smul_mem _ h1)
  have hmul : ∀ u v : R_P L a b D hs, u ∈ S → v ∈ S → u * v ∈ S := by
    intro u v hu hv
    have hmem : ∀ z ∈ S, ∃ c₁ c₂ : R_Pbar L a b D hs, z = c₁ • (1 : R_P L a b D hs) + c₂ • x0P L a b D hs := by
      intro z hz
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair] at hz
      obtain ⟨c₁, c₂, h⟩ := hz
      exact ⟨c₁, c₂, h.symm⟩
    obtain ⟨a₁, a₂, rfl⟩ := hmem u hu
    obtain ⟨b₁, b₂, rfl⟩ := hmem v hv
    have hexp : (a₁ • (1 : R_P L a b D hs) + a₂ • x0P L a b D hs) *
          (b₁ • (1 : R_P L a b D hs) + b₂ • x0P L a b D hs) =
        (a₁ * b₁) • (1 : R_P L a b D hs) + (a₁ * b₂ + a₂ * b₁) • x0P L a b D hs +
          (a₂ * b₂) • (x0P L a b D hs * x0P L a b D hs) := by
      change (a₁.1 * 1 + a₂.1 * x0P L a b D hs) * (b₁.1 * 1 + b₂.1 * x0P L a b D hs) =
        (a₁.1 * b₁.1) * 1 + (a₁.1 * b₂.1 + a₂.1 * b₁.1) * x0P L a b D hs +
        (a₂.1 * b₂.1) * (x0P L a b D hs * x0P L a b D hs)
      ring
    rw [hexp]
    exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ hx0)) (S.smul_mem _ hx0sq)
  intro r htop
  clear htop
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs 2) (MvPolynomial.C c) =
        (⟨Ideal.Quotient.mk _ (MvPolynomial.C c), by
          change σPRingHom L a b D hs (Ideal.Quotient.mk _ (MvPolynomial.C c)) = _
          simp [σPRingHom, reindexQuotRingHom, reindexAmbPoly0]⟩ : R_Pbar L a b D hs) • (1 : R_P L a b D hs) := by
      change _ = _ * 1; rw [mul_one]; rfl
    rw [hc]; exact S.smul_mem _ h1
  | add p q hp hq =>
    rw [map_add]; exact S.add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine hmul _ _ hp ?_
    rcases v with ℓ | i
    · have hℓ : Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs 2) (MvPolynomial.X (Sum.inl ℓ)) =
          (qBarRingHom L a b D hs (MvPolynomial.X ℓ)) • (1 : R_P L a b D hs) := by
        change _ = (baseToQuot L a b D hs 2 (MvPolynomial.X ℓ)) * 1
        simp [baseToQuot]
      rw [hℓ]; exact S.smul_mem _ h1
    · fin_cases i
      · exact hx0
      · have hx1 : Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs 2) (MvPolynomial.X (Sum.inr (1 : Fin 2))) =
            (e1Pbar L a b D hs) • (1 : R_P L a b D hs) - x0P L a b D hs := by
          change x1P L a b D hs = (x0P L a b D hs + x1P L a b D hs) * 1 - x0P L a b D hs
          ring
        change Ideal.Quotient.mk (incidencePolyIdeal0 L a b D hs 2) (MvPolynomial.X (Sum.inr (1 : Fin 2))) ∈ S
        rw [hx1]; exact S.sub_mem (S.smul_mem _ h1) hx0




abbrev R_U : Type u := Localization.Away (δP (k := k) L a b D hs)
abbrev R_I2 : Type u := Localization.Away (dPbar (k := k) L a b D hs)



def ϖRingHom : R_I2 (k := k) L a b D hs →+* R_U (k := k) L a b D hs :=
  IsLocalization.Away.lift (dPbar L a b D hs)
    (g := (algebraMap (R_P L a b D hs) (R_U L a b D hs)).comp (ϖBarRingHom L a b D hs))
    (by
      change IsUnit (algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ 2))
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (δP L a b D hs)).pow 2)



def σURingHom : R_U (k := k) L a b D hs →+* R_U (k := k) L a b D hs :=
  IsLocalization.Away.lift (δP L a b D hs)
    (g := (algebraMap (R_P L a b D hs) (R_U L a b D hs)).comp (σPRingHom L a b D hs))
    (by
      change IsUnit (algebraMap (R_P L a b D hs) (R_U L a b D hs) (σPRingHom L a b D hs (δP L a b D hs)))
      rw [σPRingHom_δP, map_neg]
      exact (IsLocalization.Away.algebraMap_isUnit (δP L a b D hs)).neg)


lemma σURingHom_comp_σURingHom :
    (σURingHom L a b D hs).comp (σURingHom L a b D hs) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (δP L a b D hs))
  apply RingHom.ext; intro r
  simp only [RingHom.comp_apply, RingHom.id_apply, σURingHom]
  rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, IsLocalization.Away.lift_eq,
    RingHom.comp_apply, σPRingHom_apply_σPRingHom]


lemma σURingHom_comp_ϖRingHom :
    (σURingHom L a b D hs).comp (ϖRingHom L a b D hs) = ϖRingHom L a b D hs := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPbar L a b D hs))
  apply RingHom.ext; intro r
  simp only [RingHom.comp_apply, ϖRingHom, σURingHom]
  rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, IsLocalization.Away.lift_eq,
    RingHom.comp_apply]
  congr 1
  exact r.2



lemma finite_ϖRingHom : (ϖRingHom (k := k) L a b D hs).Finite := by
  classical
  let _ : Algebra (R_I2 L a b D hs) (R_U L a b D hs) := (ϖRingHom L a b D hs).toAlgebra
  let _ : Algebra (R_Pbar L a b D hs) (R_P L a b D hs) := (ϖBarRingHom L a b D hs).toAlgebra
  change Module.Finite (R_I2 L a b D hs) (R_U L a b D hs)
  have hfinP : Module.Finite (R_Pbar L a b D hs) (R_P L a b D hs) := finite_ϖBarRingHom L a b D hs
  obtain ⟨sP, hsP⟩ := Module.finite_def.mp hfinP
  rw [Module.finite_def]
  refine ⟨sP.image (algebraMap (R_P L a b D hs) (R_U L a b D hs)), ?_⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨r, s_pow⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (δP L a b D hs)) z
  obtain ⟨n, hn⟩ := s_pow.2
  dsimp only at hz
  rw [← hn] at hz

  have hmem : r * (δP L a b D hs) ^ n ∈ Submodule.span (R_Pbar L a b D hs) (sP : Set (R_P L a b D hs)) := by
    rw [hsP]; trivial
  rw [Finsupp.mem_span_iff_linearCombination] at hmem
  obtain ⟨c, hc⟩ := hmem
  let invdn : R_I2 L a b D hs := IsLocalization.mk' (R_I2 L a b D hs) 1 (⟨(dPbar L a b D hs) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (dPbar L a b D hs))
  have hinvdn_map : ϖRingHom L a b D hs invdn *
      algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n * (δP L a b D hs) ^ n) = 1 := by
    have hd_val : ((dPbar L a b D hs) ^ n).1 = (δP L a b D hs) ^ n * (δP L a b D hs) ^ n := by
      change ((δP L a b D hs) ^ 2) ^ n = _; ring
    have hmk : invdn * algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) ((dPbar L a b D hs) ^ n) = 1 := by
      rw [mul_comm]
      exact (IsLocalization.mk'_spec' (R_I2 L a b D hs) 1 (⟨(dPbar L a b D hs) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (dPbar L a b D hs))).trans (map_one _)
    have hmap := congrArg (ϖRingHom L a b D hs) hmk
    rw [map_mul, map_one] at hmap
    have hcomp : ϖRingHom L a b D hs (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) ((dPbar L a b D hs) ^ n)) =
        algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n * (δP L a b D hs) ^ n) := by
      simp only [ϖRingHom, IsLocalization.Away.lift_eq, RingHom.comp_apply]
      congr 1
    rwa [hcomp] at hmap
  have hz_eq : z = ϖRingHom L a b D hs invdn *
      algebraMap (R_P L a b D hs) (R_U L a b D hs) (r * (δP L a b D hs) ^ n) := by
    have hu : IsUnit (algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n * (δP L a b D hs) ^ n)) := by
      rw [map_mul, map_pow]
      exact ((IsLocalization.Away.algebraMap_isUnit (δP L a b D hs)).pow n).mul
        ((IsLocalization.Away.algebraMap_isUnit (δP L a b D hs)).pow n)
    apply hu.mul_right_cancel
    calc z * algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n * (δP L a b D hs) ^ n)
        = (z * algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n)) *
            algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n) := by
          rw [map_mul, mul_assoc]
      _ = algebraMap (R_P L a b D hs) (R_U L a b D hs) (r * (δP L a b D hs) ^ n) := by
          rw [hz, map_mul]
      _ = 1 * algebraMap (R_P L a b D hs) (R_U L a b D hs) (r * (δP L a b D hs) ^ n) := by rw [one_mul]
      _ = (ϖRingHom L a b D hs invdn *
            algebraMap (R_P L a b D hs) (R_U L a b D hs) (r * (δP L a b D hs) ^ n)) *
            algebraMap (R_P L a b D hs) (R_U L a b D hs) ((δP L a b D hs) ^ n * (δP L a b D hs) ^ n) := by
          rw [← hinvdn_map]; ring
  rw [hz_eq, ← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  have hterm : ϖRingHom L a b D hs invdn *
        algebraMap (R_P L a b D hs) (R_U L a b D hs) (c x • (x : R_P L a b D hs)) =
      (invdn * algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) (c x)) •
        algebraMap (R_P L a b D hs) (R_U L a b D hs) (x : R_P L a b D hs) := by
    change ϖRingHom L a b D hs invdn *
        algebraMap (R_P L a b D hs) (R_U L a b D hs) ((c x).1 * x.1) =
      ϖRingHom L a b D hs (invdn * algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) (c x)) *
        algebraMap (R_P L a b D hs) (R_U L a b D hs) x.1
    rw [map_mul, map_mul, mul_assoc]
    congr 2
    simp [ϖRingHom, IsLocalization.Away.lift_eq, ϖBarRingHom]
  rw [hterm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ x.2)))



lemma isPushout_localizationSquare :
    IsPushout
      (CommRingCat.ofHom (ϖBarRingHom (k := k) L a b D hs))
      (CommRingCat.ofHom (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs)))
      (CommRingCat.ofHom (algebraMap (R_P L a b D hs) (R_U L a b D hs)))
      (CommRingCat.ofHom (ϖRingHom L a b D hs)) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk ?_ ?_ ?_ ?_ ?_)
  · apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    simp [ϖRingHom]
  · intro s
    let fP : R_P L a b D hs →+* s.pt := s.inl.hom
    let fI : R_I2 L a b D hs →+* s.pt := s.inr.hom
    have hsq : ∀ r : R_Pbar L a b D hs,
        fP (ϖBarRingHom L a b D hs r) = fI (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) r) :=
      fun r ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) r
    have huδ : IsUnit (fP (δP L a b D hs)) := by
      have hu2 : IsUnit (fP (δP L a b D hs) * fP (δP L a b D hs)) := by
        rw [← sq, ← map_pow]
        change IsUnit (fP (ϖBarRingHom L a b D hs (dPbar L a b D hs)))
        rw [hsq]
        exact (IsLocalization.Away.algebraMap_isUnit (dPbar L a b D hs)).map fI
      exact isUnit_of_mul_isUnit_left hu2
    exact CommRingCat.ofHom (IsLocalization.Away.lift (δP L a b D hs) huδ)
  · intro s
    apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    simp
  · intro s
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (dPbar L a b D hs))
    apply RingHom.ext; intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, ϖRingHom,
      IsLocalization.Away.lift_eq]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) r
  · intro s m hml _
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (δP L a b D hs))
    apply RingHom.ext; intro r
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, IsLocalization.Away.lift_eq]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hml) r





abbrev Y_gwx : Scheme.{u} := Spec (.of (CoordX0 k L))
abbrev Z_gwx : Scheme.{u} := Spec (.of (R_Z (k := k) L a b D hs))
abbrev P_gwx : Scheme.{u} := Spec (.of (R_P (k := k) L a b D hs))
abbrev U2_gwx : Scheme.{u} := Spec (.of (R_U (k := k) L a b D hs))
abbrev Pbar_gwx : Scheme.{u} := Spec (.of (R_Pbar (k := k) L a b D hs))
abbrev I2_gwx : Scheme.{u} := Spec (.of (R_I2 (k := k) L a b D hs))


def p_gwx : Z_gwx L a b D hs ⟶ Y_gwx (k := k) (L := L) :=
  Spec.map (CommRingCat.ofHom (baseToQuot L a b D hs 1))


def q_gwx : P_gwx L a b D hs ⟶ Y_gwx (k := k) (L := L) :=
  Spec.map (CommRingCat.ofHom (baseToQuot L a b D hs 2))


def π1_gwx : P_gwx L a b D hs ⟶ Z_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (π₁RingHom L a b D hs))


def π2_gwx : P_gwx L a b D hs ⟶ Z_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (π₂RingHom L a b D hs))


def Δ_gwx : Z_gwx L a b D hs ⟶ P_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (ΔRingHom L a b D hs))


def jU_gwx : U2_gwx L a b D hs ⟶ P_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (algebraMap (R_P L a b D hs) (R_U L a b D hs)))


def ϖ_gwx : U2_gwx L a b D hs ⟶ I2_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (ϖRingHom L a b D hs))


def ϖbar_gwx : P_gwx L a b D hs ⟶ Pbar_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (ϖBarRingHom L a b D hs))


def jI_gwx : I2_gwx L a b D hs ⟶ Pbar_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs)))


def qbar_gwx : Pbar_gwx L a b D hs ⟶ Y_gwx (k := k) (L := L) :=
  Spec.map (CommRingCat.ofHom (qBarRingHom L a b D hs))


def σU_gwx : U2_gwx L a b D hs ⟶ U2_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (σURingHom L a b D hs))


def σP_gwx : P_gwx L a b D hs ⟶ P_gwx L a b D hs :=
  Spec.map (CommRingCat.ofHom (σPRingHom L a b D hs))


instance isFinite_Δ_gwx : IsFinite (Δ_gwx (k := k) L a b D hs) := by
  rw [Δ_gwx, IsFinite.SpecMap_iff]
  apply RingHom.Finite.of_surjective
  intro z
  exact ⟨π₁RingHom L a b D hs z, RingHom.congr_fun (ΔRingHom_comp_π₁ L a b D hs) z⟩


instance isOpenImmersion_jU_gwx : IsOpenImmersion (jU_gwx (k := k) L a b D hs) :=
  IsOpenImmersion.of_isLocalization (δP L a b D hs)


instance isOpenImmersion_jI_gwx : IsOpenImmersion (jI_gwx (k := k) L a b D hs) :=
  IsOpenImmersion.of_isLocalization (dPbar L a b D hs)


instance isFinite_ϖbar_gwx : IsFinite (ϖbar_gwx (k := k) L a b D hs) := by
  rw [ϖbar_gwx, IsFinite.SpecMap_iff]
  exact finite_ϖBarRingHom L a b D hs


instance isFinite_ϖ_gwx : IsFinite (ϖ_gwx (k := k) L a b D hs) := by
  rw [ϖ_gwx, IsFinite.SpecMap_iff]
  exact finite_ϖRingHom L a b D hs


instance isFinite_σU_gwx : IsFinite (σU_gwx (k := k) L a b D hs) := by
  rw [σU_gwx, IsFinite.SpecMap_iff]
  apply RingHom.Finite.of_surjective
  intro z
  exact ⟨σURingHom L a b D hs z, RingHom.congr_fun (σURingHom_comp_σURingHom L a b D hs) z⟩


lemma isPullback_gwx :
    IsPullback (jU_gwx L a b D hs) (ϖ_gwx L a b D hs) (ϖbar_gwx L a b D hs) (jI_gwx L a b D hs) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_localizationSquare L a b D hs)





lemma disjoint_jU_Δ_gwx :
    Disjoint (Set.range (jU_gwx L a b D hs).base) (Set.range (Δ_gwx L a b D hs).base) := by
  rw [Set.disjoint_left]
  rintro x ⟨u, hu⟩ ⟨z, hz⟩
  have h1 : δP L a b D hs ∈ x.asIdeal := by
    rw [← hz]
    change ΔRingHom L a b D hs (δP L a b D hs) ∈ z.asIdeal
    rw [ΔRingHom_δP]
    exact z.asIdeal.zero_mem
  have h2 : δP L a b D hs ∉ x.asIdeal := by
    rw [← hu]
    intro hmem
    have hu_unit : IsUnit (algebraMap (R_P L a b D hs) (R_U L a b D hs) (δP L a b D hs)) :=
      IsLocalization.Away.algebraMap_isUnit (δP L a b D hs)
    exact u.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem u.asIdeal hmem hu_unit)
  exact h2 h1


lemma lift_outside_jU_gwx (x : P_gwx L a b D hs)
    (hx : ((P_gwx L a b D hs).algClosurePoint x).base (IsLocalRing.closedPoint _) ∉
      Set.range (jU_gwx L a b D hs).base) :
    ∃ t : Spec (.of (AlgebraicClosure ((P_gwx L a b D hs).residueField x))) ⟶ Z_gwx L a b D hs,
      t ≫ Δ_gwx L a b D hs = (P_gwx L a b D hs).algClosurePoint x := by
  let Ω := AlgebraicClosure ((P_gwx L a b D hs).residueField x)
  let sPt := (P_gwx L a b D hs).algClosurePoint x
  let φ : R_P L a b D hs →+* Ω := (Scheme.Spec.preimage sPt).unop.hom
  have hsPt : Spec.map (CommRingCat.ofHom φ) = sPt := Scheme.Spec.map_preimage sPt
  have hφδ : φ (δP L a b D hs) = 0 := by
    by_contra hne
    have hu : IsUnit (φ (δP L a b D hs)) := isUnit_iff_ne_zero.mpr hne
    let φU : R_U L a b D hs →+* Ω := IsLocalization.Away.lift (δP L a b D hs) hu
    let uPt : Spec (.of Ω) ⟶ U2_gwx L a b D hs := Spec.map (CommRingCat.ofHom φU)
    have hfac : uPt ≫ jU_gwx L a b D hs = sPt := by
      dsimp only [uPt]; rw [← hsPt, jU_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      simp [φU]
    refine hx ⟨uPt.base (IsLocalRing.closedPoint _), ?_⟩
    exact congrArg (fun f : Spec (.of Ω) ⟶ P_gwx L a b D hs ↦ f.base (IsLocalRing.closedPoint _)) hfac
  have hφx : φ (x0P L a b D hs) = φ (x1P L a b D hs) := sub_eq_zero.mp (by rwa [← map_sub])
  let φZ : R_Z L a b D hs →+* Ω := φ.comp (π₁RingHom L a b D hs)
  refine ⟨Spec.map (CommRingCat.ofHom φZ), ?_⟩
  change Spec.map (CommRingCat.ofHom φZ) ≫ Δ_gwx L a b D hs = sPt
  rw [← hsPt, Δ_gwx, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext v
  · simp [φZ, π₁RingHom, ΔRingHom, reindexQuotRingHom, reindexAmbPoly0]
  · rcases v with ℓ | i
    · simp [φZ, π₁RingHom, ΔRingHom, reindexQuotRingHom, reindexAmbPoly0]
    · fin_cases i
      · simp [φZ, π₁RingHom, ΔRingHom, reindexQuotRingHom, reindexAmbPoly0]
      · simpa [φZ, π₁RingHom, ΔRingHom, reindexQuotRingHom, reindexAmbPoly0, x0P, x1P] using hφx


lemma nonempty_fiber_ϖ_gwx (x : I2_gwx L a b D hs) :
    Nonempty (Scheme.Hom.GeometricFiber (ϖ_gwx L a b D hs) ((I2_gwx L a b D hs).algClosurePoint x)) := by
  classical
  let Ω := AlgebraicClosure ((I2_gwx L a b D hs).residueField x)
  let iPt := (I2_gwx L a b D hs).algClosurePoint x
  let φI : R_I2 L a b D hs →+* Ω := (Scheme.Spec.preimage iPt).unop.hom
  have hiPt : Spec.map (CommRingCat.ofHom φI) = iPt := Scheme.Spec.map_preimage iPt
  let ψ : R_Pbar L a b D hs →+* Ω := φI.comp (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs))
  let _ : Algebra (R_Pbar L a b D hs) (R_P L a b D hs) := (ϖBarRingHom L a b D hs).toAlgebra
  have hint : Algebra.IsIntegral (R_Pbar L a b D hs) (R_P L a b D hs) :=
    haveI : Module.Finite (R_Pbar L a b D hs) (R_P L a b D hs) := finite_ϖBarRingHom L a b D hs
    Algebra.IsIntegral.of_finite _ _
  have hinj : Function.Injective (algebraMap (R_Pbar L a b D hs) (R_P L a b D hs)) :=
    Subtype.val_injective
  let P : Ideal (R_Pbar L a b D hs) := RingHom.ker ψ
  have _ : P.IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨Q, -, hQprime, hQover⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := R_Pbar L a b D hs) (S := R_P L a b D hs) P ⊥
      (by simp [Ideal.comap_bot_of_injective _ hinj])
  have _ : Q.IsPrime := hQprime

  let ψbar : R_Pbar L a b D hs ⧸ P →+* Ω := Ideal.Quotient.lift P ψ (fun _ h ↦ h)
  have hψbar_inj : Function.Injective ψbar := by
    have hz : ∀ a, ψbar a = 0 → a = 0 := by
      intro a ha
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha
    intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    exact (RingHom.map_sub ψbar x y).trans (sub_eq_zero.mpr hxy)
  let inc : R_Pbar L a b D hs ⧸ P →+* R_P L a b D hs ⧸ Q :=
    Ideal.quotientMap Q (algebraMap (R_Pbar L a b D hs) (R_P L a b D hs)) (by rw [← hQover])
  have hinc_inj : Function.Injective inc := by
    have hz : ∀ a, inc a = 0 → a = 0 := by
      intro a ha
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [← hQover, Ideal.under_def, Ideal.mem_comap]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by change Ideal.Quotient.mk Q (algebraMap (R_Pbar L a b D hs) (R_P L a b D hs) r) = 0; exact ha)
    intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    exact (RingHom.map_sub inc x y).trans (sub_eq_zero.mpr hxy)
  let KP := FractionRing (R_Pbar L a b D hs ⧸ P)
  let KQ := FractionRing (R_P L a b D hs ⧸ Q)
  let ψK : KP →+* Ω := IsLocalization.lift (M := nonZeroDivisors (R_Pbar L a b D hs ⧸ P)) (g := ψbar)
    (fun y ↦ isUnit_iff_ne_zero.mpr (fun hy ↦ mem_nonZeroDivisors_iff_ne_zero.mp y.2
      (hψbar_inj (hy.trans (map_zero ψbar).symm))))
  let incK : KP →+* KQ := IsLocalization.map KQ inc
    (show nonZeroDivisors (R_Pbar L a b D hs ⧸ P) ≤ Submonoid.comap inc (nonZeroDivisors (R_P L a b D hs ⧸ Q)) from
      fun y hy ↦ by
        rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
        rw [mem_nonZeroDivisors_iff_ne_zero] at hy
        exact fun h ↦ hy (hinc_inj (h.trans (map_zero inc).symm)))
  let _ : Algebra KP KQ := incK.toAlgebra
  let _ : Algebra KP Ω := ψK.toAlgebra
  have halg : Algebra.IsAlgebraic KP KQ := by
    let _ : Algebra (R_Pbar L a b D hs ⧸ P) (R_P L a b D hs ⧸ Q) := inc.toAlgebra
    have hfinQ : Module.Finite (R_Pbar L a b D hs ⧸ P) (R_P L a b D hs ⧸ Q) := by
      have _ : Module.Finite (R_Pbar L a b D hs) (R_P L a b D hs) := finite_ϖBarRingHom L a b D hs
      obtain ⟨sP, hsP⟩ := Module.finite_def.mp ‹Module.Finite (R_Pbar L a b D hs) (R_P L a b D hs)›
      rw [Module.finite_def]
      refine ⟨sP.image (Ideal.Quotient.mk Q), ?_⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hmem : r ∈ Submodule.span (R_Pbar L a b D hs) (sP : Set (R_P L a b D hs)) := by
        rw [hsP]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hmem
      obtain ⟨c, hc⟩ := hmem
      rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun y _ ↦ ?_
      have ht : Ideal.Quotient.mk Q (c y • (y : R_P L a b D hs)) =
          (Ideal.Quotient.mk P (c y)) • Ideal.Quotient.mk Q (y : R_P L a b D hs) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
      rw [ht]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ y.2)))
    have hfinK : Module.Finite KP KQ := by
      obtain ⟨sQ, hsQ⟩ := Module.finite_def.mp hfinQ
      rw [Module.finite_def]
      refine ⟨sQ.image (algebraMap (R_P L a b D hs ⧸ Q) KQ), ?_⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨⟨aQ, bQ⟩, hbQ⟩ := IsLocalization.surj (nonZeroDivisors (R_P L a b D hs ⧸ Q)) z

      have hintQ : IsIntegral (R_Pbar L a b D hs ⧸ P) bQ.1 :=
        (Algebra.IsIntegral.of_finite (R_Pbar L a b D hs ⧸ P) (R_P L a b D hs ⧸ Q)).isIntegral bQ.1
      obtain ⟨p, hp_monic, hp_eval⟩ := hintQ


      have hconst : ∃ c0 : R_Pbar L a b D hs ⧸ P, c0 ≠ 0 ∧ ∃ r0 : R_P L a b D hs ⧸ Q,
          inc c0 = bQ.1 * r0 := by
        have hex : ∃ n : ℕ, ∃ q : (R_Pbar L a b D hs ⧸ P)[X], q ≠ 0 ∧ q.natDegree = n ∧
            Polynomial.aeval bQ.1 q = 0 := ⟨p.natDegree, p, hp_monic.ne_zero, rfl, hp_eval⟩
        classical
        let n := Nat.find hex
        obtain ⟨q, hq0, hqn, hqev⟩ := Nat.find_spec hex
        have hc0 : q.coeff 0 ≠ 0 := by
          intro h0
          obtain ⟨q', rfl⟩ := Polynomial.X_dvd_iff.mpr h0
          have hq'0 : q' ≠ 0 := fun h ↦ hq0 (by simp [h])
          have hq'ev : Polynomial.aeval bQ.1 q' = 0 := by
            rw [map_mul, Polynomial.aeval_X] at hqev
            exact (mul_eq_zero.mp hqev).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp bQ.2)
          have hdeg : q'.natDegree < n := by
            change q'.natDegree < Nat.find hex
            rw [← hqn, Polynomial.natDegree_X_mul hq'0]; omega
          exact Nat.find_min hex hdeg ⟨q', hq'0, rfl, hq'ev⟩
        refine ⟨-q.coeff 0, neg_ne_zero.mpr hc0, Polynomial.aeval bQ.1 (q.divX), ?_⟩
        have hsplit : q = Polynomial.X * q.divX + Polynomial.C (q.coeff 0) :=
          (Polynomial.X_mul_divX_add q).symm
        have h0 := hqev
        rw [hsplit, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
        rw [inc.map_neg]
        exact (eq_neg_of_add_eq_zero_left h0).symm
      obtain ⟨c0, hc0, r0, hr0⟩ := hconst
      have hmem : aQ * r0 ∈ Submodule.span (R_Pbar L a b D hs ⧸ P) (sQ : Set _) := by
        rw [hsQ]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hmem
      obtain ⟨cf, hcf⟩ := hmem
      let c0inv : KP := (algebraMap (R_Pbar L a b D hs ⧸ P) KP c0)⁻¹
      have hz_eq : z = incK c0inv * algebraMap (R_P L a b D hs ⧸ Q) KQ (aQ * r0) := by
        have hne : algebraMap (R_P L a b D hs ⧸ Q) KQ bQ.1 ≠ 0 := by
          rw [← map_zero (algebraMap (R_P L a b D hs ⧸ Q) KQ)]
          exact (IsFractionRing.injective (R_P L a b D hs ⧸ Q) KQ).ne (mem_nonZeroDivisors_iff_ne_zero.mp bQ.2)
        have hne2 : algebraMap (R_P L a b D hs ⧸ Q) KQ (inc c0) ≠ 0 := by
          simpa [map_zero] using (IsFractionRing.injective (R_P L a b D hs ⧸ Q) KQ).ne (fun h ↦ hc0 (hinc_inj (h.trans (map_zero inc).symm)))
        have hmul_inv : incK c0inv * algebraMap (R_P L a b D hs ⧸ Q) KQ (inc c0) = 1 := by
          have : algebraMap (R_P L a b D hs ⧸ Q) KQ (inc c0) =
              incK (algebraMap (R_Pbar L a b D hs ⧸ P) KP c0) := by
            simp [incK, IsLocalization.map_eq]
          rw [this, ← map_mul, inv_mul_cancel₀, map_one]
          exact (by rw [← map_zero (algebraMap (R_Pbar L a b D hs ⧸ P) KP)]; exact (IsFractionRing.injective (R_Pbar L a b D hs ⧸ P) KP).ne hc0)
        apply mul_right_cancel₀ hne2
        calc z * algebraMap (R_P L a b D hs ⧸ Q) KQ (inc c0)
            = (z * algebraMap (R_P L a b D hs ⧸ Q) KQ bQ.1) *
                algebraMap (R_P L a b D hs ⧸ Q) KQ r0 := by rw [hr0, map_mul, mul_assoc]
          _ = algebraMap (R_P L a b D hs ⧸ Q) KQ (aQ * r0) := by rw [hbQ, map_mul]
          _ = (incK c0inv * algebraMap (R_P L a b D hs ⧸ Q) KQ (aQ * r0)) *
                algebraMap (R_P L a b D hs ⧸ Q) KQ (inc c0) := by
              rw [mul_right_comm, hmul_inv, one_mul]
      have hsum : (algebraMap (R_P L a b D hs ⧸ Q) KQ)
          (∑ y ∈ cf.support, cf y • y.1) =
          ∑ y ∈ cf.support, (algebraMap (R_P L a b D hs ⧸ Q) KQ) (cf y • y.1) :=
        map_sum (algebraMap (R_P L a b D hs ⧸ Q) KQ).toAddMonoidHom
          (fun y ↦ cf y • y.1) cf.support
      rw [hz_eq, ← hcf, Finsupp.linearCombination_apply, Finsupp.sum, hsum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun y _ ↦ ?_
      have ht : incK c0inv * algebraMap (R_P L a b D hs ⧸ Q) KQ (cf y • y.1) =
          (c0inv * algebraMap (R_Pbar L a b D hs ⧸ P) KP (cf y)) •
            algebraMap (R_P L a b D hs ⧸ Q) KQ y.1 := by
        change incK c0inv * algebraMap (R_P L a b D hs ⧸ Q) KQ (inc (cf y) * y.1) =
          incK (c0inv * algebraMap (R_Pbar L a b D hs ⧸ P) KP (cf y)) *
            algebraMap (R_P L a b D hs ⧸ Q) KQ y.1
        rw [map_mul, map_mul, mul_assoc]
        congr 2
        simp [incK, IsLocalization.map_eq]
      rw [ht]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ y.2)))
    exact Algebra.IsAlgebraic.of_finite KP KQ
  let liftAlg : KQ →ₐ[KP] Ω := IsAlgClosed.lift
  let φP : R_P L a b D hs →+* Ω :=
    liftAlg.toRingHom.comp ((algebraMap (R_P L a b D hs ⧸ Q) KQ).comp (Ideal.Quotient.mk Q))
  have hφP_ext : φP.comp (ϖBarRingHom L a b D hs) = ψ := by
    ext r
    simp only [RingHom.comp_apply, φP]
    have h1 : (algebraMap (R_P L a b D hs ⧸ Q) KQ) (Ideal.Quotient.mk Q (ϖBarRingHom L a b D hs r)) =
        incK (algebraMap (R_Pbar L a b D hs ⧸ P) KP (Ideal.Quotient.mk P r)) := by
      have hinc_eq : inc (Ideal.Quotient.mk P r) = Ideal.Quotient.mk Q (ϖBarRingHom L a b D hs r) := rfl
      rw [← hinc_eq]
      exact (IsLocalization.map_eq _ _).symm
    rw [h1]
    have h2 := liftAlg.commutes (algebraMap (R_Pbar L a b D hs ⧸ P) KP (Ideal.Quotient.mk P r))
    change liftAlg (algebraMap KP KQ (algebraMap (R_Pbar L a b D hs ⧸ P) KP (Ideal.Quotient.mk P r))) = ψ r
    rw [h2]
    change ψK (algebraMap (R_Pbar L a b D hs ⧸ P) KP (Ideal.Quotient.mk P r)) = ψ r
    rw [IsLocalization.lift_eq]
    rfl
  have huδ : IsUnit (φP (δP L a b D hs)) := by
    have hu2 : IsUnit (φP (δP L a b D hs) * φP (δP L a b D hs)) := by
      rw [← sq, ← map_pow]
      change IsUnit ((φP.comp (ϖBarRingHom L a b D hs)) (dPbar L a b D hs))
      rw [hφP_ext]
      exact (IsLocalization.Away.algebraMap_isUnit (dPbar L a b D hs)).map φI
    exact isUnit_of_mul_isUnit_left hu2
  let φU : R_U L a b D hs →+* Ω := IsLocalization.Away.lift (δP L a b D hs) huδ
  refine ⟨⟨Spec.map (CommRingCat.ofHom φU), ?_⟩⟩
  change Spec.map (CommRingCat.ofHom φU) ≫ ϖ_gwx L a b D hs = iPt
  rw [← hiPt, ϖ_gwx, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (dPbar L a b D hs))
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, φU, ϖRingHom,
    IsLocalization.Away.lift_eq]
  exact RingHom.congr_fun hφP_ext r


lemma trans_fiber_ϖ_gwx (x : I2_gwx L a b D hs)
    (u₁ u₂ : Scheme.Hom.GeometricFiber (ϖ_gwx L a b D hs) ((I2_gwx L a b D hs).algClosurePoint x)) :
    u₂ = u₁ ∨ u₂.1 = u₁.1 ≫ σU_gwx L a b D hs := by
  let Ω := AlgebraicClosure ((I2_gwx L a b D hs).residueField x)
  let φ₁ : R_U L a b D hs →+* Ω := (Scheme.Spec.preimage u₁.1).unop.hom
  let φ₂ : R_U L a b D hs →+* Ω := (Scheme.Spec.preimage u₂.1).unop.hom
  have hu₁ : Spec.map (CommRingCat.ofHom φ₁) = u₁.1 := Scheme.Spec.map_preimage u₁.1
  have hu₂ : Spec.map (CommRingCat.ofHom φ₂) = u₂.1 := Scheme.Spec.map_preimage u₂.1
  have hagree_I : φ₁.comp (ϖRingHom L a b D hs) = φ₂.comp (ϖRingHom L a b D hs) := by
    have hspec : Spec.map (CommRingCat.ofHom (φ₁.comp (ϖRingHom L a b D hs))) =
        Spec.map (CommRingCat.ofHom (φ₂.comp (ϖRingHom L a b D hs))) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hu₁]
      change u₁.1 ≫ ϖ_gwx L a b D hs = Spec.map (CommRingCat.ofHom (φ₂.comp (ϖRingHom L a b D hs)))
      rw [u₁.2, ← u₂.2, ← hu₂]
      change Spec.map (CommRingCat.ofHom φ₂) ≫ Spec.map (CommRingCat.ofHom (ϖRingHom L a b D hs)) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ f.unop.hom) (Scheme.Spec.map_injective hspec)
  have hagree_Pbar : ∀ r : R_Pbar L a b D hs,
      φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) r.1) =
        φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) r.1) := by
    intro r
    have h := RingHom.congr_fun hagree_I (algebraMap (R_Pbar L a b D hs) (R_I2 L a b D hs) r)
    simpa [RingHom.comp_apply, ϖRingHom, IsLocalization.Away.lift_eq, ϖBarRingHom] using h

  let a₀ := φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs))
  let a₁ := φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x1P L a b D hs))
  let b₀ := φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs))
  have he1 : a₀ + a₁ = φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs + x1P L a b D hs)) := by
    have h := hagree_Pbar (e1Pbar L a b D hs)
    change φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs + x1P L a b D hs)) =
      φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs + x1P L a b D hs)) at h
    simpa [map_add, a₀, a₁] using h
  have he2 : a₀ * a₁ = φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs * x1P L a b D hs)) := by
    have h := hagree_Pbar (e2Pbar L a b D hs)
    change φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs * x1P L a b D hs)) =
      φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x0P L a b D hs * x1P L a b D hs)) at h
    simpa [map_mul, a₀, a₁] using h
  have hquad : (b₀ - a₀) * (b₀ - a₁) = 0 := by
    calc (b₀ - a₀) * (b₀ - a₁)
        = b₀ * b₀ - (a₀ + a₁) * b₀ + a₀ * a₁ := by ring
      _ = φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs)
            (x0P L a b D hs * x0P L a b D hs - (x0P L a b D hs + x1P L a b D hs) * x0P L a b D hs +
              x0P L a b D hs * x1P L a b D hs)) := by
          rw [he1, he2]; simp [b₀, map_add, map_sub, map_mul]
      _ = 0 := by
          have : x0P L a b D hs * x0P L a b D hs - (x0P L a b D hs + x1P L a b D hs) * x0P L a b D hs +
              x0P L a b D hs * x1P L a b D hs = 0 := by ring
          rw [this, map_zero, map_zero]
  rcases mul_eq_zero.mp hquad with h | h
  · left
    apply Subtype.ext
    rw [← hu₁, ← hu₂]
    congr 1; apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (δP L a b D hs))
    apply Ideal.Quotient.ringHom_ext
    ext v
    · have hc := hagree_Pbar ⟨Ideal.Quotient.mk _ (MvPolynomial.C v), by
        change σPRingHom L a b D hs (Ideal.Quotient.mk _ (MvPolynomial.C v)) = _
        simp [σPRingHom, reindexQuotRingHom, reindexAmbPoly0]⟩
      simpa using hc.symm
    · rcases v with ℓ | i
      · have hℓ := hagree_Pbar (qBarRingHom L a b D hs (MvPolynomial.X ℓ))
        simpa [qBarRingHom, baseToQuot] using hℓ.symm
      · fin_cases i
        · exact sub_eq_zero.mp h
        · have hx0eq : b₀ = a₀ := sub_eq_zero.mp h
          have hx1eq : φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x1P L a b D hs)) = a₁ := by
            rw [map_add, map_add] at he1
            change a₀ + a₁ = b₀ + φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x1P L a b D hs)) at he1
            rw [hx0eq] at he1
            exact (add_left_cancel he1).symm
          exact hx1eq
  · right
    rw [← hu₁, ← hu₂, σU_gwx, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (δP L a b D hs))
    apply Ideal.Quotient.ringHom_ext
    ext v
    · have hc := hagree_Pbar ⟨Ideal.Quotient.mk _ (MvPolynomial.C v), by
        change σPRingHom L a b D hs (Ideal.Quotient.mk _ (MvPolynomial.C v)) = _
        simp [σPRingHom, reindexQuotRingHom, reindexAmbPoly0]⟩
      simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        σURingHom, IsLocalization.Away.lift_eq]
      have hfix : σPRingHom L a b D hs (Ideal.Quotient.mk _ (MvPolynomial.C v)) =
          Ideal.Quotient.mk _ (MvPolynomial.C v) := by
        simp [σPRingHom, reindexQuotRingHom, reindexAmbPoly0]
      rw [hfix]
      exact hc.symm
    · rcases v with ℓ | i
      · have hℓ := hagree_Pbar (qBarRingHom L a b D hs (MvPolynomial.X ℓ))
        simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
          σURingHom, IsLocalization.Away.lift_eq]
        have hfix : σPRingHom L a b D hs (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ℓ))) =
            Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl ℓ)) := by
          simp [σPRingHom, reindexQuotRingHom, reindexAmbPoly0]
        rw [hfix]
        simpa [qBarRingHom, baseToQuot] using hℓ.symm
      · fin_cases i
        · simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
            σURingHom, IsLocalization.Away.lift_eq]
          change b₀ = φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (σPRingHom L a b D hs (x0P L a b D hs)))
          rw [σPRingHom_x0P]
          exact sub_eq_zero.mp h
        · simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
            σURingHom, IsLocalization.Away.lift_eq]
          change φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x1P L a b D hs)) =
            φ₁ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (σPRingHom L a b D hs (x1P L a b D hs)))
          rw [σPRingHom_x1P]
          have hx0eq : b₀ = a₁ := sub_eq_zero.mp h
          rw [map_add, map_add] at he1
          change a₀ + a₁ = b₀ + φ₂ (algebraMap (R_P L a b D hs) (R_U L a b D hs) (x1P L a b D hs)) at he1
          rw [hx0eq, add_comm a₀ a₁] at he1
          exact (add_left_cancel he1).symm





open scoped Etale MonoidalCategory


variable {Λ : Type (u + 1)} [CommRing Λ]




def realGWXUnorderedD1 (h2 : (2 : Λ) = 0) :
    (p_gwx (k := k) L a b D hs)_*[ModuleCat.{u + 1} Λ].obj (𝟙_ _) ⟶
      (qbar_gwx (k := k) L a b D hs)_*[ModuleCat.{u + 1} Λ].obj
        ((jI_gwx (k := k) L a b D hs)_!open[ModuleCat.{u + 1} Λ].obj (𝟙_ _)) :=
  unorderedD1 (Λ := Λ)
    (p_gwx L a b D hs) (q_gwx L a b D hs) (π1_gwx L a b D hs) (π2_gwx L a b D hs) (Δ_gwx L a b D hs)
    (jU_gwx L a b D hs) (ϖ_gwx L a b D hs) (ϖbar_gwx L a b D hs) (jI_gwx L a b D hs) (qbar_gwx L a b D hs)
    (isPullback_gwx L a b D hs)
    (by
      rw [ϖbar_gwx, qbar_gwx, q_gwx, ← Spec.map_comp]; congr 1)
    (σU_gwx L a b D hs)
    (by
      rw [σU_gwx, ϖ_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact σURingHom_comp_ϖRingHom L a b D hs)
    (σP_gwx L a b D hs)
    (by
      rw [σP_gwx, ϖbar_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext r; exact r.2)
    (by
      rw [σU_gwx, jU_gwx, σP_gwx, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      simp [σURingHom])
    (by
      rw [π1_gwx, p_gwx, q_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact reindexQuotRingHom_comp_base L a b D hs _)
    (by
      rw [π2_gwx, p_gwx, q_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact reindexQuotRingHom_comp_base L a b D hs _)
    (by
      rw [σP_gwx, π1_gwx, π2_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact σPRingHom_comp_π₁ L a b D hs)
    (by
      rw [σP_gwx, π2_gwx, π1_gwx, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; exact σPRingHom_comp_π₂ L a b D hs)
    (by
      rw [Δ_gwx, π1_gwx, ← Spec.map_comp, ← Spec.map_id]
      congr 1; apply CommRingCat.hom_ext; exact ΔRingHom_comp_π₁ L a b D hs)
    (by
      rw [Δ_gwx, π2_gwx, ← Spec.map_comp, ← Spec.map_id]
      congr 1; apply CommRingCat.hom_ext; exact ΔRingHom_comp_π₂ L a b D hs)
    (disjoint_jU_Δ_gwx L a b D hs)
    (lift_outside_jU_gwx L a b D hs)
    (nonempty_fiber_ϖ_gwx L a b D hs)
    (trans_fiber_ϖ_gwx L a b D hs)
    h2





theorem realGWXUnorderedD1_comp_pullback_counit (h2 : (2 : Λ) = 0) :
    let A := ModuleCat.{u + 1} Λ
    let e_jU := (Functor.Monoidal.εIso (jU_gwx L a b D hs)^*[A])
    realGWXUnorderedD1 (k := k) (Λ := Λ) L a b D hs h2 ≫
      (qbar_gwx L a b D hs)_*[A].map ((jI_gwx L a b D hs)_!open[A].map (Functor.LaxMonoidal.ε (ϖ_gwx L a b D hs)_*[A])) ≫
      (qbar_gwx L a b D hs)_*[A].map ((Etale.finiteOpenComparison A (isPullback_gwx L a b D hs)).app (𝟙_ _)) ≫
      (Etale.lowerStarComp A (ϖbar_gwx L a b D hs) (qbar_gwx L a b D hs) (q_gwx L a b D hs)
        (show q_gwx L a b D hs = ϖbar_gwx L a b D hs ≫ qbar_gwx L a b D hs from by
          rw [ϖbar_gwx, qbar_gwx, q_gwx, ← Spec.map_comp]; congr 1)).hom.app
        ((jU_gwx L a b D hs)_!open[A].obj (𝟙_ _)) ≫
      (q_gwx L a b D hs)_*[A].map ((jU_gwx L a b D hs)_!open[A].map e_jU.hom) ≫
      (q_gwx L a b D hs)_*[A].map
        ((Etale.openImmersionLowerShriekUpperStarAdjunction A (jU_gwx L a b D hs)).counit.app (𝟙_ _)) =
      orderedD1 (Λ := Λ) (p_gwx L a b D hs) (q_gwx L a b D hs) (π1_gwx L a b D hs) (π2_gwx L a b D hs)
        (by
          rw [π1_gwx, p_gwx, q_gwx, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext; exact reindexQuotRingHom_comp_base L a b D hs _)
        (by
          rw [π2_gwx, p_gwx, q_gwx, ← Spec.map_comp]
          congr 1; apply CommRingCat.hom_ext; exact reindexQuotRingHom_comp_base L a b D hs _) :=
  unorderedD1_comp_pullback_counit (Λ := Λ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2


end RealGWXObject


end


end AstraIncD1
end
