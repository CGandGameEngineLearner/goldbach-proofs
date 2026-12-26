import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectiveSpace.ChartBoundaryLine
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProjectiveLinePresentations
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Finiteness.BettiCardinalities
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Cohomology.ProjectiveLine
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineSmooth
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleModuleCohomologyForget
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleSheafHExtDerivedComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.Forget
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.Kummer
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Point
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.ConstantSheaf
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UnitCompVanishing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.OpenClosed.Derived
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekIndependenceUnbounded
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.PointUnit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.Proper
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekBaseChange
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.ProjectionFormula
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekComposition
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.TensorStructure
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Shift
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Coefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekToLowerStar
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.Affine
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.AffineSpace

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3AffineLineGeometry
section
open CategoryTheory

namespace AlgebraicGeometry.Etale
universe u


noncomputable def wave3AffineLineCompactification (S : Scheme.{u}) :
    Compactification (AffineSpace (ULift.{u} (Fin 1)) S ↘ S) where
  Z := ProjectiveSpace (Option (ULift.{u} (Fin 1))) S
  i := AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) S
  g := ProjectiveSpace (Option (ULift.{u} (Fin 1))) S ↘ S
  comm := (AffineSpace.toRelativeProjectiveSpace_over (ULift.{u} (Fin 1)) S).symm
  isProper := inferInstance
  isOpenImmersion := inferInstance

theorem wave3AffineLine_boundary (S : Scheme.{u}) :
    let c := wave3AffineLineCompactification S
    Set.range (ProjectiveSpace.lineInfinityι S).base = (Set.range c.i.base)ᶜ ∧
    IsIso (ProjectiveSpace.lineInfinityι S ≫ c.g) := by
  exact ⟨ProjectiveSpace.range_lineInfinityι_eq_compl_range_toRelativeProjectiveSpace S,
    ProjectiveSpace.isIso_lineInfinityι_comp_over S⟩

theorem wave3AffineLine_projectiveLine (S : Scheme.{u}) :
    let c := wave3AffineLineCompactification S
    ∃ e : c.Z ≅ ProjectiveLine S, e.hom ≫ (ProjectiveLine S ↘ S) = c.g :=
  exists_projectiveLinePresentation S



end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3ProjectiveLineMod2
section
open CategoryTheory

namespace AlgebraicGeometry
universe u

theorem wave3_projectiveLine_arithmeticGenus (k : Type u) [Field k] :
    Scheme.arithmeticGenus k (ProjectiveLine (Spec (.of k))) = 0 := by
  rw [Scheme.arithmeticGenus, Scheme.Modules.finrankH_congr k
    (ProjectiveSpace.unitIsoTwistZero _ _) 1]
  have := ProjectiveLine.subsingleton_H_one_twist k 0 (by decide)
  simp [Scheme.Modules.finrankH, Module.finrank_zero_of_subsingleton]

theorem wave3_projectiveLine_mod2_card (k : Type u) [Field k] [IsAlgClosed k]
    (h₂ : (2 : k) ≠ 0) :
    let P := ProjectiveLine (Spec (.of k))
    Nat.card (Sheaf.H (P.constantZMod 2) 0) = 2 ∧
    Nat.card (Sheaf.H (P.constantZMod 2) 1) = 1 ∧
    Nat.card (Sheaf.H (P.constantZMod 2) 2) = 2 ∧
    ∀ n, 2 < n → Nat.card (Sheaf.H (P.constantZMod 2) n) = 1 := by
  have h := Scheme.natCard_sheafH_constantZMod_of_smoothOfRelativeDimension_one
    (Y := ProjectiveLine (Spec (.of k))) 2 (by exact_mod_cast h₂)
  have hc : Nat.card (ConnectedComponents (ProjectiveLine (Spec (.of k)))) = 1 :=
    Nat.card_unique
  rw [hc, wave3_projectiveLine_arithmeticGenus] at h
  exact h


end AlgebraicGeometry

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3Mod2CohomologyCompare
section
open CategoryTheory
namespace AlgebraicGeometry.Etale
universe u
open Scheme

abbrev Wave3Coeff (ℓ : ℕ) : Type (u + 1) := ULift.{u + 1} (ZMod ℓ)
noncomputable abbrev wave3ConstantModule (X : Scheme.{u}) (ℓ : ℕ) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (Wave3Coeff.{u} ℓ)) :=
  (constantSheaf X.smallEtaleTopology _).obj (ModuleCat.of _ (Wave3Coeff.{u} ℓ))


theorem wave3_card_cohomology_constantZMod (X : Scheme.{u}) (ℓ q : ℕ) :
    Nat.card ((cohomology (ModuleCat.{u + 1} (Wave3Coeff.{u} ℓ)) X (q : ℤ)).obj
      ((DerivedCategory.singleFunctor _ 0).obj (wave3ConstantModule X ℓ))) =
    Nat.card (Sheaf.H (X.constantZMod ℓ) q) := by
  obtain ⟨e⟩ := Scheme.nonempty_etaleModuleCohomology_forgetIso X (Wave3Coeff.{u} ℓ) q
  obtain ⟨e'⟩ := Scheme.nonempty_sheafH_extDerivedIso X q
  let F := wave3ConstantModule X ℓ
  let c := (constantSheafSheafComposeForget₂Iso (Y := X) (Wave3Coeff.{u} ℓ)).app
    (ModuleCat.of (Wave3Coeff.{u} ℓ) (Wave3Coeff.{u} ℓ))
  let i := e.app F ≪≫ ((DerivedCategory.singleFunctor _ 0) ⋙
    cohomology AddCommGrpCat.{u + 1} X (q : ℤ)).mapIso c ≪≫ (e'.app (X.constantZMod ℓ)).symm
  exact Nat.card_congr ((forget AddCommGrpCat.{u + 1}).mapIso i).toEquiv


end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3AffineLineSections
section
open CategoryTheory Limits
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale
universe u

noncomputable abbrev wave3ConstantSingle (X : Scheme.{u}) :=
  (DerivedCategory.singleFunctor _ 0).obj (wave3ConstantModule X 2)

noncomputable def wave3_pullConstantSingle {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (D((f)^*[ModuleCat.{u+1} (Wave3Coeff.{u} 2)])).obj (wave3ConstantSingle Y) ≅
      wave3ConstantSingle X :=
  (((f)^*[ModuleCat.{u+1} (Wave3Coeff.{u} 2)]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((constantSheafCompUpperStarIso (Wave3Coeff.{u} 2) f).app _)

noncomputable def wave3_Γ_constantSingle_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    (rightDerivedGlobalSections (ModuleCat.{u+1} (Wave3Coeff.{u} 2)) X).obj
        (wave3ConstantSingle X) ≅
      (rightDerivedGlobalSections (ModuleCat.{u+1} (Wave3Coeff.{u} 2)) Y).obj
        (wave3ConstantSingle Y) :=
  (rightDerivedGlobalSections (ModuleCat.{u+1} (Wave3Coeff.{u} 2)) X).mapIso
    (wave3_pullConstantSingle e.hom).symm ≪≫
      (upperStarCompRightDerivedGlobalSectionsIso _ e).app _

noncomputable def wave3_Γ_point_constantSingle (k : Type u) [Field k] [IsSepClosed k] :
    (rightDerivedGlobalSections (ModuleCat.{u+1} (Wave3Coeff.{u} 2)) (Spec (.of k))).obj
      (wave3ConstantSingle (Spec (.of k))) ≅
    (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of _ (Wave3Coeff.{u} 2)) := by
  let S := Spec (.of k)
  let F := constantSheaf S.smallEtaleTopology (ModuleCat.{u+1} (Wave3Coeff.{u} 2))
  exact (rightDerivedGlobalSectionsIsoMapDerivedCategoryInv _ S).app _ ≪≫
    (F.inv.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (F.asEquivalence.unitIso.app _).symm




end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3SplitBoundary
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace GouWave3

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
variable {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
include hT

private theorem boundary_eq_zero (s : T.obj₃ ⟶ T.obj₂) (hs : s ≫ T.mor₂ = 𝟙 _) :
    T.mor₃ = 0 := by
  rw [← Category.id_comp T.mor₃, ← hs, Category.assoc,
    comp_distTriang_mor_zero₂₃ T hT, comp_zero]

theorem mono_homology_open_of_section
    (s : T.obj₃ ⟶ T.obj₂) (hs : s ≫ T.mor₂ = 𝟙 _) (n : ℤ) :
    Mono ((DerivedCategory.homologyFunctor C n).map T.mor₁) := by
  refine (DerivedCategory.HomologySequence.exact₁ T hT (n - 1) n (by omega)).mono_g ?_
  simp [DerivedCategory.HomologySequence.δ, boundary_eq_zero hT s hs]; rfl

theorem isIso_homology_open_of_boundary_zero
    (s : T.obj₃ ⟶ T.obj₂) (hs : s ≫ T.mor₂ = 𝟙 _) (n : ℤ)
    (hz : IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₃)) :
    IsIso ((DerivedCategory.homologyFunctor C n).map T.mor₁) := by
  have := mono_homology_open_of_section hT s hs n
  have := (DerivedCategory.HomologySequence.exact₂ T hT n).epi_f (hz.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem isZero_homology_open_of_boundary_iso
    (s : T.obj₃ ⟶ T.obj₂) (hs : s ≫ T.mor₂ = 𝟙 _) (n : ℤ)
    (hg : IsIso ((DerivedCategory.homologyFunctor C n).map T.mor₂)) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₁) := by
  have := mono_homology_open_of_section hT s hs n
  have h : (DerivedCategory.homologyFunctor C n).map T.mor₁ = 0 := by
    apply (cancel_mono ((DerivedCategory.homologyFunctor C n).map T.mor₂)).mp
    rw [zero_comp, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero]
  exact IsZero.of_mono_eq_zero _ h



end GouWave3

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3SingleMod2
section
open CategoryTheory CategoryTheory.Limits
namespace GouWave3

universe u

theorem exists_iso_single_of_homology_iso
    (C : Type u) [Category C] [Abelian C] [HasDerivedCategory C]
    (K : DerivedCategory C) (d : ℤ) (M : C)
    (vanish : ∀ n, n ≠ d → IsZero ((DerivedCategory.homologyFunctor C n).obj K))
    (e : (DerivedCategory.homologyFunctor C d).obj K ≅ M) :
    Nonempty (K ≅ (DerivedCategory.singleFunctor C d).obj M) := by
  have : K.IsGE d := (DerivedCategory.isGE_iff K d).2 fun n hn ↦ vanish n hn.ne
  have : K.IsLE d := (DerivedCategory.isLE_iff K d).2 fun n hn ↦ vanish n hn.ne'
  obtain ⟨N, ⟨f⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K d
  let g := (DerivedCategory.homologyFunctor C d).mapIso f ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C d).app N
  exact ⟨f ≪≫ (DerivedCategory.singleFunctor C d).mapIso (g.symm ≪≫ e)⟩

theorem exists_iso_mod2_of_card_two (M : ModuleCat.{u} (ULift.{u} (ZMod 2)))
    (h : Nat.card M = 2) : Nonempty (M ≅ ModuleCat.of _ (ULift.{u} (ZMod 2))) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  have hcard : Nat.card (ULift.{u} (ZMod 2)) = 2 := by simp
  have hp := Module.natCard_eq_pow_finrank (K := ULift.{u} (ZMod 2)) (V := M)
  rw [h, hcard] at hp
  have hr : Module.finrank (ULift.{u} (ZMod 2)) M = 1 := by
    apply (Nat.pow_right_injective (by decide : 1 < 2))
    exact hp.symm
  exact ⟨(LinearEquiv.ofFinrankEq _ _ (hr.trans (Module.finrank_self _).symm)).toModuleIso⟩



end GouWave3

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3BoundaryMod2
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace GouWave3
universe u

theorem exists_iso_open_mod2_of_projectiveLine_boundary
    [HasDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod 2)))]
    (T : Triangle (DerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod 2)))))
    (hT : T ∈ distTriang _)
    (s : T.obj₃ ⟶ T.obj₂) (hs : s ≫ T.mor₂ = 𝟙 _)
    (hP0 : Nat.card ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod 2))) 0).obj T.obj₂) = 2)
    (hZ0 : Nat.card ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod 2))) 0).obj T.obj₃) = 2)
    (hP2 : Nat.card ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod 2))) 2).obj T.obj₂) = 2)
    (hPvan : ∀ n : ℤ, n ≠ 0 → n ≠ 2 →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod 2))) n).obj T.obj₂))
    (hZ : ∀ n : ℤ, n ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod 2))) n).obj T.obj₃)) :
    Nonempty (T.obj₁ ≅ (DerivedCategory.singleFunctor (ModuleCat.{u + 1} (ULift.{u + 1} (ZMod 2))) 2).obj
      (ModuleCat.of (ULift.{u + 1} (ZMod 2)) (ULift.{u + 1} (ZMod 2)))) := by
  let A := ModuleCat.{u + 1} (ULift.{u + 1} (ZMod 2))
  let H := DerivedCategory.homologyFunctor A
  have hIso0 : IsIso ((H 0).map T.mor₂) := by
    have hsec : (H 0).map s ≫ (H 0).map T.mor₂ = 𝟙 _ := by
      rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id]
    have hsurj : Function.Surjective ((H 0).map T.mor₂) := by
      intro y
      refine ⟨((H 0).map s) y, ?_⟩
      have := congrArg (fun f : (H 0).obj T.obj₃ ⟶ (H 0).obj T.obj₃ => f y) hsec
      simpa using this
    have : Finite ((H 0).obj T.obj₂) := Nat.finite_of_card_ne_zero (by rw [hP0]; decide)
    have : Finite ((H 0).obj T.obj₃) := Nat.finite_of_card_ne_zero (by rw [hZ0]; decide)
    letI := Fintype.ofFinite ((H 0).obj T.obj₂)
    letI := Fintype.ofFinite ((H 0).obj T.obj₃)
    refine (ConcreteCategory.isIso_iff_bijective ((H 0).map T.mor₂)).mpr ?_
    exact (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨hsurj, by dsimp only [H, A]; rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hP0, hZ0]⟩
  have hvan : ∀ n : ℤ, n ≠ 2 → IsZero ((H n).obj T.obj₁) := by
    intro n hn2
    by_cases hn0 : n = 0
    · subst hn0
      exact isZero_homology_open_of_boundary_iso hT s hs 0 hIso0
    · haveI : IsIso ((H n).map T.mor₁) :=
        isIso_homology_open_of_boundary_zero hT s hs n (hZ n hn0)
      exact IsZero.of_iso (hPvan n hn0 hn2) (asIso ((H n).map T.mor₁))
  haveI : IsIso ((H 2).map T.mor₁) :=
    isIso_homology_open_of_boundary_zero hT s hs 2 (hZ 2 (by decide))
  have hcard2 : Nat.card ((H 2).obj T.obj₁) = 2 :=
    (Nat.card_congr ((forget A).mapIso (asIso ((H 2).map T.mor₁))).toEquiv).trans hP2
  obtain ⟨e2⟩ := exists_iso_mod2_of_card_two ((H 2).obj T.obj₁) hcard2
  exact exists_iso_single_of_homology_iso A T.obj₁ 2 _ hvan e2


end GouWave3

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3BoundaryRestriction
section
open CategoryTheory Limits
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale
universe u v
variable (A : Type v) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

theorem wave3_restriction_has_section {S P Z : Scheme.{u}}
    (p : P ⟶ S) (i : Z ⟶ P) [IsIso (i ≫ p)]
    (K : DerivedCategory (Sheaf S.smallEtaleTopology A)) :
    let b := (rightDerivedGlobalSections A P).map
      ((mapDerivedUpperStarLowerStarAdjunction A i).unit.app (D((p)^*[A]).obj K))
    ∃ a, a ≫ b = 𝟙 _ := by
  let G := rightDerivedGlobalSections A S
  let U := D((p)^*[A]).obj K
  let t := (mapDerivedUpperStarLowerStarAdjunction A i).unit.app U
  let η := (mapDerivedUpperStarLowerStarAdjunction A p).unit.app K
  let b := (rightDerivedGlobalSections A P).map t
  let l := rightDerivedLowerStarCompRightDerivedGlobalSectionsIso A p
  let r := rightDerivedLowerStarComp A i p
  have := isEquivalence_upperStar A (i ≫ p)
  have : (D((i ≫ p)^*[A])).IsEquivalence := Functor.isEquivalence_mapDerivedCategory _
  have hu : IsIso ((mapDerivedUpperStarLowerStarAdjunction A (i ≫ p)).unit.app K) :=
    inferInstance
  let c := Functor.mapDerivedCategoryNatIso (upperStarComp A i p) ≪≫
    (Functor.mapDerivedCategoryCompIso ((p)^*[A]) ((i)^*[A])).symm
  have hc := congrArg G.map (mapDerivedUpperStarLowerStarAdjunction_unit_comp A p i K)
  change G.map (((mapDerivedUpperStarLowerStarAdjunction A (i ≫ p)).unit.app K) ≫
    R((i ≫ p)_*[A]).map (c.hom.app K)) =
      G.map (η ≫ (R((p)_*[A])).map t ≫ r.hom.app _) at hc
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at hc
  have hcomp : IsIso (G.map η ≫ G.map ((R((p)_*[A])).map t)) := by
    let er := G.mapIso (r.app (D((i)^*[A]).obj U))
    have hh : (G.map η ≫ G.map ((R((p)_*[A])).map t)) ≫ er.hom =
        G.map ((mapDerivedUpperStarLowerStarAdjunction A (i ≫ p)).unit.app K) ≫
          G.map (R((i ≫ p)_*[A]).map (c.hom.app K)) := by
      change _ ≫ G.map (r.hom.app _) = _
      rw [Category.assoc]
      exact hc.symm
    have h := er.eq_comp_inv.mpr hh
    rw [h]
    change IsIso (_ ≫ er.inv)
    infer_instance
  have heq : (G.map η ≫ l.hom.app U) ≫ b =
      (G.map η ≫ G.map ((R((p)_*[A])).map t)) ≫ l.hom.app _ := by
    have hn := l.hom.naturality t
    simp only [Functor.comp_map] at hn
    rw [Category.assoc, Category.assoc]
    exact congrArg (G.map η ≫ ·) hn.symm
  have : IsIso ((G.map η ≫ l.hom.app U) ≫ b) := by rw [heq]; infer_instance
  exact ⟨inv ((G.map η ≫ l.hom.app U) ≫ b) ≫ (G.map η ≫ l.hom.app U), by
    change _ ≫ b = _
    rw [Category.assoc, IsIso.inv_hom_id]⟩


end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3AffineLineHcDirect
section
open CategoryTheory Limits Pretriangulated
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale
universe u

theorem wave3_affineLine_directImage_mod2 (k : Type u) [Field k] [IsAlgClosed k]
    (h₂ : (2 : k) ≠ 0) :
    let S := Spec (.of k)
    let c := wave3AffineLineCompactification S
    Nonempty ((rightDerivedLowerShriekOfCompactification
      (ModuleCat.{u+1} (Wave3Coeff.{u} 2)) c).obj
        (wave3ConstantSingle (AffineSpace (ULift.{u} (Fin 1)) S)) ≅
      (DerivedCategory.singleFunctor _ 2).obj (wave3ConstantModule S 2)) := by
  classical
  let S := Spec (.of k)
  let c := wave3AffineLineCompactification S
  let j := c.i
  let p := c.g
  let i := ProjectiveSpace.lineInfinityι S
  let A := ModuleCat.{u+1} (Wave3Coeff.{u} 2)
  let K := wave3ConstantSingle S
  let U := (D((p)^*[A])).obj K
  let Γ := rightDerivedGlobalSections A c.Z
  let Γs := rightDerivedGlobalSections A S
  let Γz := rightDerivedGlobalSections A (ProjectiveSpace.lineInfinity S)
  haveI hj : IsOpenImmersion j := c.isOpenImmersion
  haveI hic : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (ProjectiveSpace.lineInfinityι S))
  haveI hi : IsIso (i ≫ p) := (wave3AffineLine_boundary S).2
  obtain ⟨w, hw⟩ := @exists_distTriang_openClosed A _ _ _ _ _ _ j i hj hic _ _ _ _ _ (show Set.range i.base = (Set.range j.base)ᶜ from (wave3AffineLine_boundary S).1) U
  let T₀ := Triangle.mk ((derivedOpenImmersionLowerShriekUpperStarAdjunction A j).counit.app U)
    ((mapDerivedUpperStarLowerStarAdjunction A i).unit.app U) w
  let T := Γ.mapTriangle.obj T₀
  haveI : Γ.IsTriangulated := inferInstanceAs ((Sheaf.Γ c.Z.smallEtaleTopology A).rightDerivedFunctor.IsTriangulated)
  have hT : T ∈ distTriang _ := Γ.map_distinguished _ hw
  obtain ⟨s, hs⟩ := @wave3_restriction_has_section A _ _ _ _ _ _ p i hi K
  obtain ⟨eP₀, _⟩ := wave3AffineLine_projectiveLine S
  let eP : T.obj₂ ≅
      (rightDerivedGlobalSections A (ProjectiveLine S)).obj (wave3ConstantSingle (ProjectiveLine S)) :=
    Γ.mapIso (wave3_pullConstantSingle p) ≪≫ wave3_Γ_constantSingle_of_iso eP₀
  let eZ : T.obj₃ ≅ (DerivedCategory.singleFunctor A 0).obj (ModuleCat.of _ (Wave3Coeff.{u} 2)) :=
    (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso A i).app _ ≪≫
      Γz.mapIso ((D((i)^*[A])).mapIso (wave3_pullConstantSingle p) ≪≫ wave3_pullConstantSingle i) ≪≫
      wave3_Γ_constantSingle_of_iso (@asIso _ _ _ _ (i ≫ p) hi) ≪≫ wave3_Γ_point_constantSingle k
  let H := DerivedCategory.homologyFunctor A
  have hP (n : ℕ) : Nat.card ((H (n : ℤ)).obj T.obj₂) =
      Nat.card (Sheaf.H ((ProjectiveLine S).constantZMod 2) n) :=
    (Nat.card_congr ((forget A).mapIso ((H _).mapIso eP)).toEquiv).trans
      (wave3_card_cohomology_constantZMod (ProjectiveLine S) 2 n)
  have hZ0 : Nat.card ((H 0).obj T.obj₃) = 2 := by
    rw [Nat.card_congr ((forget A).mapIso ((H 0).mapIso eZ ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).app _)).toEquiv]
    change Nat.card (Wave3Coeff.{u} 2) = 2
    simp [Wave3Coeff]
  have hZ (n : ℤ) (hn : n ≠ 0) : IsZero ((H n).obj T.obj₃) := by
    apply IsZero.of_iso _ ((H n).mapIso eZ)
    rcases lt_or_gt_of_ne hn with h | h
    · exact (DerivedCategory.isGE_iff _ 0).1 inferInstance _ h
    · exact (DerivedCategory.isLE_iff _ 0).1 inferInstance _ h
  have hBetti := wave3_projectiveLine_mod2_card k h₂
  have hP0 : Nat.card ((H 0).obj T.obj₂) = 2 := (hP 0).trans hBetti.1
  have hP2 : Nat.card ((H 2).obj T.obj₂) = 2 := (hP 2).trans hBetti.2.2.1
  have hPvan (n : ℤ) (h0 : n ≠ 0) (h2 : n ≠ 2) : IsZero ((H n).obj T.obj₂) := by
    by_cases hn : n < 0
    · apply IsZero.of_iso _ ((H n).mapIso eP)
      have hg : ((rightDerivedGlobalSections A (ProjectiveLine S)).obj
        (wave3ConstantSingle (ProjectiveLine S))).IsGE 0 :=
        (Sheaf.Γ _ _).isGE_rightDerivedFunctor_obj_singleFunctor _
      exact (DerivedCategory.isGE_iff _ 0).1 hg _ hn
    · have hnat : ↑n.toNat = n := Int.toNat_of_nonneg (by omega)
      have hcard := hP n.toNat
      rw [hnat] at hcard
      apply ModuleCat.isZero_iff_subsingleton.mpr
      apply (Nat.card_eq_one_iff_unique.mp _).1
      rw [hcard]
      by_cases h1 : n.toNat = 1
      · rw [h1]
        exact hBetti.2.1
      · exact hBetti.2.2.2 _ (by omega)
  obtain ⟨e1⟩ := GouWave3.exists_iso_open_mod2_of_projectiveLine_boundary T hT s hs
    hP0 hZ0 hP2 hPvan hZ
  let V := (rightDerivedLowerShriekOfCompactification A c).obj
    (wave3ConstantSingle (AffineSpace (ULift.{u} (Fin 1)) S))
  let eV : Γs.obj V ≅ T.obj₁ :=
    ((rightDerivedLowerStarCompRightDerivedGlobalSectionsIso A p).app _) ≪≫
    Γ.mapIso ((D((j)_!open[A])).mapIso
      ((wave3_pullConstantSingle p |> (D((j)^*[A])).mapIso) ≪≫
        wave3_pullConstantSingle j).symm)
  let eTarget : Γs.obj ((DerivedCategory.singleFunctor _ 2).obj (wave3ConstantModule S 2)) ≅
      (DerivedCategory.singleFunctor A 2).obj (ModuleCat.of _ (Wave3Coeff.{u} 2)) :=
    let F := constantSheaf S.smallEtaleTopology A
    (rightDerivedGlobalSectionsIsoMapDerivedCategoryInv _ S).app _ ≪≫
      (F.inv.mapDerivedCategorySingleFunctor 2).app _ ≪≫
      (DerivedCategory.singleFunctor _ 2).mapIso (F.asEquivalence.unitIso.app _).symm
  have : Γs.IsEquivalence := isEquivalence_rightDerivedGlobalSections_of_isSepClosed
  exact ⟨Γs.preimageIso (eV ≪≫ e1 ≪≫ eTarget.symm)⟩


end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3AffineLineShift
section
open CategoryTheory Limits
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale
universe u

instance wave3_affineLine_hasCompactification (S : Scheme.{u}) :
    HasCompactification (AffineSpace (ULift.{u} (Fin 1)) S ↘ S) :=
  ⟨⟨wave3AffineLineCompactification S⟩⟩




theorem wave3_affineLine_lowerShriek_mod2 (k : Type u) [Field k] [IsAlgClosed k]
    (h₂ : (2 : k) ≠ 0) :
    let S := Spec (.of k)
    let X := AffineSpace (ULift.{u} (Fin 1)) S
    Nonempty ((R((X ↘ S))_![ModuleCat.{u+1} (Wave3Coeff.{u} 2)]).obj
      (wave3ConstantSingle X) ≅ (wave3ConstantSingle S)⟦(-2 : ℤ)⟧) := by
  obtain ⟨e⟩ := wave3_affineLine_directImage_mod2 k h₂
  exact ⟨(rightDerivedLowerShriekIso (Wave3Coeff.{u} 2)
    (wave3AffineLineCompactification (Spec (.of k)))).symm.app _ ≪≫ e ≪≫
    ((DerivedCategory.singleFunctors _).shiftIso (-2) 2 0 (by decide)).symm.app _⟩


end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3AffineLineUnit
section
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale
universe u


theorem wave3_affineLine_lowerShriek_unit_mod2 (k : Type u) [Field k] [IsAlgClosed k]
    (h₂ : (2 : k) ≠ 0) :
    let S := Spec (.of k)
    let X := AffineSpace (ULift.{u} (Fin 1)) S
    let A := ModuleCat.{u+1} (Wave3Coeff.{u} 2)
    Nonempty ((R((X ↘ S))_![A]).obj (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) X)) ≅
      (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) S))⟦(-2 : ℤ)⟧) := by
  let S := Spec (.of k)
  let X := AffineSpace (ULift.{u} (Fin 1)) S
  let A := ModuleCat.{u+1} (Wave3Coeff.{u} 2)
  obtain ⟨e⟩ := wave3_affineLine_lowerShriek_mod2 k h₂
  exact ⟨(R((X ↘ S))_![A]).mapIso (unitIsoSingleFunctorConstantSheaf (Wave3Coeff.{u} 2) X) ≪≫
      e ≪≫ (shiftFunctor _ (-2 : ℤ)).mapIso
        (unitIsoSingleFunctorConstantSheaf (Wave3Coeff.{u} 2) S).symm⟩


end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3AffineSpaceShift
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

universe u

private lemma isAddTorsion_wave3Coeff2 : IsAddTorsion (Wave3Coeff.{u} 2) :=
  isAddTorsion_of_finite





theorem wave3_affineLine_lowerShriek_unit_over_mod2
    (k : Type u) [Field k] [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) :
    let X := AffineSpace (ULift.{u} (Fin 1)) Y
    Nonempty ((R((X ↘ Y))_![ModuleCat.{u + 1} (Wave3Coeff.{u} 2)]).obj
        (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) X)) ≅
      (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) Y))⟦(-2 : ℤ)⟧) := by
  let S := Spec (.of k)
  let X₀ := AffineSpace (ULift.{u} (Fin 1)) S
  let X := AffineSpace (ULift.{u} (Fin 1)) Y
  let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
  let f : X₀ ⟶ S := X₀ ↘ S
  let f' : X ⟶ Y := X ↘ Y
  let g' : X ⟶ X₀ := AffineSpace.map (ULift.{u} (Fin 1)) g
  have sq : IsPullback g' f' f g := AffineSpace.isPullback_map (n := ULift.{u} (Fin 1)) g
  let c : Compactification f := HasCompactification.compactification f
  have : IsProper c.g := c.isProper
  have : IsIso (derivedBaseChangeMap A (IsPullback.of_hasPullback c.g g).toCommSq) :=
    isIso_derivedBaseChangeMap_of_isProper_of_isAddTorsion_ring (Wave3Coeff.{u} 2)
      isAddTorsion_wave3Coeff2 (IsPullback.of_hasPullback c.g g)
  have hbc : IsIso (rightDerivedLowerShriekOfCompactificationBaseChangeMap A sq c) :=
    isIso_rightDerivedLowerShriekOfCompactificationBaseChangeMap A sq c
  let bc : R(f)_![A] ⋙ L((g)^*[A]) ≅ L((g')^*[A]) ⋙ R(f')_![A] :=
    @asIso _ _ _ _ (rightDerivedLowerShriekOfCompactificationBaseChangeMap A sq c) hbc ≪≫
      Functor.isoWhiskerLeft L((g')^*[A]) (rightDerivedLowerShriekIso (Wave3Coeff.{u} 2) _)
  obtain ⟨e₀⟩ := wave3_affineLine_lowerShriek_unit_mod2 k h₂
  let e₁ : (R(f')_![A]).obj (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) X)) ≅
      (R(f')_![A]).obj ((L((g')^*[A])).obj (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) X₀))) :=
    (R(f')_![A]).mapIso (leftDerivedUpperStarUnitIso A g').symm
  let e₂ : (R(f')_![A]).obj ((L((g')^*[A])).obj
        (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) X₀))) ≅
      (L((g)^*[A])).obj ((R(f)_![A]).obj (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) X₀))) :=
    (bc.app _).symm
  let e₃ : (L((g)^*[A])).obj ((R(f)_![A]).obj
        (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) X₀))) ≅
      (L((g)^*[A])).obj ((𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) S))⟦(-2 : ℤ)⟧) :=
    (L((g)^*[A])).mapIso e₀
  let e₄ : (L((g)^*[A])).obj ((𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) S))⟦(-2 : ℤ)⟧) ≅
      ((L((g)^*[A])).obj (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) S)))⟦(-2 : ℤ)⟧ :=
    ((L((g)^*[A])).commShiftIso (-2 : ℤ)).app _
  let e₅ : ((L((g)^*[A])).obj (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) S)))⟦(-2 : ℤ)⟧ ≅
      (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) Y))⟦(-2 : ℤ)⟧ :=
    (shiftFunctor _ (-2 : ℤ)).mapIso (leftDerivedUpperStarUnitIso A g)
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ e₅⟩





theorem wave3_affineLine_lowerShriek_pullback_mod2
    (k : Type u) [Field k] [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) :
    let X := AffineSpace (ULift.{u} (Fin 1)) Y
    let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
    Nonempty (L((X ↘ Y)^*[A]) ⋙ R((X ↘ Y))_![A] ≅ shiftFunctor _ (-2 : ℤ)) := by
  let X := AffineSpace (ULift.{u} (Fin 1)) Y
  let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
  let f : X ⟶ Y := X ↘ Y
  obtain ⟨eu⟩ := wave3_affineLine_lowerShriek_unit_over_mod2 k h₂ g
  obtain ⟨ep⟩ := nonempty_iso_derivedTensor_obj_rightDerivedLowerShriek A f
    (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) X))
    (fun L ↦ hasProjectionFormula_of_finite (Wave3Coeff.{u} 2) f _ L)
  obtain ⟨eflip⟩ := nonempty_iso_derivedTensor_flip A Y
  let eL : L((f)^*[A]) ⋙ R(f)_![A] ≅
      L((f)^*[A]) ⋙ (derivedTensor A X).obj
        (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) X)) ⋙ R(f)_![A] :=
    Functor.isoWhiskerLeft L((f)^*[A])
      ((Functor.leftUnitor R(f)_![A]).symm ≪≫
        Functor.isoWhiskerRight (derivedTensorLeftUnitorNatIso A X).symm R(f)_![A])
  let eR : (derivedTensor A Y).obj ((R(f)_![A]).obj
        (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) X))) ≅ shiftFunctor _ (-2 : ℤ) :=
    (derivedTensor A Y).mapIso eu ≪≫
      eflip.app ((𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) Y))⟦(-2 : ℤ)⟧) ≪≫
      derivedTensorRightShiftIso A (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) Y)) (-2 : ℤ) ≪≫
      Functor.isoWhiskerRight
        (eflip.app (𝟙_ (DerivedCategoryModule (Wave3Coeff.{u} 2) Y))).symm
        (shiftFunctor _ (-2 : ℤ)) ≪≫
      Functor.isoWhiskerRight (derivedTensorLeftUnitorNatIso A Y) (shiftFunctor _ (-2 : ℤ)) ≪≫
      Functor.leftUnitor (shiftFunctor _ (-2 : ℤ))
  exact ⟨eL ≪≫ ep.symm ≪≫ eR⟩




noncomputable def iterAffineLine (Y : Scheme.{u}) : ℕ → Scheme.{u}
  | 0 => Y
  | r + 1 => AffineSpace (ULift.{u} (Fin 1)) (iterAffineLine Y r)


noncomputable def iterAffineLineProj (Y : Scheme.{u}) :
    (r : ℕ) → iterAffineLine Y r ⟶ Y
  | 0 => 𝟙 Y
  | r + 1 => (AffineSpace (ULift.{u} (Fin 1)) (iterAffineLine Y r) ↘ iterAffineLine Y r) ≫
      iterAffineLineProj Y r


noncomputable def iterAffineLineCompactification (Y : Scheme.{u}) :
    (r : ℕ) → Compactification (iterAffineLineProj Y r)
  | 0 => Compactification.ofIsProper (𝟙 Y)
  | r + 1 =>
    let cr := iterAffineLineCompactification Y r
    let ji : AffineSpace (ULift.{u} (Fin 1)) (iterAffineLine Y r) ⟶
        ProjectiveSpace (Option (ULift.{u} (Fin 1))) (iterAffineLine Y r) :=
      AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) (iterAffineLine Y r)
    let j₂ := ProjectiveSpace.map (Option (ULift.{u} (Fin 1))) cr.i
    haveI hjiOpen : IsOpenImmersion ji := inferInstanceAs
      (IsOpenImmersion (AffineSpace.toRelativeProjectiveSpace (ULift.{u} (Fin 1)) (iterAffineLine Y r)))
    have hji : ji ≫ (ProjectiveSpace (Option (ULift.{u} (Fin 1))) (iterAffineLine Y r) ↘
        iterAffineLine Y r) = (AffineSpace (ULift.{u} (Fin 1)) (iterAffineLine Y r) ↘
          iterAffineLine Y r) :=
      AffineSpace.toRelativeProjectiveSpace_over (ULift.{u} (Fin 1)) (iterAffineLine Y r)
    have hj₂ : j₂ ≫ (ProjectiveSpace (Option (ULift.{u} (Fin 1))) cr.Z ↘ cr.Z) =
        (ProjectiveSpace (Option (ULift.{u} (Fin 1))) (iterAffineLine Y r) ↘
          iterAffineLine Y r) ≫ cr.i :=
      ProjectiveSpace.map_over (Option (ULift.{u} (Fin 1))) cr.i
    haveI : IsOpenImmersion cr.i := cr.isOpenImmersion
    haveI hj₂Open : IsOpenImmersion j₂ :=
      MorphismProperty.of_isPullback
        (ProjectiveSpace.isPullback_map (Option (ULift.{u} (Fin 1))) cr.i).flip inferInstance
    haveI : IsProper cr.g := cr.isProper
    { Z := ProjectiveSpace (Option (ULift.{u} (Fin 1))) cr.Z
      i := ji ≫ j₂
      g := (ProjectiveSpace (Option (ULift.{u} (Fin 1))) cr.Z ↘ cr.Z) ≫ cr.g
      comm := by
        change (AffineSpace (ULift.{u} (Fin 1)) (iterAffineLine Y r) ↘ iterAffineLine Y r) ≫
            iterAffineLineProj Y r =
          (ji ≫ j₂) ≫ (ProjectiveSpace (Option (ULift.{u} (Fin 1))) cr.Z ↘ cr.Z) ≫ cr.g
        rw [Category.assoc, ← Category.assoc j₂, hj₂, Category.assoc, ← Category.assoc ji, hji, ← cr.comm]
      isProper := inferInstance
      isOpenImmersion := @IsOpenImmersion.comp _ _ _ ji j₂ hjiOpen hj₂Open }

instance hasCompactification_iterAffineLineProj (Y : Scheme.{u}) (r : ℕ) :
    HasCompactification (iterAffineLineProj Y r) :=
  ⟨⟨iterAffineLineCompactification Y r⟩⟩


private noncomputable def wave3_leftDerivedUpperStar_id_iso (Y : Scheme.{u}) :
    let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
    L((𝟙 Y)^*[A]) ≅ 𝟭 _ :=
  let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
  (derivedUpperStarLowerStarAdjunction A (𝟙 Y)).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight (rightDerivedLowerStarIdIso (Wave3Coeff.{u} 2) Y).symm)


private theorem wave3_id_lowerShriek_pullback_mod2 (Y : Scheme.{u}) :
    let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
    Nonempty (L((𝟙 Y)^*[A]) ⋙ R(𝟙 Y)_![A] ≅ 𝟭 _) := by
  let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
  let c₀ : Compactification (𝟙 Y) := Compactification.ofIsProper (𝟙 Y)
  let e₁ : R(𝟙 Y)_![A] ≅ Rf_!(c₀)[A] := (rightDerivedLowerShriekIso (Wave3Coeff.{u} 2) c₀).symm
  let e₂ : Rf_!(c₀)[A] ≅ 𝟭 _ :=
    Functor.isoWhiskerRight (mapDerivedCategoryOpenImmersionLowerShriekId A Y) _ ≪≫
      Functor.leftUnitor _ ≪≫ rightDerivedLowerStarIdIso (Wave3Coeff.{u} 2) Y
  let e₃ : L((𝟙 Y)^*[A]) ≅ 𝟭 _ := wave3_leftDerivedUpperStar_id_iso Y
  exact ⟨Functor.isoWhiskerRight e₃ _ ≪≫ Functor.leftUnitor _ ≪≫ e₁ ≪≫ e₂⟩


private theorem wave3_iso_lowerShriek_pullback_mod2 {X Z : Scheme.{u}} (e : X ≅ Z)
    [HasCompactification e.hom] :
    let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
    Nonempty (L((e.hom)^*[A]) ⋙ R(e.hom)_![A] ≅ 𝟭 _) := by
  let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
  have : IsProper e.hom := inferInstance
  let c₀ : Compactification e.hom := Compactification.ofIsProper e.hom
  let e₁ : R(e.hom)_![A] ≅ R((e.hom)_*[A]) :=
    (rightDerivedLowerShriekIso (Wave3Coeff.{u} 2) c₀).symm ≪≫
      Functor.isoWhiskerRight (mapDerivedCategoryOpenImmersionLowerShriekId A X) _ ≪≫
      Functor.leftUnitor _
  let adj := derivedUpperStarLowerStarAdjunction A e.hom
  let isoLR : L((e.hom)^*[A]) ⋙ L((e.inv)^*[A]) ≅ 𝟭 _ :=
    (leftDerivedUpperStarComp A e.inv e.hom (𝟙 Z) e.inv_hom_id.symm).symm ≪≫
      wave3_leftDerivedUpperStar_id_iso Z
  let isoRL : L((e.inv)^*[A]) ⋙ L((e.hom)^*[A]) ≅ 𝟭 _ :=
    (leftDerivedUpperStarComp A e.hom e.inv (𝟙 X) e.hom_inv_id.symm).symm ≪≫
      wave3_leftDerivedUpperStar_id_iso X
  let eqv : DerivedCategory (Sheaf Z.smallEtaleTopology A) ≌
      DerivedCategory (Sheaf X.smallEtaleTopology A) :=
    CategoryTheory.Equivalence.mk L((e.hom)^*[A]) L((e.inv)^*[A]) isoLR.symm isoRL
  let e₂ : L((e.hom)^*[A]) ⋙ R((e.hom)_*[A]) ≅ L((e.hom)^*[A]) ⋙ L((e.inv)^*[A]) :=
    Functor.isoWhiskerLeft L((e.hom)^*[A]) (adj.rightAdjointUniq eqv.toAdjunction)
  exact ⟨Functor.isoWhiskerLeft L((e.hom)^*[A]) e₁ ≪≫ e₂ ≪≫ isoLR⟩




theorem wave3_iterAffineLine_lowerShriek_pullback_mod2
    (k : Type u) [Field k] [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (r : ℕ) :
    let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
    Nonempty (L((iterAffineLineProj Y r)^*[A]) ⋙ R(iterAffineLineProj Y r)_![A] ≅
      shiftFunctor _ (-2 * (r : ℤ))) := by
  let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
  induction r with
  | zero =>
    obtain ⟨eid⟩ := wave3_id_lowerShriek_pullback_mod2 Y
    exact ⟨eid ≪≫ (shiftFunctorZero _ ℤ).symm ≪≫ eqToIso (by congr 1)⟩
  | succ r ih =>
    obtain ⟨er⟩ := ih
    let Z := iterAffineLine Y r
    let f : AffineSpace (ULift.{u} (Fin 1)) Z ⟶ Z := AffineSpace (ULift.{u} (Fin 1)) Z ↘ Z
    let p : Z ⟶ Y := iterAffineLineProj Y r
    have : HasCompactification (f ≫ p) := hasCompactification_iterAffineLineProj Y (r + 1)
    obtain ⟨e1⟩ := wave3_affineLine_lowerShriek_pullback_mod2 k h₂ (p ≫ g)
    obtain ⟨ecomp⟩ := nonempty_iso_rightDerivedLowerShriek_comp (Wave3Coeff.{u} 2) f p
    let step1 : L((f ≫ p)^*[A]) ⋙ R(f ≫ p)_![A] ≅
        L((p)^*[A]) ⋙ (L((f)^*[A]) ⋙ R(f)_![A]) ⋙ R(p)_![A] :=
      Functor.isoWhiskerRight (leftDerivedUpperStarComp A f p (f ≫ p) rfl) _ ≪≫
        Functor.isoWhiskerLeft _ ecomp ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft L((p)^*[A]) (Functor.associator _ _ _).symm
    let step2 : L((p)^*[A]) ⋙ (L((f)^*[A]) ⋙ R(f)_![A]) ⋙ R(p)_![A] ≅
        L((p)^*[A]) ⋙ shiftFunctor _ (-2 : ℤ) ⋙ R(p)_![A] :=
      Functor.isoWhiskerLeft L((p)^*[A]) (Functor.isoWhiskerRight e1 R(p)_![A])
    let step3 : L((p)^*[A]) ⋙ shiftFunctor _ (-2 : ℤ) ⋙ R(p)_![A] ≅
        (L((p)^*[A]) ⋙ R(p)_![A]) ⋙ shiftFunctor _ (-2 : ℤ) :=
      Functor.isoWhiskerLeft L((p)^*[A]) ((R(p)_![A]).commShiftIso (-2 : ℤ)) ≪≫
        (Functor.associator _ _ _).symm
    let step4 : (L((p)^*[A]) ⋙ R(p)_![A]) ⋙ shiftFunctor _ (-2 : ℤ) ≅
        shiftFunctor _ (-2 * ((r + 1 : ℕ) : ℤ)) :=
      Functor.isoWhiskerRight er (shiftFunctor _ (-2 : ℤ)) ≪≫
        (shiftFunctorAdd' _ (-2 * (r : ℤ)) (-2 : ℤ) (-2 * ((r + 1 : ℕ) : ℤ)) (by omega)).symm
    exact ⟨step1 ≪≫ step2 ≪≫ step3 ≪≫ step4⟩




theorem wave3_affineSpace_lowerShriek_pullback_of_iso_mod2
    (k : Type u) [Field k] [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    {X Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (p : X ⟶ Y) [HasCompactification p]
    (r : ℕ) (eX : X ≅ iterAffineLine Y r) (heX : eX.hom ≫ iterAffineLineProj Y r = p) :
    let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
    Nonempty (L((p)^*[A]) ⋙ R(p)_![A] ≅ shiftFunctor _ (-2 * (r : ℤ))) := by
  let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
  subst heX
  have : IsProper eX.hom := inferInstance
  obtain ⟨eiso⟩ := wave3_iso_lowerShriek_pullback_mod2 eX
  obtain ⟨er⟩ := wave3_iterAffineLine_lowerShriek_pullback_mod2 k h₂ g r
  obtain ⟨ecomp⟩ := nonempty_iso_rightDerivedLowerShriek_comp (Wave3Coeff.{u} 2)
    eX.hom (iterAffineLineProj Y r)
  let step1 : L((eX.hom ≫ iterAffineLineProj Y r)^*[A]) ⋙
        R(eX.hom ≫ iterAffineLineProj Y r)_![A] ≅
      L((iterAffineLineProj Y r)^*[A]) ⋙ (L((eX.hom)^*[A]) ⋙ R(eX.hom)_![A]) ⋙
        R(iterAffineLineProj Y r)_![A] :=
    Functor.isoWhiskerRight (leftDerivedUpperStarComp A eX.hom (iterAffineLineProj Y r) _ rfl) _ ≪≫
      Functor.isoWhiskerLeft _ ecomp ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm
  let step2 : L((iterAffineLineProj Y r)^*[A]) ⋙ (L((eX.hom)^*[A]) ⋙ R(eX.hom)_![A]) ⋙
        R(iterAffineLineProj Y r)_![A] ≅
      L((iterAffineLineProj Y r)^*[A]) ⋙ R(iterAffineLineProj Y r)_![A] :=
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight eiso _ ≪≫ Functor.leftUnitor _)
  exact ⟨step1 ≪≫ step2 ≪≫ er⟩






theorem wave3_lowerShriek_pullback_shift_of_iso_mod2
    (k : Type u) [Field k] [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    {X Y S : Scheme.{u}} (g : Y ⟶ Spec (.of k))
    (f0 : Y ⟶ S) (fW : X ⟶ S) (p : X ⟶ Y)
    [HasCompactification f0] [HasCompactification fW] [HasCompactification p]
    (hpf : p ≫ f0 = fW)
    (r : ℕ) (eX : X ≅ iterAffineLine Y r) (heX : eX.hom ≫ iterAffineLineProj Y r = p) :
    let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
    Nonempty (R(f0)_![A] ≅ L((p)^*[A]) ⋙ R(fW)_![A] ⋙ shiftFunctor _ (2 * (r : ℤ))) := by
  let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
  subst hpf
  obtain ⟨ep⟩ := wave3_affineSpace_lowerShriek_pullback_of_iso_mod2 k h₂ g p r eX heX
  obtain ⟨ecomp⟩ := nonempty_iso_rightDerivedLowerShriek_comp (Wave3Coeff.{u} 2) p f0
  let s1 : L((p)^*[A]) ⋙ R(p ≫ f0)_![A] ≅ R(f0)_![A] ⋙ shiftFunctor _ (-2 * (r : ℤ)) :=
    Functor.isoWhiskerLeft L((p)^*[A]) ecomp ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ep R(f0)_![A] ≪≫
      (R(f0)_![A]).commShiftIso (-2 * (r : ℤ))
  let s2 : R(f0)_![A] ≅ R(f0)_![A] ⋙ shiftFunctor _ (-2 * (r : ℤ)) ⋙ shiftFunctor _ (2 * (r : ℤ)) :=
    (Functor.rightUnitor R(f0)_![A]).symm ≪≫
      Functor.isoWhiskerLeft R(f0)_![A]
        ((shiftFunctorAdd' _ (-2 * (r : ℤ)) (2 * (r : ℤ)) 0 (by omega)).symm ≪≫
          shiftFunctorZero _ ℤ).symm
  exact ⟨s2 ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight s1.symm (shiftFunctor _ (2 * (r : ℤ))) ≪≫
    Functor.associator _ _ _⟩



theorem wave3_compactlySupported_pullback_shift_of_iso_mod2
    (k : Type u) [Field k] [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    {X Y S : Scheme.{u}} (g : Y ⟶ Spec (.of k))
    (f0 : Y ⟶ S) (fW : X ⟶ S) (p : X ⟶ Y)
    [HasCompactification f0] [HasCompactification fW] [HasCompactification p]
    (hpf : p ≫ f0 = fW)
    (r : ℕ) (eX : X ≅ iterAffineLine Y r) (heX : eX.hom ≫ iterAffineLineProj Y r = p) :
    let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
    Nonempty (compactlySupportedGlobalSections A f0 ≅
      D((p)^*[A]) ⋙ compactlySupportedGlobalSections A fW ⋙ shiftFunctor _ (2 * (r : ℤ))) := by
  let A := ModuleCat.{u + 1} (Wave3Coeff.{u} 2)
  obtain ⟨ef⟩ := wave3_lowerShriek_pullback_shift_of_iso_mod2 k h₂ g f0 fW p hpf r eX heX
  let Γ := rightDerivedGlobalSections A S
  let e1 : compactlySupportedGlobalSections A f0 ≅
      (L((p)^*[A]) ⋙ R(fW)_![A] ⋙ shiftFunctor _ (2 * (r : ℤ))) ⋙ Γ :=
    Functor.isoWhiskerRight ef Γ
  let e2 : (L((p)^*[A]) ⋙ R(fW)_![A] ⋙ shiftFunctor _ (2 * (r : ℤ))) ⋙ Γ ≅
      D((p)^*[A]) ⋙ compactlySupportedGlobalSections A fW ⋙ shiftFunctor _ (2 * (r : ℤ)) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerRight (leftDerivedUpperStarIsoMapDerivedCategory A p) _ ≪≫
      Functor.isoWhiskerLeft D((p)^*[A])
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft R(fW)_![A] (Γ.commShiftIso (2 * (r : ℤ))) ≪≫
          (Functor.associator _ _ _).symm)
  exact ⟨e1 ≪≫ e2⟩








end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3AffineLineRelative
section
open CategoryTheory Limits AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale
universe u

theorem wave3_affineLine_relative_shift_mod2 (k : Type u) [Field k] [IsAlgClosed k]
    (h₂ : (2 : k) ≠ 0) {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) :
    let f := AffineSpace (ULift.{u} (Fin 1)) Y ↘ Y
    let A := ModuleCat.{u+1} (Wave3Coeff.{u} 2)
    Nonempty (L((f)^*[A]) ⋙ R(f)_![A] ≅
      shiftFunctor (DerivedCategoryModule (Wave3Coeff.{u} 2) Y) (-2 : ℤ)) :=
  wave3_affineLine_lowerShriek_pullback_mod2 k h₂ g


end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3ShiftCompose
section
open CategoryTheory Limits
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale
universe u
variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]


theorem wave3_projection_shift_compose {X Y Z : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ Z)
    [HasCompactification p] [HasCompactification q] [HasCompactification (p ≫ q)]
    (n m : ℤ)
    (e : L((p)^*[ModuleCat.{u+1} Λ]) ⋙ R(p)_![ModuleCat.{u+1} Λ] ≅
      shiftFunctor (DerivedCategoryModule Λ Y) n)
    (f : L((q)^*[ModuleCat.{u+1} Λ]) ⋙ R(q)_![ModuleCat.{u+1} Λ] ≅
      shiftFunctor (DerivedCategoryModule Λ Z) m) :
    Nonempty (L((p ≫ q)^*[ModuleCat.{u+1} Λ]) ⋙ R(p ≫ q)_![ModuleCat.{u+1} Λ] ≅
      shiftFunctor (DerivedCategoryModule Λ Z) (n + m)) := by
  let A := ModuleCat.{u+1} Λ
  let P := L((p)^*[A])
  let Q := L((q)^*[A])
  let U := R(p)_![A]
  let V := R(q)_![A]
  let T := shiftFunctor (DerivedCategoryModule Λ Z) n
  obtain ⟨c⟩ := nonempty_iso_rightDerivedLowerShriek_comp Λ p q
  have hV : V.CommShift ℤ := inferInstanceAs ((R(q)_![A]).CommShift ℤ)
  exact ⟨Functor.isoWhiskerRight (leftDerivedUpperStarComp A p q) _ ≪≫
    Functor.isoWhiskerLeft (Q ⋙ P) c ≪≫
    Functor.associator Q P (U ⋙ V) ≪≫
    Functor.isoWhiskerLeft Q ((Functor.associator P U V).symm ≪≫
      Functor.isoWhiskerRight e V ≪≫ V.commShiftIso n) ≪≫
    (Functor.associator Q V T).symm ≪≫
    Functor.isoWhiskerRight f T ≪≫
    (shiftFunctorAdd (DerivedCategoryModule Λ Z) m n).symm ≪≫
    eqToIso (by rw [add_comm m n])⟩


end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3AffineSpaceRelative
section
open CategoryTheory Limits
open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale
universe u

private theorem wave3_projection_shift_iso (Λ : Type (u + 1)) [CommRing Λ]
    {X Y : Scheme.{u}} (p : X ⟶ Y) [IsIso p] [HasCompactification p] :
    Nonempty (L((p)^*[ModuleCat.{u+1} Λ]) ⋙ R(p)_![ModuleCat.{u+1} Λ] ≅
      shiftFunctor (DerivedCategoryModule Λ Y) (0 : ℤ)) := by
  let A := ModuleCat.{u+1} Λ
  have := isEquivalence_upperStar A p
  have : (D((p)^*[A])).IsEquivalence := Functor.isEquivalence_mapDerivedCategory _
  let adj := mapDerivedUpperStarLowerStarAdjunction A p
  have hu : IsIso adj.unit := adj.unit_isIso_of_L_fully_faithful
  exact ⟨Functor.isoWhiskerRight (leftDerivedUpperStarIsoMapDerivedCategory A p) _ ≪≫
    Functor.isoWhiskerLeft _ (rightDerivedLowerShriekIsoRightDerivedLowerStar A p) ≪≫
    (asIso adj.unit).symm ≪≫ (shiftFunctorZero _ ℤ).symm⟩

private theorem wave3_projection_shift_of_eq (Λ : Type (u + 1)) [CommRing Λ]
    {X Y : Scheme.{u}} {p q : X ⟶ Y} [HasCompactification p] [HasCompactification q]
    (h : p = q) {n : ℤ}
    (e : Nonempty (L((p)^*[ModuleCat.{u+1} Λ]) ⋙ R(p)_![ModuleCat.{u+1} Λ] ≅
      shiftFunctor (DerivedCategoryModule Λ Y) n)) :
    Nonempty (L((q)^*[ModuleCat.{u+1} Λ]) ⋙ R(q)_![ModuleCat.{u+1} Λ] ≅
      shiftFunctor (DerivedCategoryModule Λ Y) n) := by
  subst q
  exact e



theorem wave3_affineSpace_relative_shift_mod2
    (k : Type u) [Field k] [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (r : ℕ) :
    let p := AffineSpace (ULift.{u} (Fin r)) Y ↘ Y
    let Λ := Wave3Coeff.{u} 2
    Nonempty (L((p)^*[ModuleCat.{u+1} Λ]) ⋙ R(p)_![ModuleCat.{u+1} Λ] ≅
      shiftFunctor (DerivedCategoryModule Λ Y) (-(2 * (r : ℤ)))) := by
  let Λ := Wave3Coeff.{u} 2
  induction r with
  | zero =>
    simpa using wave3_projection_shift_iso Λ (AffineSpace (ULift.{u} (Fin 0)) Y ↘ Y)
  | succ r ih =>
    let X := AffineSpace (ULift.{u} (Fin r)) Y
    let T := AffineSpace (ULift.{u} (Fin (r + 1))) Y
    let W := AffineSpace (ULift.{u} (Fin 1)) X
    let φ : T ≅ W :=
      AffineSpace.reindexIso Y ((Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
        (finSumFinEquiv.trans Equiv.ulift.symm)) ≪≫ AffineSpace.sumIso Y
    let p := X ↘ Y
    let q := W ↘ X
    let a := T ↘ Y
    have h : (φ.hom ≫ q) ≫ p = a := by
      dsimp only [φ, q, p, a]
      rw [Category.assoc, Iso.trans_hom, Category.assoc, AffineSpace.sumIso_hom_over_over,
        AffineSpace.reindexIso_hom, AffineSpace.reindex_over]
    letI : HasCompactification (φ.hom ≫ q) := HasCompactification.comp_of_isOpenImmersion q φ.hom
    letI : HasCompactification ((φ.hom ≫ q) ≫ p) := HasCompactification.of_eq h.symm
    obtain ⟨e₀⟩ := wave3_projection_shift_iso Λ φ.hom
    obtain ⟨e₁⟩ := wave3_affineLine_relative_shift_mod2 k h₂ (p ≫ g)
    obtain ⟨e₂⟩ := ih
    obtain ⟨e⟩ := wave3_projection_shift_compose Λ φ.hom q 0 (-2) e₀ e₁
    have f := wave3_projection_shift_compose Λ (φ.hom ≫ q) p (0 + -2)
      (-(2 * (r : ℤ))) e e₂
    have hr : 0 + (-2 : ℤ) + -(2 * (r : ℤ)) = -(2 * ((r + 1 : ℕ) : ℤ)) := by omega
    exact hr ▸ wave3_projection_shift_of_eq Λ h f


end AlgebraicGeometry.Etale

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPureDelta
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory GouWave3
open DerivedCategory.HomologySequence
namespace AstraOrient
noncomputable section

theorem two_nonzero {M : (ModuleCat.{1} (ULift.{1} (ZMod 2)))} (h : Nat.card M = 2) : 𝟙 M ≠ 0 := by
  obtain ⟨a,ha,-⟩ := (Nat.card_eq_two_iff' (0:M)).mp h
  exact fun e => ha (congrArg (fun f : M ⟶ M => f a) e)
theorem isoTwo {M N : (ModuleCat.{1} (ULift.{1} (ZMod 2)))} (f : M ⟶ N) (hm : Nat.card M = 2) (hn : Nat.card N = 2) (hf : f ≠ 0) :
    IsIso f := by
  obtain ⟨m,hne,huniq⟩ := (Nat.card_eq_two_iff' (0:M)).mp hm
  have hu : f m ≠ 0 := by
    intro h
    apply hf
    ext a
    by_cases ha : a = 0
    · rw [ha]; exact map_zero _
    · rw [huniq a ha];exact h
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [hm];decide)
  have : Finite N := Nat.finite_of_card_ne_zero (by rw [hn];decide)
  letI := Fintype.ofFinite M
  letI := Fintype.ofFinite N
  apply (ConcreteCategory.isIso_iff_bijective f).mpr
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨fun y => ?_,by simp only [Fintype.card_eq_nat_card,hm,hn]⟩
  by_cases hy : y = 0
  · exact ⟨0, (map_zero _).trans hy.symm⟩
  · exact ⟨m, ((Nat.card_eq_two_iff' (0:N)).mp hn).unique hu hy⟩
variable [HasDerivedCategory (ModuleCat.{1} (ULift.{1} (ZMod 2)))]

theorem pureDelta (T : Triangle (DerivedCategory (ModuleCat.{1} (ULift.{1} (ZMod 2))))) (ht : T ∈ distTriang _)
    (h0 : IsIso (((DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} (ZMod 2)))) 0).map T.mor₂))
    (h1 : Nat.card (((DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} (ZMod 2)))) 1).obj T.obj₃) = 2)
    (hv : ∀ n, n ≠ 0 → IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} (ZMod 2)))) n).obj T.obj₂))
    (hg : ∀ n, n ≠ 0 → n ≠ 1 → IsZero (((DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} (ZMod 2)))) n).obj T.obj₃)) :
    Nonempty (T.obj₁ ≅ (DerivedCategory.singleFunctor (ModuleCat.{1} (ULift.{1} (ZMod 2))) 2).obj (ModuleCat.of _ (ULift.{1} (ZMod 2)))) := by
  have : Mono (δ T 1 2 rfl) := (exact₃ T ht 1 2 rfl).mono_g ((hv _ (by decide)).eq_of_src _ _)
  have : Epi (δ T 1 2 rfl) := (exact₁ T ht 1 2 rfl).epi_f ((hv _ (by decide)).eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (δ T 1 2 rfl)
  obtain ⟨e⟩ := exists_iso_mod2_of_card_two _ h1
  apply exists_iso_single_of_homology_iso _ _ _ _ ?_ ((asIso (δ T 1 2 rfl)).symm ≪≫ e)
  intro n hn
  apply (exact₁ T ht (n-1) n (by omega)).isZero_X₂
  · by_cases h : n = 1
    · subst n
      exact (epi_homologyMap_mor₂_iff T ht 0 1 rfl).mp inferInstance
    · exact (hg (n-1) (by omega) (by omega)).eq_of_src _ _
  · by_cases h : n = 0
    · subst n
      exact (mono_homologyMap_mor₂_iff T ht 0).mp inferInstance
    · exact (hv n h).eq_of_tgt _ _


end
end AstraOrient

end
end
