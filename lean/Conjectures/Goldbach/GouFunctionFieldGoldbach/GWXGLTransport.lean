import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.ForgetAbRightDerivedLowerStar
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXMain
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.FlatLocalRelations
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ForgetModuleCohomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.GlobalSectionsExt
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.CategoryTheory.Sites.GlobalSections
import Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXIsoHomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Injective.ExtHomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Preadditive.Injective.ResolutionMap
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.SheafSmul
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.AlgClosedFieldSite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.GlobalSections
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.EpiMono
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticTransport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRetMod
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSTransfer
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Morphisms.QuasiFiniteFactorization
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.OpenImmersion

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXFieldFlat
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXAbSections
section

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXResolution
section
section


open CategoryTheory Limits Endofunctor Opposite Abelian

namespace CategoryTheory.InjectiveResolution


set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
private lemma extAddEquivHomology_comp_mk₀
    {C : Type*} [Category* C] [Abelian C] [HasExt C] {X Y : C}
    (R : InjectiveResolution Y) {A : Type*} [Ring A] {n : ℕ}
    (S : ShortComplex (ModuleCat A))
    (e₂ : (X ⟶ R.cocomplex.X n) ≃+ S.X₂)
    (e₃ : (X ⟶ R.cocomplex.X (n + 1)) ≃+ S.X₃)
    (hg : ∀ f, S.g (e₂ f) = e₃ (f ≫ R.cocomplex.d n (n + 1)))
    (hbd : ∀ f (hf : f ≫ R.cocomplex.d n (n + 1) = 0),
      R.extMk f (n + 1) rfl hf = 0 ↔ ∃ x : S.X₁, S.f x = e₂ f)
    {g : Y ⟶ Y} (φ : Hom R R g) (a : A)
    (ha : ∀ f, e₂ (f ≫ φ.hom.f n) = a • e₂ f) (x : Ext X Y n) :
    extAddEquivHomology R S e₂ e₃ hg hbd (x.comp (Ext.mk₀ g) (add_zero n)) =
      a • extAddEquivHomology R S e₂ e₃ hg hbd x := by
  obtain ⟨f, hf, rfl⟩ := R.extMk_surjective x (n + 1) rfl
  obtain ⟨z, hz⟩ := S.moduleCat_exists_iCycles (e₂ f)
    (g_eq_zero_of_cocycle R S e₂ e₃ hg f hf)
  rw [extMk_comp_mk₀ f (n + 1) rfl hf φ,
    extAddEquivHomology_extMk R S e₂ e₃ hg hbd f hf z hz,
    extAddEquivHomology_extMk R S e₂ e₃ hg hbd _ _ (a • z)
      (by rw [map_smul, hz, ha]), map_smul]

end CategoryTheory.InjectiveResolution

open AlgebraicGeometry AlgebraicGeometry.ProEtale AstraK2
open scoped AlgebraicGeometry.ProEtale
namespace GWXCompact
local instance (priority := 2000) gouUniqueGWXResolutionAlias1 {Cg : Type*} [Category Cg]
    [HasZeroMorphisms Cg] [CategoryWithHomology Cg] (sg : ShortComplex Cg) :
    sg.HasHomology := CategoryWithHomology.hasHomology sg
local instance (priority := 2000) gouUniqueGWXResolutionAlias2 {Cg : Type*} [Category Cg]
    [HasZeroMorphisms Cg] {sg : ShortComplex Cg} [sg.HasHomology] :
    sg.HasLeftHomology := ShortComplex.hasLeftHomology_of_hasHomology
variable {k₀ : Type} [Field k₀] [Finite k₀] {Y : Scheme.{0}} (π : Y ⟶ Spec (.of k₀))
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
noncomputable abbrev forgetAb : rawWeil π ⥤ Sheaf (Scheme.ProEt.topology π.geometricFiber) AddCommGrpCat.{1} :=
  IsoAlgebra.forget _ ⋙ AdicSheaf.forget _ ⋙ sheafForget₂ (ULift.{1} (PadicAlgCl 2)) _
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
noncomputable abbrev globalSectionsWeilFunctor : rawWeil π ⥤ WeilCoefficients.{0} 2 :=
  IsoAlgebra.forget _ ⋙ AdicSheaf.forget _ ⋙ Sheaf.Γ _ _
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
instance preservesInjectiveObjects_adicSheafForget (X : Scheme.{0}) :
    (AdicSheaf.forget (l := 2) X).PreservesInjectiveObjects :=
  Mod.preservesInjectiveObjects_forget _
local instance : IsAddTorsionFree (ULift.{1} (PadicAlgCl 2)) where
  eq_of_nsmul_eq_nsmul_of_addCommute _ hn _ _ _ h :=
    ULift.ext (nsmul_right_injective hn (congrArg ULift.down h))
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
instance preservesInjectiveObjects_forgetAb : (forgetAb π).PreservesInjectiveObjects := by
  have := IsGrothendieckAbelian.hasColimitsOfShape_discrete.{2, 1, 1}
    (AdicSheaf 2 π.geometricFiber) ℤ
  have := IsGrothendieckAbelian.hasExactColimitsOfShape_discrete.{2, 1, 1}
    (AdicSheaf 2 π.geometricFiber) ℤ
  have := IsoAlgebra.preservesInjectiveObjects_forget (F := (π.geometricGaloisFrobenius.asIso.inv)_*ᵃ[2])
  have := preservesInjectiveObjects_sheafForget₂ (ULift.{1} (PadicAlgCl 2)) π.geometricFiber
  have := preservesInjectiveObjects_adicSheafForget π.geometricFiber
  unfold forgetAb
  infer_instance
variable {π}


set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
noncomputable def sectionsAddEquiv (M : rawWeil π) :
    (constantIntSheaf _ ⟶ (forgetAb π).obj M) ≃+ (globalSectionsWeilFunctor π).obj M :=
  constantIntHomAddEquivΓ _ M.carrier.X

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
lemma sectionsAddEquiv_comp {M M' : rawWeil π}
    (f : constantIntSheaf _ ⟶ (forgetAb π).obj M) (φ : M ⟶ M') :
    sectionsAddEquiv M' (f ≫ (forgetAb π).map φ) =
      (globalSectionsWeilFunctor π).map φ (sectionsAddEquiv M f) :=
  constantIntHomAddEquivΓ_comp f _


set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
noncomputable def sectionsAddEquivOfIso {M M' : rawWeil π} (e : M ≅ M') :
    (constantIntSheaf _ ⟶ (forgetAb π).obj M) ≃+ (globalSectionsWeilFunctor π).obj M' :=
  (AddEquiv.mk' ((Iso.refl _).homCongr ((forgetAb π).mapIso e)) fun f g ↦ by change (𝟙 _ ≫ (f+g) ≫ (forgetAb π).map e.hom) = (𝟙 _ ≫ f ≫ (forgetAb π).map e.hom) + (𝟙 _ ≫ g ≫ (forgetAb π).map e.hom); simp only [Category.id_comp,Preadditive.add_comp]).trans
    (sectionsAddEquiv M')

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
lemma sectionsAddEquivOfIso_apply {M M' : rawWeil π} (e : M ≅ M')
    (f : constantIntSheaf _ ⟶ (forgetAb π).obj M) :
    sectionsAddEquivOfIso e f = sectionsAddEquiv M' (f ≫ (forgetAb π).map e.hom) := by
  rw [sectionsAddEquivOfIso, AddEquiv.trans_apply]
  congr 1

variable {K : rawWeil π} (I : InjectiveResolution K) (r : ℕ)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
lemma sc_g_sectionsAddEquiv (f : constantIntSheaf _ ⟶ (forgetAb π).obj (I.cocomplex.X r)) :
    ((I.cocomplex.sc r).map (globalSectionsWeilFunctor π)).g (sectionsAddEquiv _ f) =
      sectionsAddEquivOfIso (I.cocomplex.XIsoOfEq (CochainComplex.next ℕ r).symm)
        (f ≫ ((I.map (forgetAb π)).cocomplex.d r (r + 1))) := by
  rw [sectionsAddEquivOfIso_apply]
  let d := I.cocomplex.d r (r + 1)
  let p := (I.cocomplex.XIsoOfEq (CochainComplex.next ℕ r).symm).hom
  have hd : d ≫ p = I.cocomplex.d r ((ComplexShape.up ℕ).next r) :=
    I.cocomplex.d_comp_XIsoOfEq_hom (CochainComplex.next ℕ r).symm r
  refine (sectionsAddEquiv_comp f (I.cocomplex.d r ((ComplexShape.up ℕ).next r))).symm.trans ?_
  apply congrArg (sectionsAddEquiv _)
  exact (congrArg (f ≫ ·) (((congrArg (forgetAb π).map hd).symm).trans
    ((forgetAb π).map_comp d p))).trans (Category.assoc _ _ _).symm

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
private lemma sc_f_sectionsAddEquiv (p : ℕ)
    (g : constantIntSheaf _ ⟶ (forgetAb π).obj (I.cocomplex.X p)) :
    ((I.cocomplex.sc (p + 1)).map (globalSectionsWeilFunctor π)).f
      (sectionsAddEquivOfIso (I.cocomplex.XIsoOfEq (CochainComplex.prev_nat_succ p).symm) g) =
      sectionsAddEquiv _ (g ≫ (forgetAb π).map (I.cocomplex.d p (p + 1))) := by
  rw [sectionsAddEquivOfIso_apply]
  refine (sectionsAddEquiv_comp _ (I.cocomplex.d _ (p + 1))).symm.trans ?_
  have hd := congrArg (forgetAb π).map
    (I.cocomplex.XIsoOfEq_hom_comp_d (CochainComplex.prev_nat_succ p).symm (p + 1))
  rw [Functor.map_comp] at hd
  rw [Category.assoc, hd]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
lemma extMk_eq_zero_iff_sectionsAddEquiv
    (f : constantIntSheaf _ ⟶ (I.map (forgetAb π)).cocomplex.X r)
    (hf : f ≫ (I.map (forgetAb π)).cocomplex.d r (r + 1) = 0) :
    (I.map (forgetAb π)).extMk f (r + 1) rfl hf = 0 ↔
      ∃ x : ((I.cocomplex.sc r).map (globalSectionsWeilFunctor π)).X₁,
        ((I.cocomplex.sc r).map (globalSectionsWeilFunctor π)).f x = sectionsAddEquiv _ f := by
  cases r with
  | zero =>
    refine (InjectiveResolution.extMk_eq_zero_iff_of_zero _ f hf).trans ?_
    have h0 : I.cocomplex.d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
      I.cocomplex.shape _ _ (by simp)
    have hz (x) : ((I.cocomplex.sc 0).map (globalSectionsWeilFunctor π)).f x = 0 :=
      ConcreteCategory.congr_hom ((ShortComplex.map_f _ _).trans
        ((congrArg (globalSectionsWeilFunctor π).map h0).trans
          ((globalSectionsWeilFunctor π).map_zero _ _))) x
    exact ⟨fun h ↦ ⟨0, (hz 0).trans
      (((sectionsAddEquiv (I.cocomplex.X 0)).map_zero).symm.trans
        (congrArg (sectionsAddEquiv (I.cocomplex.X 0)) h.symm))⟩,
      fun ⟨x, hx⟩ ↦ (sectionsAddEquiv (I.cocomplex.X 0)).injective
        (hx.symm.trans ((hz x).trans ((sectionsAddEquiv (I.cocomplex.X 0)).map_zero).symm))⟩
  | succ p =>
    refine (InjectiveResolution.extMk_eq_zero_iff _ f _ rfl hf p rfl).trans ?_
    rw [InjectiveResolution.map_cocomplex_d]
    refine (sectionsAddEquivOfIso
      (I.cocomplex.XIsoOfEq (CochainComplex.prev_nat_succ p).symm)).toEquiv.exists_congr
        (fun g ↦ ?_)
    exact (sectionsAddEquiv (I.cocomplex.X (p + 1))).injective.eq_iff.symm.trans
      (congrArg (fun z ↦ z = sectionsAddEquiv (I.cocomplex.X (p + 1)) f)
        (sc_f_sectionsAddEquiv I p g)).to_iff.symm



set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
noncomputable def extAddEquivHomology :
    Ext (constantIntSheaf _) ((forgetAb π).obj K) r ≃+
      ((I.cocomplex.sc r).map (globalSectionsWeilFunctor π)).homology :=
  InjectiveResolution.extAddEquivHomology (I.map (forgetAb π)) _ (sectionsAddEquiv _)
    (sectionsAddEquivOfIso (I.cocomplex.XIsoOfEq (CochainComplex.next ℕ r).symm))
    (sc_g_sectionsAddEquiv I r) (extMk_eq_zero_iff_sectionsAddEquiv I r)

variable (π) in


set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
noncomputable def smulNatTrans (c : PadicAlgCl 2) : forgetAb π ⟶ forgetAb π where
  app M := (sheafForget₂ _ _).map (Sheaf.smulEnd M.carrier.X (ULift.up c))
  naturality M M' φ := by
    let L := sheafForget₂ (ULift.{1} (PadicAlgCl 2)) π.geometricFiber
    let u : M.carrier.X ⟶ M'.carrier.X := (AdicSheaf.forget _).map φ.hom.f
    exact (L.map_comp u (Sheaf.smulEnd _ (ULift.up c))).symm.trans
      ((congrArg L.map (Sheaf.smulEnd_comp _ u).symm).trans (L.map_comp _ _))

variable (π) in
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
@[simp] lemma smulNatTrans_app (c : PadicAlgCl 2) (M : rawWeil π) :
    (smulNatTrans π c).app M = (sheafForget₂ _ _).map (Sheaf.smulEnd M.carrier.X (ULift.up c)) := rfl

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
lemma sectionsAddEquiv_comp_smulNatTrans (c : PadicAlgCl 2) {M : rawWeil π}
    (f : constantIntSheaf _ ⟶ (forgetAb π).obj M) :
    sectionsAddEquiv M (f ≫ (smulNatTrans π c).app M) =
      (ULift.up c : ULift.{1} (PadicAlgCl 2)) • sectionsAddEquiv M f := by
  refine (constantIntHomAddEquivΓ_comp f _).trans ?_
  exact Sheaf.Γ_map_smulEnd.{1} (J := Scheme.ProEt.topology _)
    (Scheme.ProEt.isTerminalMkId _) _ _ _

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
lemma extAddEquivHomology_extMk
    (f : constantIntSheaf _ ⟶ (I.map (forgetAb π)).cocomplex.X r)
    (hf : f ≫ (I.map (forgetAb π)).cocomplex.d r (r + 1) = 0)
    (c : ((I.cocomplex.sc r).map (globalSectionsWeilFunctor π)).cycles)
    (hc : ((I.cocomplex.sc r).map (globalSectionsWeilFunctor π)).iCycles c =
      sectionsAddEquiv _ f) :
    extAddEquivHomology I r ((I.map (forgetAb π)).extMk f (r + 1) rfl hf) =
      ((I.cocomplex.sc r).map (globalSectionsWeilFunctor π)).homologyπ c :=
  InjectiveResolution.extAddEquivHomology_extMk _ _ _ _ _ _ f hf c hc

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4000 in
set_option maxRecDepth 4000 in


lemma extAddEquivHomology_comp_smul (c : PadicAlgCl 2)
    (x : Ext (constantIntSheaf _) ((forgetAb π).obj K) r) :
    extAddEquivHomology I r (x.comp (Ext.mk₀ ((smulNatTrans π c).app K)) (add_zero r)) =
      (ULift.up c : ULift.{1} (PadicAlgCl 2)) • extAddEquivHomology I r x := by
  exact InjectiveResolution.extAddEquivHomology_comp_mk₀
    (I.map (forgetAb π)) (n := r)
    ((I.cocomplex.sc r).map (globalSectionsWeilFunctor π))
    (sectionsAddEquiv (I.cocomplex.X r))
    (sectionsAddEquivOfIso (I.cocomplex.XIsoOfEq (CochainComplex.next ℕ r).symm))
    (sc_g_sectionsAddEquiv I r) (extMk_eq_zero_iff_sectionsAddEquiv I r)
    (InjectiveResolution.mapHomOfNatTrans (smulNatTrans π c) I) (ULift.up c)
    (sectionsAddEquiv_comp_smulNatTrans c (M := I.cocomplex.X r)) x


end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXSpecExact
section
universe uReassocGWXSpecExact vReassocGWXSpecExact
open CategoryTheory in
private theorem gouReassocGWXSpecExactTwo {C : Type uReassocGWXSpecExact} [Category.{vReassocGWXSpecExact} C] {X Y Y' Z T : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z}
    (e : a ≫ b = c ≫ d) (k : Z ⟶ T) :
    a ≫ b ≫ k = c ≫ d ≫ k := by
  simpa only [Category.assoc] using congrArg (fun m => m ≫ k) e


section
open CategoryTheory Limits Opposite AlgebraicGeometry Scheme ProEtale

namespace GWXCompact
noncomputable section
variable {k : Type} [Field k] [Finite k]



set_option maxHeartbeats 900000 in
instance exactSectionsPoint : PreservesFiniteColimits (Sheaf.Γ (ProEt.topology ((Scheme.Hom.geometricFiber (𝟙 (Spec (.of k)))))) (WeilCoefficients.{0} 2)) := by
  have hi : IsIso (pullback.snd (𝟙 (Spec (.of k))) (Scheme.specAlgebraicClosure k).hom) :=
    (IsPullback.of_hasPullback _ _).isIso_snd_of_isIso
  let e : ((Scheme.Hom.geometricFiber (𝟙 (Spec (.of k))))) ≅ Spec (.of (AlgebraicClosure k)) :=
    @asIso _ _ _ _ _ hi
  have : (Sheaf.Γ (ProEt.topology ((Scheme.Hom.geometricFiber (𝟙 (Spec (.of k)))))) (WeilCoefficients.{0} 2)).PreservesEpimorphisms := by
    constructor
    intro M N φ h
    let t := Sheaf.ΓNatIsoSheafSections (Scheme.ProEt.topology ((Scheme.Hom.geometricFiber (𝟙 (Spec (.of k))))))
      (WeilCoefficients.{0} 2) (Scheme.ProEt.isTerminalMkId ((Scheme.Hom.geometricFiber (𝟙 (Spec (.of k))))))
    have ht : (Sheaf.Γ _ _).map φ =
        t.hom.app M ≫ ((sheafSections _ _).obj _).map φ ≫ t.inv.app N := by
      rw [← (gouReassocGWXSpecExactTwo (t.hom.naturality φ))]
      simp
    have : Epi (((sheafSections (Scheme.ProEt.topology ((Scheme.Hom.geometricFiber (𝟙 (Spec (.of k))))))
        (WeilCoefficients.{0} 2)).obj (op (Scheme.ProEt.mk (𝟙 ((Scheme.Hom.geometricFiber (𝟙 (Spec (.of k))))))))).map φ) :=
      (ModuleCat.epi_iff_surjective _).2 (surjective_app_of_epi_of_iso e φ)
    rw [ht]
    infer_instance
  have : (Sheaf.Γ (Scheme.ProEt.topology ((Scheme.Hom.geometricFiber (𝟙 (Spec (.of k)))))) (WeilCoefficients.{0} 2)).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXCompact
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraK2
namespace AstraG12
noncomputable section

set_option maxHeartbeats 1500000 in
theorem inAffine {k : Type} [Field k] (n : ℕ)
    (O : (aff k (Fin n)).Opens) {T : Scheme.{0}} (p : T ⟶ (O:Scheme)) [IsFinite p] :
    HasCompactification (O.ι ≫ aC k (Fin n)) ∧ HasCompactification (p ≫ O.ι ≫ aC k (Fin n)) := by
  have : LocallyOfFiniteType (aC k (Fin n)) := ftC k (Fin n)
  have : IsLocallyNoetherian (aff k (Fin n)) := LocallyOfFiniteType.isLocallyNoetherian (aC k (Fin n))
  have : QuasiCompact O.ι := inferInstance
  have : CompactSpace (O:Scheme) := QuasiCompact.compactSpace_of_compactSpace O.ι
  have : (O:Scheme).IsQuasiAffine := IsQuasiAffine.of_isImmersion O.ι
  have : T.IsQuasiAffine := IsQuasiAffine.of_isAffineHom p
  exact ⟨HasCompactification.of_isQuasiAffine _,HasCompactification.of_isQuasiAffine _⟩
variable {k : Type} [Field k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)












set_option maxHeartbeats 1500000 in
theorem gwx_compact :
    Nonempty (Compactification (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))) ∧ Nonempty (Compactification (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))) := by
  obtain ⟨u,z⟩ := inAffine L ((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD)) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r))
  exact ⟨⟨HasCompactification.compactification (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))⟩,⟨HasCompactification.compactification (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))⟩⟩

end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXDomain
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section





set_option maxHeartbeats 2000000 in
structure GLDomain {k : Type} [Field k] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (.of k)) (d : ℕ) : Prop where
  sep : IsSeparated g
  ft : LocallyOfFiniteType g
  qc : QuasiCompact g
  sm : SmoothOfRelativeDimension d g
  dim : topologicalKrullDim g.geometricFiber ≤ (d : WithBot ℕ∞)

set_option maxHeartbeats 2000000 in
lemma domainOfSmooth {k : Type} [Field k] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k))
    [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g] (d : ℕ)
    [SmoothOfRelativeDimension d g] : GLDomain g d := by
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{0} d) :=
    smoothOfRelativeDimension_isStableUnderBaseChange (n := d)
  have : SmoothOfRelativeDimension d g.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback g (Scheme.specAlgebraicClosure k).hom)
      ‹SmoothOfRelativeDimension d g›
  exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
    g.geometricFiberToAlgebraicClosure d

variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)













set_option maxHeartbeats 2000000 in
theorem actualDomains (hn : (2:k) ≠ 0) : GLDomain (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) L ∧ GLDomain (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))) L := by
  have : LocallyOfFiniteType (aC k (Fin L)) := ftC k (Fin L)
  have : IsLocallyNoetherian (aff k (Fin L)) :=
    LocallyOfFiniteType.isLocallyNoetherian (aC k (Fin L))
  have : QuasiCompact (((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι := inferInstance
  have : SmoothOfRelativeDimension L (aC k (Fin L)) := AstraElim.smoothPoly k L
  have : SmoothOfRelativeDimension L (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0+L) (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))
  have : AlgebraicGeometry.Etale (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) := zeroEtale L r a b D hs hb hd hD hn
  have : SmoothOfRelativeDimension L (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))) := by
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0+L) (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))))
  exact ⟨domainOfSmooth (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) L,domainOfSmooth (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))) L⟩


end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXCompFinite
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section



section
variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (p : X ⟶ Y)

set_option maxHeartbeats 2000000 in
abbrev rShriek (c : Compactification g) :=
  (shrink c).mapDerivedCategory ⋙ (rawΓ c.g).rightDerivedFunctor
set_option maxHeartbeats 2000000 in
abbrev singleQ (M : rawWeil g) := (DerivedCategory.singleFunctor _ 0).obj M



set_option maxHeartbeats 2000000 in
def CompFiniteOne (c : Compactification g) (d : Compactification (p ≫ g)) : Prop :=
  Nonempty ((rShriek d).obj (singleQ (constantQ (p ≫ g))) ≅
    (rShriek c).obj ((rawPush g p).rightDerivedFunctor.obj (singleQ (constantQ (p ≫ g)))))

set_option maxHeartbeats 2000000 in
theorem fromCompFiniteOne [IsFinite p] [LocallyOfFinitePresentation p]
    (c : Compactification g) (d : Compactification (p ≫ g)) (hc : CompFiniteOne p c d) (i : ℤ) :
    Nonempty ((compactQ c i).obj ((rawPush g p).obj (constantQ (p ≫ g))) ≅ compactOne d i) := by
  obtain ⟨e⟩ := hc
  let E := e ≪≫ (rShriek c).mapIso ((weilDirectSingle g p).app (constantQ (p ≫ g)))
  exact ⟨((DerivedCategory.homologyFunctor _ i).mapIso E).symm⟩
end

variable {k : Type} [Field k] [Fintype k] {s : ℕ} (L r : ℕ)
    (a b : Fin s → k[X]) (D : k[X]) (hs : 1 ≤ s)
    (hb : ∀ i, b i ≠ 0) (hd : ∀ i, a i = 0 ∨ (a i).natDegree + L ≤ (b i).natDegree)
    (hD : D ≠ 0)













set_option maxHeartbeats 2000000 in
theorem finiteOnActual (hn : (2:k) ≠ 0)
    (c : Compactification (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))) (d : Compactification (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L)))))) (hc : CompFiniteOne (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) c d) :
    ∀ i ∈ Finset.Icc (0:ℤ) (2 * L:ℤ),
      Nonempty ((compactQ c i).obj ((rawPush (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))) (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r))).obj (constantQ (((π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) ≫ (((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ aC k (Fin L))))))) ≅ compactOne d i) := by
  have : AlgebraicGeometry.Etale (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) := zeroEtale L r a b D hs hb hd hD hn
  exact fun i _ => fromCompFiniteOne (π (disc L r a b) ((((zeroMap k L r ⁻¹ᵁ W (L,r) a b D hs hb hd hD))).ι ≫ zeroMap k L r)) c d hc i

end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXSectionsLinear
section
section
open CategoryTheory Limits Endofunctor Abelian AlgebraicGeometry Scheme AlgebraicGeometry.ProEtale
open AstraK2 AstraG12
open scoped AlgebraicGeometry.ProEtale
namespace GWXCompact
noncomputable section

local instance (priority := 2000) gouUniqueGWXSectionsLinearAlias1 {Cg : Type*} [Category Cg]
    [HasZeroMorphisms Cg] [CategoryWithHomology Cg] (sg : ShortComplex Cg) :
    sg.HasHomology := CategoryWithHomology.hasHomology sg
local instance (priority := 2000) gouUniqueGWXSectionsLinearAlias2 {Cg : Type*} [Category Cg]
    [HasZeroMorphisms Cg] {sg : ShortComplex Cg} [sg.HasHomology] :
    sg.HasLeftHomology := ShortComplex.hasLeftHomology_of_hasHomology





variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}} {π : Y ⟶ Spec (.of k)}
  {K : rawWeil π} (I : InjectiveResolution K) (n : ℕ)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4500 in
abbrev row :=
  (WeilCoefficients.toModuleCat 2).obj
    ((I.cocomplex.sc n).map (globalSectionsWeilFunctor π)).homology

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4500 in
def sectionsLinear :
    (sectionsQ (k:=k)).obj ((DerivedCategory.homologyFunctor _ n).obj
      ((rawΓ π).rightDerivedFunctor.obj (singleQ K))) ≃ₗ[(PadicAlgCl 2)] row I n :=
  WeilCoefficients.linearEquivOfIso (IsoAlgebra.globalSectionsHomologyIso
    (adicLowerStarGeometricFiberMapCompFrobeniusIso 2 π (Category.comp_id π))
    (AdicSheaf.forget _ ⋙ Sheaf.Γ _ (WeilCoefficients.{0} 2))
    (AdicSheaf.forget _ ⋙ Sheaf.Γ _ (WeilCoefficients.{0} 2))
    (Functor.isoWhiskerLeft (AdicSheaf.forget _)
      (globalSectionsLowerStarIso _ (Scheme.Hom.geometricFiberMap π (Category.comp_id π)))) I n)



end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXTransportLinear
section
section
open CategoryTheory Limits Endofunctor Abelian AlgebraicGeometry Scheme AlgebraicGeometry.ProEtale
open AstraK2 AstraG12
open scoped AlgebraicGeometry.ProEtale
namespace GWXCompact
noncomputable section

local instance (priority := 2000) gouUniqueGWXTransportLinearAlias1 {Cg : Type*} [Category Cg]
    [HasZeroMorphisms Cg] [CategoryWithHomology Cg] (sg : ShortComplex Cg) :
    sg.HasHomology := CategoryWithHomology.hasHomology sg
local instance (priority := 2000) gouUniqueGWXTransportLinearAlias2 {Cg : Type*} [Category Cg]
    [HasZeroMorphisms Cg] {sg : ShortComplex Cg} [sg.HasHomology] :
    sg.HasLeftHomology := ShortComplex.hasLeftHomology_of_hasHomology





variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}} {π : Y ⟶ Spec (.of k)}
  {K : rawWeil π} (I : InjectiveResolution K) (n : ℕ)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 4500 in
def transportLinear {S X : Scheme.{0}} (J : Sh S ⥤ Sh X) [J.Additive] (r : ℕ)
    {V : (WeilCoefficients.{0} 2)} {F : Sh X} (t : Sheaf.H F r ≃+ V) (φ : (PadicAlgCl 2) → (F ⟶ F))
    (hφ : ∀ x y, t (Sheaf.H.map (φ x) r y) = (ULift.up x : (ULift.{1} (PadicAlgCl 2))) • t y)
    (e : J.obj (adicConstantSheafAb 2 S) ≅ F)
    (hs : ∀ x : (PadicAlgCl 2), J.map (adicScalar 2 S x) ≫ e.hom = e.hom ≫ φ x) :
    rational J r ≃ₗ[(PadicAlgCl 2)] (WeilCoefficients.toModuleCat 2).obj V where
  toAddEquiv := (((Sheaf.functorH _ r).mapIso e).addCommGroupIsoToAddEquiv).trans t
  map_smul' x y := by
    change t (Sheaf.H.map e.hom r (Sheaf.H.map (J.map (adicScalar 2 S x)) r y)) =
      (ULift.up x : (ULift.{1} (PadicAlgCl 2))) • t (Sheaf.H.map e.hom r y)
    have h (z : Sheaf.H (J.obj (adicConstantSheafAb 2 S)) r) :
        t (Sheaf.H.map e.hom r (Sheaf.H.map (J.map (adicScalar 2 S x)) r z)) =
          (ULift.up x : (ULift.{1} (PadicAlgCl 2))) • t (Sheaf.H.map e.hom r z) := by
      rw [← Sheaf.H.map_comp_apply, hs x, Sheaf.H.map_comp_apply]
      exact hφ x _
    exact h y


end
end GWXCompact

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXCart
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section








section
variable {Y U V : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j]
    [QuasiCompact j] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (v : V ⟶ U) [IsFinite v]

set_option maxHeartbeats 2000000 in
theorem compactFiniteOverOpen :
    ∃ (T : Scheme.{0}) (p : T ⟶ Y) (a : V ⟶ T),
      IsFinite p ∧ IsOpenImmersion a ∧ IsPullback a v p j := by
  obtain ⟨T, i, q, hi, hic, hq, hiq⟩ :=
    (v ≫ j).exists_isOpenImmersion_isFinite_of_locallyQuasiFinite
  have := hi
  have := hic
  have := hq
  let p := i.imageι ≫ q
  have : IsFinite p := inferInstance
  have hw : i.toImage ≫ p = v ≫ j := by
    dsimp [p]
    rw [i.toImage_imageι_assoc, hiq]

  let b := pullback.lift i.toImage v hw
  have hbf : b ≫ pullback.fst p j = i.toImage := pullback.lift_fst _ _ _
  have hbs : b ≫ pullback.snd p j = v := pullback.lift_snd _ _ _
  have : IsOpenImmersion b := by
    have : IsOpenImmersion (b ≫ pullback.fst p j) := by rw [hbf]; infer_instance
    exact IsOpenImmersion.of_comp b (pullback.fst p j)
  have : IsFinite b := by
    have : IsFinite (b ≫ pullback.snd p j) := by rw [hbs]; infer_instance
    exact IsFinite.of_comp b (pullback.snd p j)
  have hr : ⇑(pullback.fst p j) ⁻¹' Set.range ⇑i.toImage = Set.range ⇑b := by
    ext z
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, (pullback.fst p j).isOpenEmbedding.injective
        (by rw [← Scheme.Hom.comp_apply, hbf, hx])⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, by rw [← Scheme.Hom.comp_apply, hbf]⟩

  have hsurj : Function.Surjective b := by
    intro z
    have hz : pullback.fst p j z ∈ closure (Set.range ⇑i.toImage) := by
      rw [i.toImage.denseRange.closure_eq]
      trivial
    have hz' :=
      (pullback.fst p j).isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hz
    rw [hr, b.isClosedMap.isClosed_range.closure_eq] at hz'
    exact hz'
  have : IsIso b := by
    rw [isIso_iff_isOpenImmersion_and_epi_base]
    exact ⟨inferInstance, (TopCat.epi_iff_surjective b.base).mpr hsurj⟩
  refine ⟨i.image,p,i.toImage,inferInstance,inferInstance,?_⟩
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso b) hbf hbs
end

variable {k : Type} [Field k] {X Y : Scheme.{0}} {g : Y ⟶ Spec (.of k)}
set_option maxHeartbeats 2000000 in
theorem compatibleCompact (p : X ⟶ Y) [IsFinite p] [QuasiCompact g] (c : Compactification g) :
    ∃ (d : Compactification (p ≫ g)) (q : d.Z ⟶ c.Z),
      IsFinite q ∧ IsPullback d.i p q c.i ∧ d.g = q ≫ c.g := by
  have : CompactSpace c.Z := QuasiCompact.compactSpace_of_compactSpace c.g
  have : QuasiSeparatedSpace c.Z := quasiSeparatedSpace_of_quasiSeparated c.g
  have : QuasiCompact c.i := c.quasiCompact_openImmersion inferInstance
  obtain ⟨T,q,a,hq,ha,hpb⟩ := compactFiniteOverOpen c.i p
  have he : p ≫ g = a ≫ q ≫ c.g := by rw [← Category.assoc,hpb.w,Category.assoc,← c.comm]
  exact ⟨⟨T,q ≫ c.g,a,he,inferInstance,ha⟩,q,hq,hpb,rfl⟩

end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXCompactHeart
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section



section
variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (p : X ⟶ Y)


variable (c : Compactification g) {T : Scheme.{0}} (q : T ⟶ c.Z) [IsFinite q]
  (a : X ⟶ T) [IsOpenImmersion a] (sq : IsPullback a p q c.i)

set_option maxHeartbeats 300000 in
abbrev paired (sq : IsPullback a p q c.i) : Compactification (p ≫ g) :=
  ⟨T,q ≫ c.g,a,by rw [← Category.assoc,sq.w,Category.assoc,← c.comm],inferInstance,inferInstance⟩

set_option maxHeartbeats 300000 in
def ExchangeOne (sq : IsPullback a p q c.i) : Prop :=
  Nonempty ((shrink c).obj ((rawPush g p).obj (constantQ (p ≫ g))) ≅
    (rawPush c.g q).obj ((shrink (paired p c q a sq)).obj (constantQ (p ≫ g))))

set_option maxHeartbeats 300000 in
def rShrinkSingle {Y : Scheme.{0}} {f : Y ⟶ Spec (.of k)}
    (d : Compactification f) (M : rawWeil f) :
    (rShriek d).obj (singleQ M) ≅
      (rawΓ d.g).rightDerivedFunctor.obj (singleQ ((shrink d).obj M)) :=
  (rawΓ d.g).rightDerivedFunctor.mapIso (((shrink d).mapDerivedCategorySingleFunctor 0).app M)


end
end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXNativeFrozenNormalization
section
section
open CategoryTheory CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraK2

namespace AstraG12
noncomputable section
variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
variable {x : X ⟶ Spec (.of k)} {y : Y ⟶ Spec (.of k)}

def pushOver (p : X ⟶ Y) (h : p ≫ y = x) : rawWeil x ⥤ rawWeil y :=
  IsoAlgebra.mapOfNatIso (adicLowerStarGeometricFiberMapCompFrobeniusIso 2 p h)

def shrinkOver (p : X ⟶ Y) [IsOpenImmersion p] (h : p ≫ y = x) : rawWeil x ⥤ rawWeil y :=
  IsoAlgebra.mapOfNatIso (adicOpenImmersionLowerShriekGeometricFiberMapCompFrobeniusIso 2 p h)

end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXGlueRaw
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section



section
variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (p : X ⟶ Y)


variable (c : Compactification g) {T : Scheme.{0}} (q : T ⟶ c.Z) [IsFinite q]
  (a : X ⟶ T) [IsOpenImmersion a] (sq : IsPullback a p q c.i)

set_option maxHeartbeats 95000 in
theorem push_eq {X Y : Scheme.{0}} (g : Y ⟶ Spec (.of k)) (p : X ⟶ Y) :
    rawPush g p = pushOver p (x:=p ≫ g) (y:=g) rfl := rfl
set_option maxHeartbeats 95000 in
theorem shrink_eq {Y : Scheme.{0}} {g : Y ⟶ Spec (.of k)} (c : Compactification g) :
    shrink c = shrinkOver c.i (x:=g) (y:=c.g) c.comm.symm := rfl




end
end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXShriekNormalization
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section



section
variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (p : X ⟶ Y)



variable (c : Compactification g)



set_option maxHeartbeats 300000 in
def overShriek (v : c.Z ⟶ Spec (.of k)) (hi : c.i ≫ v = g) (hq : c.g ≫ ((𝟙 (Spec (.of k)))) = v) :
    DerivedCategory (rawWeil g) ⥤ DerivedCategory (rawWeil ((𝟙 (Spec (.of k))))) :=
  have : (shrinkOver c.i hi).Additive := IsoAlgebra.additive_mapOfNatIso _
  have : PreservesFiniteLimits (shrinkOver c.i hi) := IsoAlgebra.preservesFiniteLimits_mapOfNatIso _
  have : PreservesFiniteColimits (shrinkOver c.i hi) := IsoAlgebra.preservesFiniteColimits_mapOfNatIso _
  have : (pushOver c.g hq).Additive := IsoAlgebra.additive_mapOfNatIso _
  (shrinkOver c.i hi).mapDerivedCategory ⋙ (pushOver c.g hq).rightDerivedFunctor

set_option maxHeartbeats 300000 in
theorem overShriek_eq (v : c.Z ⟶ Spec (.of k)) (hi : c.i ≫ v = g) (hq : c.g ≫ ((𝟙 (Spec (.of k)))) = v) :
    overShriek c v hi hq = rShriek c := by
  have e : v = c.g := hq.symm.trans (Category.comp_id c.g)
  subst v
  rfl

set_option maxHeartbeats 300000 in
theorem normalizedShriek_eq : overShriek c (c.g ≫ ((𝟙 (Spec (.of k)))))
    (by rw [Category.comp_id,c.comm.symm]) rfl = rShriek c :=
  overShriek_eq c _ _ _

end
end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXOverEquality
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section



section
variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (p : X ⟶ Y)



variable (c : Compactification g)



set_option maxHeartbeats 300000 in
abbrev overOne (i : ℤ) : rawWeil (𝟙 (Spec (.of k))) :=
  (DerivedCategory.homologyFunctor _ i).obj ((overShriek c (c.g ≫ ((𝟙 (Spec (.of k)))))
    (by rw [Category.comp_id,c.comm.symm]) rfl).obj (singleQ (constantQ g)))

set_option maxHeartbeats 300000 in
theorem overOne_eq : overOne c = compactOne c := by
  funext i
  unfold overOne
  rw [normalizedShriek_eq]
  rfl

set_option maxHeartbeats 300000 in
theorem overActual_eq (h : ∀ i, finiteQ (overOne c i)) :
    (fun i => asF (overOne c i) (h i)) =
      actual c (by rw [← overOne_eq]; exact h) := by
  have H (F G : ℤ → rawWeil (𝟙 (Spec (.of k)))) (e : F = G)
      (u : ∀ i, finiteQ (F i)) (v : ∀ i, finiteQ (G i)) :
      (fun i => asF (F i) (u i)) = (fun i => asF (G i) (v i)) := by subst G; rfl
  exact H (overOne c) (compactOne c) (overOne_eq c) h _

end
end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXComparison
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section



section
variable {k : Type} [Field k] [Finite k] {X Y : Scheme.{0}}
    {g : Y ⟶ Spec (.of k)} (p : X ⟶ Y)



variable (c : Compactification g)





set_option maxHeartbeats 300000 in
def asFEquiv {M N : rawWeil ((𝟙 (Spec (.of k))))} (e : M ≅ N) (h : finiteQ M) (t : finiteQ N) :
    (asF M h).Equiv (asF N t) where
  toLinearEquiv := ((sectionsQ (k:=k)).mapIso e).toLinearEquiv
  map_frobenius x := eqF e.hom h t x

set_option maxHeartbeats 300000 in
abbrev overR := (overShriek c (c.g ≫ ((𝟙 (Spec (.of k)))))
  (by rw [Category.comp_id,c.comm.symm]) rfl).obj (singleQ (constantQ g))




set_option maxHeartbeats 300000 in
theorem actualViaModel {D : DerivedCategory (rawWeil ((𝟙 (Spec (.of k)))))} (e : D ≅ overR c)
    (h : ∀ i, finiteQ ((DerivedCategory.homologyFunctor _ i).obj D)) :
    ∃ fd : ∀ i, finiteQ (compactOne c i), ∀ i,
      Nonempty ((asF _ (h i)).Equiv (actual c fd i)) := by
  have h' : ∀ i, finiteQ (overOne c i) := by
    intro i
    have : finiteQ ((DerivedCategory.homologyFunctor _ i).obj D) := h i
    let a := ((sectionsQ (k:=k)).mapIso ((DerivedCategory.homologyFunctor _ i).mapIso e)).toLinearEquiv
    exact Module.Finite.equiv a
  refine ⟨by rw [← overOne_eq]; exact h', ?_⟩
  rw [← overActual_eq c h']
  exact fun i => ⟨asFEquiv ((DerivedCategory.homologyFunctor _ i).mapIso e) (h i) (h' i)⟩

end
end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXTraceCut
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section




section
variable {k : Type} [Field k] [Fintype k] {X Y : Scheme.{0}} {L : ℕ}
    {g : Y ⟶ Spec (.of k)} (p : X ⟶ Y)




set_option maxHeartbeats 2000000 in
lemma glCut {c : Compactification g} (fd : ∀ i, finiteQ (compactOne c i))
    (hgl : (g.pointCount 1 : PadicAlgCl 2) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl 2) _
            ((actual c fd i).frobeniusEnd ^ (1 : ℕ)))
    (hvan : ∀ i : ℤ, i < 0 ∨ 2 * (L : ℤ) < i → Subsingleton (actual c fd i).carrier) :
    (g.pointCount 1 : PadicAlgCl 2) = ∑ i ∈ ((Finset.Icc (0 : ℤ) (2 * L : ℤ))), altTr (actual c fd) i := by
  apply sum_GL
  · simpa only [pow_one,PointGL,altTr,tr] using hgl
  · intro i hi
    have hz := hvan i (by rw [Finset.mem_Icc] at hi;omega)
    exact Module.finrank_zero_of_subsingleton


set_option maxHeartbeats 2000000 in
def PointAndComp (L : ℕ) : Prop :=
  ∃ (c : Compactification g) (d : Compactification (p ≫ g))
    (u : ∀ i, finiteQ (compactOne c i)) (z : ∀ i, finiteQ (compactOne d i)),
    CompFiniteOne p c d ∧
    (g.pointCount 1 : PadicAlgCl 2) = ∑ i ∈ Finset.Icc (0:ℤ) (2 * L:ℤ), altTr (actual c u) i ∧
    ((p ≫ g).pointCount 1 : PadicAlgCl 2) =
      ∑ i ∈ Finset.Icc (0:ℤ) (2 * L:ℤ), altTr (actual d z) i



set_option maxHeartbeats 2000000 in
theorem overCheck (a : GLDomain g L) [IsFinite p] (z : GLDomain (p ≫ g) L)
    (hn : Odd (Fintype.card k)) :
    letI : Y.Over (Spec (.of k)) := ⟨g⟩
    letI : X.Over (Spec (.of k)) := ⟨p ≫ g⟩
    p.IsOver (Spec (.of k)) ∧
    IsSeparated (Y ↘ Spec (.of k)) ∧ LocallyOfFiniteType (Y ↘ Spec (.of k)) ∧
    QuasiCompact (Y ↘ Spec (.of k)) ∧
    IsSeparated (X ↘ Spec (.of k)) ∧ LocallyOfFiniteType (X ↘ Spec (.of k)) ∧
    QuasiCompact (X ↘ Spec (.of k)) ∧
    topologicalKrullDim (X ↘ Spec (.of k)).geometricFiber ≤ (L : WithBot ℕ∞) ∧
    ringChar k ≠ 2 := by
  letI : Y.Over (Spec (.of k)) := ⟨g⟩
  letI : X.Over (Spec (.of k)) := ⟨p ≫ g⟩
  exact ⟨⟨rfl⟩,a.sep,a.ft,a.qc,z.sep,z.ft,z.qc,z.dim,PolynomialGoldbach.ringChar_ne_two_of_odd_card hn⟩


end
end
end AstraG12

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.GWXGLTransport
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open AstraGWX AstraHermite Polynomial AstraDiff AstraK2 AstraPellet
open scoped Classical MonoidalCategory
namespace AstraG12
noncomputable section




section
variable {k : Type} [Field k] [Fintype k] {Y : Scheme.{0}} {g : Y ⟶ Spec (.of k)}
    (c : Compactification g)





set_option maxHeartbeats 300000 in
theorem lowOnSubtraction {A Z : (FrobeniusModule.{1,0} (PadicAlgCl 2))} {ι : PadicAlgCl 2 →+* ℂ} {i : ℤ}
    (hw : Z.HasWeightsAtMostOver k ι i) :
    ∀ α ∈ residual A Z, ‖ι α‖ ≤ (Fintype.card k : ℝ)^((i:ℝ)/2) := by
  classical
  intro α hα
  rw [← Nat.card_eq_fintype_card]
  apply hw
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
  apply (Polynomial.mem_roots Z.frobeniusEnd.charpoly_monic.ne_zero).mp
  exact Multiset.mem_of_le (Multiset.sub_le_self _ _) hα




set_option maxHeartbeats 300000 in
theorem transferGL (L : ℕ) (ι : PadicAlgCl 2 →+* ℂ)
    {D : DerivedCategory (rawWeil ((𝟙 (Spec (.of k)))))} (e : D ≅ overR c)
    (h : ∀ i, finiteQ ((DerivedCategory.homologyFunctor _ i).obj D))
    (M : ℤ → (FrobeniusModule.{1,0} (PadicAlgCl 2))) (hm : ∀ i, M i = asF _ (h i))
    (hgl : (g.pointCount 1 : PadicAlgCl 2) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl 2) _
            ((M i).frobeniusEnd ^ (1 : ℕ)))
    (hvan : ∀ i : ℤ, i < 0 ∨ 2 * (L : ℤ) < i → Subsingleton (M i).carrier) :
    ∃ fd : ∀ i, finiteQ (compactOne c i),
      (g.pointCount 1 : PadicAlgCl 2) = ∑ i ∈ Finset.Icc (0:ℤ) (2 * L:ℤ), altTr (actual c fd) i ∧
      (∀ i : ℤ, (M i).HasWeightsAtMostOver k ι i → (actual c fd i).HasWeightsAtMostOver k ι i) := by
  obtain ⟨fd,he⟩ := actualViaModel c e h
  have eqv (i : ℤ) : Nonempty ((M i).Equiv (actual c fd i)) := by rw [hm i]; exact he i
  refine ⟨fd,glCut fd ?_ ?_,?_⟩
  · refine hgl.trans (finsum_congr fun i => ?_)
    obtain ⟨a⟩ := eqv i
    rw [a.trace_frobeniusEnd_pow]
  · intro i hi
    obtain ⟨a⟩ := eqv i
    have : Subsingleton (M i).carrier := hvan i hi
    exact a.toLinearEquiv.surjective.subsingleton
  · intro i hw α hα
    obtain ⟨a⟩ := eqv i
    exact hw α (a.symm.hasEigenvalue hα)


end
end
end AstraG12

end
end
