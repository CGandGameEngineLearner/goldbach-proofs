module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LipschitzWith
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.MvPolynomialIffHyperfilter
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.IdealInclusionIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → FiniteMassSubmoduleSystem.{u} R} {N N' : FiniteMassSubmoduleSystem.{u} R}
  (U : UltrafilterSubmoduleSystemProduct 𝒰 M N)
open RadialMetricAction
abbrev mvPolynomialIffHyperfilter (x : ∀ i, (M i).F) : N.F := (U.subInProof_35 Unit).mvPolynomialIffHyperfilter x
theorem toRingHomEqAlgebraMap (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') (φ : ∀ i, (M i).toSubmoduleSystem.Hom (M' i).toSubmoduleSystem)
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) : ∃ Φ : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem, SubAppCondition Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := SubmoduleSystem.Hom.appIdentity_40 φ
  have hAppEqIdealInclusion : ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (SubmoduleSystem.productSubmodulesSub S) = U'.idealInclusion fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.sizeBound (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := SubmoduleSystem.bijectiveSub.2 A
    obtain ⟨T, rfl⟩ := SubmoduleSystem.bijectiveSub.2 B
    rw [hAppEqIdealInclusion, hAppEqIdealInclusion, UltrafilterLeNhdsLimTheory.idealInclusionIdentity_19 U U' h e]
  have subringIdealInclusion : ∀ ι [Fintype ι] S, Φ.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (hAppEqIdealInclusion ι S)
  refine ⟨Φ, fun ι _ A => ?_, subringIdealInclusion⟩
  obtain ⟨S, rfl⟩ := U.surjectiveComap A
  rw [subringIdealInclusion, U'.idealInclusionIdentity_3, U.idealInclusionIdentity_3]
  exact tendstoGtIdentity (h.mono fun i hi => hi ι (S i))
theorem subEqApp {G : I → Type} [∀ i, Group (G i)] (a : ∀ i, ClosedAppSubAppData (G i) (M i)) : ∃ b : ClosedAppSubAppData (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ comapBound hΦ using fun g : ∀ i, G i =>
    U.toRingHomEqAlgebraMap U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).coneStep (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, comapBound⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.surjectiveComap A
  · simp only [hΦ, Pi.one_apply, SubmoduleSystem.Action.one]
  · simp only [hΦ, Pi.mul_apply, SubmoduleSystem.Action.mul]
theorem appEqIdealInclusion {G : Type} [Group G] (a : ∀ i, ClosedAppSubAppData G (M i)) : ∃ b : ClosedAppSubAppData G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.subEqApp a
  ⟨b.comapSubmodule (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
theorem clsIdentity_2 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') (d : ∀ i, LaxHom (M i) (M' i)) : ∃ D : LaxHom N N',
    ∀ ι [Fintype ι] S, D.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (d i).app ι (S i) := by
  have pass : ∀ ι [Fintype ι], ∃ F : N.Sub ι →o N'.Sub ι, ∀ S, F (U.idealInclusion S) = U'.idealInclusion fun i => (d i).app ι (S i) :=
    fun ι _ => ((U.subInProof_35 ι).injectiveEqIsPushout (U'.subInProof_35 ι) (fun i => (d i).app ι) 1 (.of_forall fun i =>
      ⟨((d i).app ι).mono, fun a b _ => by simp only [subCardEq, LaxHom.rank_app, one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.surjectiveComap A
    simp only [hF, idealInclusionIdentity_3, LaxHom.rank_app]
  · rw [← U.idealInclusionEqTop, hF, ← U'.idealInclusionEqTop]
    exact congrArg _ (funext fun i => (d i).app_top ι)
  · obtain ⟨S, rfl⟩ := U.surjectiveComap A
    rw [← idealInclusionIdentity_4, hF, hF, ← idealInclusionIdentity_4]
    exact U'.monotoneIdealInclusion fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.surjectiveComap A
    rw [← idealInclusionIdentity_6, hF, hF, ← idealInclusionIdentity_6]
    exact U'.monotoneIdealInclusion fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.surjectiveComap A
    obtain ⟨T, rfl⟩ := U.surjectiveComap B
    simp only [← idealInclusionIdentity_12, hF, LaxHom.app_directSum]
theorem idealInclusionIdentity_31 {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    rank (U.idealInclusion fun i => (d i).app ι A) = rank A := by simp only [U.idealInclusionIdentity_3, LaxHom.rank_app, tendstoGtEqC]
def valueNonnegPolynomialLe {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) : LaxHom M₀ N where
  app ι _ := ⟨fun A => U.idealInclusion fun i => (d i).app ι A, fun _ _ h => U.monotoneIdealInclusion fun i => ((d i).app ι).mono h⟩
  rank_app := U.idealInclusionIdentity_31 d
  app_top ι _ := (congrArg U.idealInclusion (funext fun i => (d i).app_top ι)).trans U.idealInclusionEqTop
  map_le t A := (U.idealInclusionIdentity_4 t _).ge.trans (U.monotoneIdealInclusion fun i => (d i).map_le t A)
  le_comap t B := (U.monotoneIdealInclusion fun i => (d i).le_comap t B).trans (U.idealInclusionIdentity_6 t _).le
  app_directSum A B := (congrArg U.idealInclusion (funext fun i => (d i).app_directSum A B)).trans (U.idealInclusionIdentity_12 _ _)
theorem idealInclusionIdentity_8 {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.valueNonnegPolynomialLe d).app ι A = U.idealInclusion fun i => (d i).app ι A := rfl
theorem ofForallGt {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (x : M₀.F) : L2Filtration.FilterDistCondition 𝒰 fun i => (d i).mapFiltration x :=
  .boxLimIdentity (.of_forall fun i => (d i).matrixEq_2 x)
theorem appGt {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) (x : M₀.F) :
    (U.valueNonnegPolynomialLe d).mapFiltration x = U.mvPolynomialIffHyperfilter fun i => (d i).mapFiltration x :=
  (U.subInProof_35 Unit).limFilterGt (fun i => (d i).app Unit) _ _ _ _ _ (fun _ => rfl) x
theorem idealInclusionSubmoduleSystem {M₀ : FiniteMassSubmoduleSystem.{u} R} (d : ∀ i, LaxHom M₀ (M i)) {G : Type} [Group G] {a₀ : ClosedAppSubAppData G M₀}
    {a : ∀ i, ClosedAppSubAppData G (M i)} (h : ∀ i, (d i).SubAppCondition_2 a₀ (a i)) {b : ClosedAppSubAppData G N}
    (hb : ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.idealInclusion S) = U.idealInclusion fun i => ((a i).hom g).app ι (S i)) :
    (U.valueNonnegPolynomialLe d).SubAppCondition_2 a₀ b := fun g ι _ A => by
  rw [idealInclusionIdentity_8, idealInclusionIdentity_8, hb]; exact congrArg U.idealInclusion (funext fun i => h i g ι A)
def submoduleSystemSub_16 {M₀ : FiniteMassSubmoduleSystem.{u} R} (φ : ∀ i, M₀.toSubmoduleSystem.Hom (M i).toSubmoduleSystem) : M₀.toSubmoduleSystem.Hom N.toSubmoduleSystem := U.hom.comp (SubmoduleSystem.Hom.productSubmodules_2 φ)
theorem appEqIdealInclusion_2 {M₀ : FiniteMassSubmoduleSystem.{u} R} (φ : ∀ i, M₀.toSubmoduleSystem.Hom (M i).toSubmoduleSystem) (ι : Type) [Fintype ι] (A : M₀.Sub ι) :
    (U.submoduleSystemSub_16 φ).app ι A = U.idealInclusion fun i => (φ i).app ι A := rfl
theorem monoIdealInclusion {M₀ : FiniteMassSubmoduleSystem.{u} R} {φ : ∀ i, M₀.toSubmoduleSystem.Hom (M i).toSubmoduleSystem}
    (h : ∀ᶠ i in (𝒰 : Filter I), SubAppCondition (φ i)) : SubAppCondition (U.submoduleSystemSub_16 φ) := fun ι _ A => by
  rw [appEqIdealInclusion_2, idealInclusionIdentity_3, tendstoGtIdentity (g := fun _ => rank A) (h.mono fun _ e => e ι A), tendstoGtEqC]
theorem limIdentity_10 (U' : UltrafilterSubmoduleSystemProduct 𝒰 M' N') (d : ∀ i, LaxHom (M i) (M' i)) {D : LaxHom N N'}
    (hD : ∀ ι [Fintype ι] S, D.app ι (U.idealInclusion S) = U'.idealInclusion fun i => (d i).app ι (S i)) {x : ∀ i, (M i).F}
    (hx : L2Filtration.FilterDistCondition 𝒰 x) : D.mapFiltration (U.mvPolynomialIffHyperfilter x) = U'.mvPolynomialIffHyperfilter fun i => (d i).mapFiltration (x i) :=
  (U.subInProof_35 Unit).clsGt (U'.subInProof_35 Unit) (fun i => (d i).app Unit) _ _ _ _ _ (hD Unit) hx
theorem srcEqLim {G : Type} [Group G] {b : ClosedAppSubAppData G N} {g : G} {φ : ∀ i, (M i).toSubmoduleSystem.Hom (M i).toSubmoduleSystem}
    (h : ∀ i, SubAppCondition (φ i)) (hb : ∀ S, (b.hom g).app Unit (U.idealInclusion S) = U.idealInclusion fun i => (φ i).app Unit (S i))
    {x : ∀ i, (M i).F} (hx : L2Filtration.FilterDistCondition 𝒰 x) : b.linearMapIff g (U.mvPolynomialIffHyperfilter x) = U.mvPolynomialIffHyperfilter fun i => mapFiltration (φ i) (h i Unit) (x i) :=
  (U.subInProof_35 Unit).clsGt (U.subInProof_35 Unit) _ (fun i => h i Unit) (fun i => (φ i).appEqTop) _ (b.logLeNatAbs g Unit)
    (b.hom g).appEqTop hb hx
end FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct

end ArithmeticProofFramework
