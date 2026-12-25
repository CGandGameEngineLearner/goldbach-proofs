module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.SubSubmoduleSystem
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
theorem relGt_2 (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) : SubmoduleSystemRelSubRelMapData_2 M.toSubmoduleSystem fun A B => c * M.rel A B :=
  MapRelIffMapInfTheory.relGt_2 M.toMeasuredSubmoduleSystem c
theorem relGt_3 (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap M.toSubmoduleSystem (fun A B => c * M.rel A B) (relGt_2 M c)) :=
  MapRelIffMapInfTheory.relGt_3 M c hc _
def tendstoDistinct (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : FiniteMassSubmoduleSystem.{u} R :=
  FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap M.toSubmoduleSystem (fun A B => c * M.rel A B) (relGt_2 M c)) (relGt_3 M c hc)
theorem tendstoDistinctENNReal (M : FiniteMassSubmoduleSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    rank (M := M.tendstoDistinct c hc) S = c * rank S := ENNReal.toReal_mul
end FiniteMassSubmoduleSystem

namespace CompleteMeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : CompleteMeasuredSubmoduleSystem.{u} R) {κ : Type} [Fintype κ] (A B : M.toSubmoduleSystem.Sub κ) (hBA : B ≤ A)
theorem submoduleSystemGtRel_3 : SubmoduleSystemRelSubRelMapData_2 (SubmoduleSystem.sNeMass A B hBA) fun S T =>
    M.rel (⟨SubmoduleSystem.submoduleInProof_129 A B S.1, S.2⟩ : M.toSubmoduleSystem.Sub (_ × κ)) ⟨SubmoduleSystem.submoduleInProof_129 A B T.1, T.2⟩ :=
  MapRelIffMapInfTheory.submoduleSystemGtRel_3 M.toMeasuredSubmoduleSystem A B hBA
theorem submoduleSystemGtRel_4 (h : M.rel A B ≠ ∞) : StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.sNeMass A B hBA) (fun S T =>
    M.rel (⟨SubmoduleSystem.submoduleInProof_129 A B S.1, S.2⟩ : M.toSubmoduleSystem.Sub (_ × κ)) ⟨SubmoduleSystem.submoduleInProof_129 A B T.1, T.2⟩) (submoduleSystemGtRel_3 M A B hBA)) :=
  MapRelIffMapInfTheory.submoduleSystemGtRel_4 M A B hBA h _
def sNeMass (h : M.rel A B ≠ ∞) : FiniteMassSubmoduleSystem.{u} R := FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.sNeMass A B hBA) (fun S T =>
    M.rel (⟨SubmoduleSystem.submoduleInProof_129 A B S.1, S.2⟩ : M.toSubmoduleSystem.Sub (_ × κ)) ⟨SubmoduleSystem.submoduleInProof_129 A B T.1, T.2⟩) (submoduleSystemGtRel_3 M A B hBA))
  (submoduleSystemGtRel_4 M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.sNeMass A B hBA h).Sub ι) : M.toSubmoduleSystem.Sub (ι × κ) := SubmoduleSystem.subInProof_58 (hBA := hBA) S
def finrankBound (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.toSubmoduleSystem.Sub (ι × κ)) : (M.sNeMass A B hBA h).Sub ι := SubmoduleSystem.subInProof_67 hBA X
theorem relIdentity_23 (S T : (M.sNeMass A B hBA h).Sub ι) : (M.sNeMass A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem liftIff {S T : (M.sNeMass A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := SubmoduleSystem.iffSubmoduleIffSub
theorem injectiveGtCommute : Function.Injective (lift : (M.sNeMass A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (liftIff.1 e.le) (liftIff.1 e.ge)
theorem infinitePlaceEqFinrank (S T : (M.sNeMass A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T := SubmoduleSystem.subtypeSubmoduleIdentityEq_2 S T
theorem liftIdentity_3 (S T : (M.sNeMass A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T := SubmoduleSystem.subtypeSubmoduleIdentityEq_3 S T
theorem liftEqCastSucc : lift (⊤ : (M.sNeMass A B hBA h).Sub ι) = A.mvPolynomialIffEval ι := SubmoduleSystem.subIdentity_24
theorem liftEqSucc : lift (⊥ : (M.sNeMass A B hBA h).Sub ι) = B.mvPolynomialIffEval ι := SubmoduleSystem.subIdentity_27
open Classical in
theorem liftIdentity (t : Matrix ι' ι R) (S : (M.sNeMass A B hBA h).Sub ι) : lift (S.map t : (M.sNeMass A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.mvPolynomialIffEval ι' := SubmoduleSystem.matrixIdentity_187 t S
open Classical in
theorem liftIdentity_6 (t : Matrix ι' ι R) (S : (M.sNeMass A B hBA h).Sub ι') : lift (S.comap t : (M.sNeMass A B hBA h).Sub ι) =
    (lift S).comap (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.mvPolynomialIffEval ι := SubmoduleSystem.comapSubmoduleIdentity_22 t S
theorem liftIdentity_4 (X : M.toSubmoduleSystem.Sub (ι × κ)) : lift (finrankBound hBA h X) = X ⊓ A.mvPolynomialIffEval ι ⊔ B.mvPolynomialIffEval ι := SubmoduleSystem.existsSubInjectiveEq X
theorem finrankBoundBound_3 {X Y : M.toSubmoduleSystem.Sub (ι × κ)} (l : X ≤ Y) : finrankBound hBA h X ≤ finrankBound hBA h Y := SubmoduleSystem.supLeSupRightInfLeInfRightLe l
theorem relIdentity_19 (S : (M.sNeMass A B hBA h).Sub ι) : FiniteMassSubmoduleSystem.rank S = (M.rel (lift S) (B.mvPolynomialIffEval ι)).toReal := by
  rw [FiniteMassSubmoduleSystem.rank, relIdentity_23, liftEqSucc]
end CompleteMeasuredSubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] (M : FiniteMassSubmoduleSystem.{u} R)
structure SubAntiAntitoneCastSuccLeSuccData where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
theorem SubAntiAntitoneCastSuccLeSuccData.submoduleSystemBound (C : M.SubAntiAntitoneCastSuccLeSuccData) : (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.succ) ≤
    SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc := SubmoduleSystem.Sub.subBound_5 fun j => C.anti j.castSucc_le_succ
def SubAntiAntitoneCastSuccLeSuccData.grImpl (C : M.SubAntiAntitoneCastSuccLeSuccData) : FiniteMassSubmoduleSystem.{u} R :=
  M.toCompleteMeasuredSubmoduleSystem.sNeMass (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc) (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.succ) C.submoduleSystemBound
    (relDistinct _ _)
private def SubAntiAntitoneCastSuccLeSuccData.measurableSetLeVolume (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι] (S : M.Sub ι) : M.Sub (ι × Unit × Fin C.n) :=
  MapRelIffMapInfTheory.detEqFromCols fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem SubAntiAntitoneCastSuccLeSuccData.liftIdentity_19 (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CompleteMeasuredSubmoduleSystem.lift (CompleteMeasuredSubmoduleSystem.finrankBound C.submoduleSystemBound (relDistinct _ _) (C.measurableSetLeVolume S)) = C.measurableSetLeVolume S := by
  refine MapRelIffMapInfTheory.xIdentity_36 ?_ ?_ <;> rw [← MapRelIffMapInfTheory.subIdentity_65] <;> refine MapRelIffMapInfTheory.monotoneSubLe fun j => ?_
  · exact le_sup_right
  · exact sup_le inf_le_right (SubmoduleSystem.Sub.spanBound_2 (C.anti j.castSucc_le_succ))
private theorem SubAntiAntitoneCastSuccLeSuccData.relIdentity_87 (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.measurableSetLeVolume S) ((SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.succ).mvPolynomialIffEval ι)).toReal = rank S := by
  have iteratedPreimage := fun j : Fin C.n => MapRelIffMapInfTheory.relEqSub_3 S (SubmoduleSystem.Sub.spanBound_2 (ι := ι) (C.anti j.castSucc_le_succ))
  have h₁ := Fin.sum_univ_castSucc fun j => rank (S ⊓ (C.c j).pow ι)
  have h₂ := Fin.sum_univ_succ fun j => rank (S ⊓ (C.c j).pow ι)
  rw [C.last, SubmoduleSystem.Sub.subEqBot_8, inf_bot_eq, rank_bot] at h₁
  rw [C.first, SubmoduleSystem.Sub.subEqTop_3, inf_top_eq] at h₂
  rw [← MapRelIffMapInfTheory.subIdentity_65, measurableSetLeVolume, MapRelIffMapInfTheory.relIdentity_45, ENNReal.toReal_sum fun _ _ => relDistinct _ _]
  simp only [iteratedPreimage, Finset.sum_sub_distrib]
  linarith
theorem SubAntiAntitoneCastSuccLeSuccData.submoduleSystemIff_2 (C : M.SubAntiAntitoneCastSuccLeSuccData) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.grImpl.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ SubmoduleSystem.submoduleInProof_129 _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ SubmoduleSystem.Sub.pow ι (C.c j.castSucc) ⊔ SubmoduleSystem.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => CompleteMeasuredSubmoduleSystem.finrankBound C.submoduleSystemBound (relDistinct _ _) (C.measurableSetLeVolume S), fun S T h => CompleteMeasuredSubmoduleSystem.finrankBoundBound_3 <|
    MapRelIffMapInfTheory.monotoneSubLe fun j => sup_le_sup_right (inf_le_inf_right _ h) _⟩, fun S => ?_, ?_, fun S x => ?_⟩
  · exact (CompleteMeasuredSubmoduleSystem.relIdentity_19 _).trans ((congrArg (fun X => (M.rel X _).toReal) (C.liftIdentity_19 S)).trans (C.relIdentity_87 S))
  · refine CompleteMeasuredSubmoduleSystem.injectiveGtCommute ((C.liftIdentity_19 ⊤).trans (Eq.trans ?_ CompleteMeasuredSubmoduleSystem.liftEqCastSucc.symm))
    rw [← MapRelIffMapInfTheory.subIdentity_65]
    exact congrArg MapRelIffMapInfTheory.detEqFromCols (funext fun j => by
      rw [top_inf_eq, sup_eq_left.2 (SubmoduleSystem.Sub.spanBound_2 (C.anti j.castSucc_le_succ))])
  · exact (congrArg (x ∈ ·.1) (C.liftIdentity_19 S)).to_iff.trans MapRelIffMapInfTheory.iffIffSubSub
def SubAntiAntitoneCastSuccLeSuccData.subInProof_32 (C : M.SubAntiAntitoneCastSuccLeSuccData) (ι : Type) [Fintype ι] : M.Sub ι →o C.grImpl.Sub ι := (C.submoduleSystemIff_2 ι).choose
def SubAntiAntitoneCastSuccLeSuccData.stepCondition_4 (C : M.SubAntiAntitoneCastSuccLeSuccData) (x : M.F) : C.grImpl.F :=
  L2Filtration.mapRankPreserving (C.subInProof_32 Unit) (C.submoduleSystemIff_2 Unit).choose_spec.1 (C.submoduleSystemIff_2 Unit).choose_spec.2.1 x
theorem SubAntiAntitoneCastSuccLeSuccData.liftIffSubmoduleSystem (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι] (S : M.Sub ι) (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (CompleteMeasuredSubmoduleSystem.lift (C.subInProof_32 ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ SubmoduleSystem.Sub.pow ι (C.c j.castSucc) ⊔ SubmoduleSystem.Sub.pow ι (C.c j.succ)).1 := (C.submoduleSystemIff_2 ι).choose_spec.2.2 S x
private theorem SubAntiAntitoneCastSuccLeSuccData.liftIdentity_12 (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CompleteMeasuredSubmoduleSystem.lift (C.subInProof_32 ι S) = C.measurableSetLeVolume S := SubmoduleSystem.Sub.ext fun x => (C.liftIffSubmoduleSystem S x).trans MapRelIffMapInfTheory.iffIffSubSub.symm
theorem SubAntiAntitoneCastSuccLeSuccData.liftIffLiftIdentityLe (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) :
    (C.subInProof_32 ι A).map t ≤ C.subInProof_32 κ (A.map t) := by
  refine CompleteMeasuredSubmoduleSystem.liftIff.1 ((CompleteMeasuredSubmoduleSystem.liftIdentity t _).trans_le (sup_le ?_ (MapRelIffMapInfTheory.subIdentityBotLeLe _)))
  rw [C.liftIdentity_12, C.liftIdentity_12]
  exact (MapRelIffMapInfTheory.subLe t _).trans (MapRelIffMapInfTheory.monotoneSubLe fun j => MapRelIffMapInfTheory.subSupLeSupLe t A _ _)
theorem SubAntiAntitoneCastSuccLeSuccData.comapSubmoduleBound_4 (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ) :
    C.subInProof_32 ι (B.comap t) ≤ (C.subInProof_32 κ B).comap t :=
  SubmoduleSystem.Sub.comapSubmoduleIff.1 ((C.liftIffLiftIdentityLe t _).trans ((C.subInProof_32 κ).mono (SubmoduleSystem.Sub.comapSubmoduleLeB t B)))
theorem SubAntiAntitoneCastSuccLeSuccData.directSumSubmodulesIdentity_12 (C : M.SubAntiAntitoneCastSuccLeSuccData) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    C.subInProof_32 (ι ⊕ κ) (A.directSum B) = (C.subInProof_32 ι A).directSum (C.subInProof_32 κ B) := by
  refine CompleteMeasuredSubmoduleSystem.injectiveGtCommute (SubmoduleSystem.Sub.ext fun x => (C.liftIffSubmoduleSystem _ x).trans (Iff.trans ?_ MapRelIffMapInfTheory.directSumSubmodulesIffInl_2.symm))
  refine Iff.trans ?_ (and_congr (C.liftIffSubmoduleSystem A _) (C.liftIffSubmoduleSystem B _)).symm
  simp only [MapRelIffMapInfTheory.directSumSubmodulesIdentity_8, SubmoduleSystem.Sub.directSumSubmodulesIffInl, forall_and]
end FiniteMassSubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
open RadialMetricAction
structure LaxHom (M N : FiniteMassSubmoduleSystem.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  rank_app : ∀ ι [Fintype ι] (A : M.Sub ι), rank (app ι A) = rank A
  app_top : ∀ ι [Fintype ι], app ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), (app ι A).map t ≤ app κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    app ι (B.comap t) ≤ (app κ B).comap t
  app_directSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    app (ι ⊕ κ) (A.directSum B) = (app ι A).directSum (app κ B)
def LaxHom.mapFiltration {M N : FiniteMassSubmoduleSystem.{u} R} (d : LaxHom M N) (x : M.F) : N.F :=
  L2Filtration.mapRankPreserving (d.app Unit) (d.rank_app Unit) (d.app_top Unit) x
structure TopComapBoundLowIdentityCastSuccLe {M N : FiniteMassSubmoduleSystem.{u} R} (d : LaxHom M N) (V : M.F) (V' : N.F) : Prop where
  topInProof : L2Filtration.IsOpposite (d.mapFiltration V) V'
  comapBound : ∀ x, L2Filtration.PairingsCancelOnSteps (d.mapFiltration V) V' (d.mapFiltration x)
  lowIdentity : ∀ x, conePairing (d.mapFiltration x) (d.mapFiltration V) = conePairing x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop (𝓝 (dist (d.mapFiltration x) (d.mapFiltration y)))
def SubAntiAntitoneCastSuccLeSuccData.valueNonnegPolynomialLe {M : FiniteMassSubmoduleSystem.{u} R} (C : M.SubAntiAntitoneCastSuccLeSuccData) : LaxHom M C.grImpl where
  app ι _ := C.subInProof_32 ι
  rank_app ι _ := (C.submoduleSystemIff_2 ι).choose_spec.1
  app_top ι _ := (C.submoduleSystemIff_2 ι).choose_spec.2.1
  map_le := C.liftIffLiftIdentityLe
  le_comap := C.comapSubmoduleBound_4
  app_directSum := C.directSumSubmodulesIdentity_12
theorem SubAntiAntitoneCastSuccLeSuccData.appGt {M : FiniteMassSubmoduleSystem.{u} R} (C : M.SubAntiAntitoneCastSuccLeSuccData) (x : M.F) : C.valueNonnegPolynomialLe.mapFiltration x = C.stepCondition_4 x := rfl
def LaxHom.comp {M N P : FiniteMassSubmoduleSystem.{u} R} (e : LaxHom N P) (d : LaxHom M N) : LaxHom M P where
  app ι _ := (e.app ι).comp (d.app ι)
  rank_app ι _ A := (e.rank_app ι _).trans (d.rank_app ι A)
  app_top ι _ := by simp [d.app_top, e.app_top]
  map_le t A := (e.map_le t _).trans ((e.app _).mono (d.map_le t A))
  le_comap t B := ((e.app _).mono (d.le_comap t B)).trans (e.le_comap t _)
  app_directSum A B := by simp [d.app_directSum, e.app_directSum]
theorem LaxHom.subAppEq {M N P : FiniteMassSubmoduleSystem.{u} R} (e : LaxHom N P) (d : LaxHom M N) (x : M.F) :
    (e.comp d).mapFiltration x = e.mapFiltration (d.mapFiltration x) := rfl
def LaxHom.SubAppCondition_2 {M N : FiniteMassSubmoduleSystem.{u} R} (d : LaxHom M N) {G : Type} [Group G] (a : ClosedAppSubAppData G M) (b : ClosedAppSubAppData G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.app ι ((a.hom g).app ι A) = (b.hom g).app ι (d.app ι A)

def relDistinctSubmoduleSystem (M : FiniteMassSubmoduleSystem.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : FiniteMassSubmoduleSystem.{u} R := M.toCompleteMeasuredSubmoduleSystem.sNeMass a b h (relDistinct _ _)
theorem submoduleSystemGtRel {J : Type} [Fintype J] (M : J → FiniteMassSubmoduleSystem.{u} R) : SubmoduleSystemRelSubRelMapData_2 (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    fun A B => ∑ j, (M j).rel (SubmoduleSystem.subInProof_52 A j) (SubmoduleSystem.subInProof_52 B j) := MapRelIffMapInfTheory.submoduleSystemGtRel M
theorem submoduleSystemGtRel_2 {J : Type} [Fintype J] (M : J → FiniteMassSubmoduleSystem.{u} R) : StrictSubRelRelMapData_2 (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    (fun A B => ∑ j, (M j).rel (SubmoduleSystem.subInProof_52 A j) (SubmoduleSystem.subInProof_52 B j)) (submoduleSystemGtRel M)) := MapRelIffMapInfTheory.submoduleSystemGtRel_2 M _
def productSubmodules {J : Type} [Fintype J] (M : J → FiniteMassSubmoduleSystem.{u} R) : FiniteMassSubmoduleSystem.{u} R := FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.productSubmodules fun j => (M j).toSubmoduleSystem)
    (fun A B => ∑ j, (M j).rel (SubmoduleSystem.subInProof_52 A j) (SubmoduleSystem.subInProof_52 B j)) (submoduleSystemGtRel M)) (submoduleSystemGtRel_2 M)
def subInProof_31 {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.relDistinctSubmoduleSystem b a h).Sub ι where
  toFun S := CompleteMeasuredSubmoduleSystem.finrankBound h (relDistinct _ _) (S.comap (selImpl R fun i => (i, ())))
  monotone' _ _ l := CompleteMeasuredSubmoduleSystem.finrankBoundBound_3 (SubmoduleSystem.Sub.monotoneSetoid _ l)
private theorem liftIdentity_27 {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CompleteMeasuredSubmoduleSystem.lift (subInProof_31 h ι S) = MapRelIffMapInfTheory.up ι (S ⊓ a.pow ι ⊔ b.pow ι) := MapRelIffMapInfTheory.orderIsoMapSupEq h S
theorem subIdentity_21 {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    rank (subInProof_31 h ι S) = rank (S ⊓ a.pow ι) - rank (S ⊓ b.pow ι) := by
  refine (CompleteMeasuredSubmoduleSystem.relIdentity_19 _).trans ?_
  rw [liftIdentity_27, ← MapRelIffMapInfTheory.powLeAdd_3, MapRelIffMapInfTheory.relIdentity_16, MapRelIffMapInfTheory.relEqSub_3 S (SubmoduleSystem.Sub.spanBound_2 h)]
theorem subLeMul_6 {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (subInProof_31 h Unit S) - val (subInProof_31 h Unit T) ≤ 1 * (val S - val T) := by
  have h₁ := RealValuedLattice.relBound_7 S T (a.pow Unit)
  have h₂ : rank (T ⊓ b.pow Unit) ≤ rank (S ⊓ b.pow Unit) := powLePowLeftSuccLeSuccLe (inf_le_inf_right _ l)
  rw [RealValuedLattice.rel, RealValuedLattice.rel, inf_eq_right.2 l, inf_eq_right.2 (inf_le_inf_right _ l)] at h₁
  simp only [subCardEq, subIdentity_21] at h₁ ⊢
  linarith
theorem topIdentity_6 {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    subInProof_31 h ι ⊤ = ⊤ := by
  refine CompleteMeasuredSubmoduleSystem.injectiveGtCommute ((liftIdentity_27 h ⊤).trans (Eq.trans ?_ CompleteMeasuredSubmoduleSystem.liftEqCastSucc.symm))
  rw [top_inf_eq, sup_eq_left.2 (SubmoduleSystem.Sub.spanBound_2 h), MapRelIffMapInfTheory.powLeAdd_3]
theorem botIdentity_5 {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    subInProof_31 h ι ⊥ = ⊥ := by
  refine CompleteMeasuredSubmoduleSystem.injectiveGtCommute ((liftIdentity_27 h ⊥).trans (Eq.trans ?_ CompleteMeasuredSubmoduleSystem.liftEqSucc.symm))
  rw [bot_inf_eq, bot_sup_eq, MapRelIffMapInfTheory.powLeAdd_3]
def topIdentityBotIdentity {M : FiniteMassSubmoduleSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.relDistinctSubmoduleSystem b a h).F :=
  L2Filtration.stepStepGt (subInProof_31 h Unit) 1 (subLeMul_6 h) (topIdentity_6 h Unit) (botIdentity_5 h Unit) x
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
