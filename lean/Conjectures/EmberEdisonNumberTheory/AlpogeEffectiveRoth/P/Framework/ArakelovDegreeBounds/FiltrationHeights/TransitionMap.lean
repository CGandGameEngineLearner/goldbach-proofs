module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace AppSubTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def supportLeCard (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem arithmeticActionIdentity_65 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ] (t : Matrix κ ι R)
    (x : ι × μ → W) (k : κ) (m : μ) : arithmeticAction W (supportLeCard μ t) x (k, m) = arithmeticAction W t (fun i => x (i, m)) k := by
  classical
  simp [supportLeCard, arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.one_apply]

section FamElimInrDepNilData
variable {M N : SubmoduleSystem.{u} R}
def detEqFromCols (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.pi Y).comap (selImpl R fun p : ι × J => (p.1, (), p.2))

theorem iffIffSubSub {Y : J → M.Sub ι} {x} : x ∈ (detEqFromCols Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  comapSubmoduleIff_2.trans submoduleSystemIff

theorem monotoneSubLe {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : detEqFromCols Y ≤ detEqFromCols Z := monotoneSetoid _ (subBound_5 h)

theorem subGt_2 (Y Z : J → M.Sub ι) : detEqFromCols (fun j => Y j ⊓ Z j) = detEqFromCols Y ⊓ detEqFromCols Z := by
  rw [detEqFromCols, subIdentity_8, Sub.comapSubmoduleIdentity_3, detEqFromCols, detEqFromCols]

theorem leAntisymmSupLeGt (Y Z : J → M.Sub ι) : detEqFromCols (fun j => Y j ⊔ Z j) = detEqFromCols Y ⊔ detEqFromCols Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (monotoneSubLe fun _ => le_sup_left) (monotoneSubLe fun _ => le_sup_right))
  choose a ha b hb e using fun j => addIff_3.1 (iffIffSubSub.1 hx j)
  exact addIff_3.2 ⟨fun p => a p.2.2 p.1, iffIffSubSub.2 ha, fun p => b p.2.2 p.1, iffIffSubSub.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem subIdentity_29 (U : J → M.Sub Unit) : (Sub.pi U).mvPolynomialIffEval ι = detEqFromCols fun j => (U j).pow ι :=
  aEqB fun x => by
    simp only [subIff_7, iffIffSubSub, aevalMemSubmodule_3]
    exact (forall_congr' fun _ => Sub.submoduleSystemIff).trans forall_comm

theorem comapSubmoduleIdentity_29 (t : Matrix κ ι R) (Y : J → M.Sub κ) : detEqFromCols (fun j => (Y j).comap t) =
    (detEqFromCols Y).comap (supportLeCard (Unit × J) t) :=
  aEqB fun x => by simp only [iffIffSubSub, Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_65]

theorem subGt_5 (t : Matrix κ ι R) (Y : J → M.Sub ι) : detEqFromCols (fun j => (Y j).map t) =
    (detEqFromCols Y).map (supportLeCard (Unit × J) t) := by
  refine aEqB fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.specIffTop.1 (iffIffSubSub.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, iffIffSubSub.2 hx, funext fun p => ?_⟩
    exact (arithmeticActionIdentity_65 t (fun p : ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact iffIffSubSub.2 fun j => ⟨_, iffIffSubSub.1 hx j, funext fun k => (arithmeticActionIdentity_65 t x k ((), j)).symm⟩

theorem appIdentity_21 (φ : M.Hom N) (Y : J → M.Sub ι) : φ.app _ (detEqFromCols Y) = detEqFromCols fun j => φ.app ι (Y j) := by
  rw [detEqFromCols, φ.app_comap, φ.appEqSub, detEqFromCols]

def transitionMapImpl (X : M.Sub (ι × Unit)) : M.Sub ι := X.comap (selImpl R Prod.fst)

theorem transitionMapIff {X : M.Sub (ι × Unit)} {x} : x ∈ (transitionMapImpl X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := comapSubmoduleIff_2

theorem transitionMapBound {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : transitionMapImpl X ≤ transitionMapImpl Y := monotoneSetoid _ h

theorem transitionMapIdentity_2 (X Y : M.Sub (ι × Unit)) : transitionMapImpl (X ⊓ Y) = transitionMapImpl X ⊓ transitionMapImpl Y := Sub.comapSubmoduleIdentity_3 _ X Y

theorem transitionMapIdentity_3 (X Y : M.Sub (ι × Unit)) : transitionMapImpl (X ⊔ Y) = transitionMapImpl X ⊔ transitionMapImpl Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (transitionMapBound le_sup_left) (transitionMapBound le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := addIff_3.1 (transitionMapIff.1 hx)
  exact addIff_3.2 ⟨fun i => a (i, ()), transitionMapIff.2 ha, fun i => b (i, ()), transitionMapIff.2 hb,
    funext fun i => congrFun e (i, ())⟩

theorem transitionMapIdentity_5 (U : M.Sub Unit) : transitionMapImpl (U.mvPolynomialIffEval ι) = U.pow ι :=
  aEqB fun x => by simp only [transitionMapIff, subIff_7, aevalMemSubmodule_3]

theorem transitionMapEqS (S : M.Sub ι) : transitionMapImpl (S.comap (selImpl R fun i => (i, ()))) = S :=
  aEqB fun _ => transitionMapIff.trans comapSubmoduleIff_2

theorem transitionMapIdentity_4 (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    transitionMapImpl (X.comap (supportLeCard Unit t)) = (transitionMapImpl X).comap t :=
  aEqB fun x => by
    rw [transitionMapIff, Sub.submoduleSystemIffArithmeticAction, Sub.submoduleSystemIffArithmeticAction, transitionMapIff]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => arithmeticActionIdentity_65 t _ p.1 p.2))

theorem transitionMapIdentity (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    transitionMapImpl (X.map (supportLeCard Unit t)) = (transitionMapImpl X).map t := by
  refine aEqB fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.specIffTop.1 (transitionMapIff.1 hy)
    exact ⟨fun i => x (i, ()), transitionMapIff.2 hx, funext fun k => (arithmeticActionIdentity_65 t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact transitionMapIff.2 ⟨_, transitionMapIff.1 hx, funext fun p => arithmeticActionIdentity_65 t _ p.1 p.2⟩
end FamElimInrDepNilData

section absSubNonpos
open FiniteMassSubmoduleSystem
variable {M : FiniteMassSubmoduleSystem.{u} R}

theorem equivRefl_6 (Y : J → M.Sub ι) : rank (M := M) (detEqFromCols Y) = ∑ j, rank (Y j) :=
  (comapSubmoduleSel ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (submoduleSystemEqSum Y)

theorem tendstoBound_4 (X : M.Sub (ι × Unit)) : rank (M := M) (transitionMapImpl X) = rank X := comapSubmoduleSel (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem liftBound_5 (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) : B.mvPolynomialIffEval ι ≤ CompleteMeasuredSubmoduleSystem.lift S :=
  CompleteMeasuredSubmoduleSystem.liftEqSucc.symm.trans_le (CompleteMeasuredSubmoduleSystem.liftIff.2 bot_le)

theorem liftBound_4 (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) : CompleteMeasuredSubmoduleSystem.lift S ≤ A.mvPolynomialIffEval ι :=
  (CompleteMeasuredSubmoduleSystem.liftIff.2 le_top).trans_eq CompleteMeasuredSubmoduleSystem.liftEqCastSucc

theorem liftIdentity (t : Matrix J ι R) (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) :
    CompleteMeasuredSubmoduleSystem.lift (S.map t : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub J) = (CompleteMeasuredSubmoduleSystem.lift S).map (supportLeCard κ t) ⊔ B.mvPolynomialIffEval J := CompleteMeasuredSubmoduleSystem.liftIdentity t S

theorem liftIdentity_6 (t : Matrix J ι R) (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub J) :
    CompleteMeasuredSubmoduleSystem.lift (S.comap t : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) = (CompleteMeasuredSubmoduleSystem.lift S).comap (supportLeCard κ t) ⊓ A.mvPolynomialIffEval ι :=
  CompleteMeasuredSubmoduleSystem.liftIdentity_6 t S

theorem liftRelIdentityEq (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) :
    rank S = rank (M := M) (CompleteMeasuredSubmoduleSystem.lift S) - rank (M := M) (B.mvPolynomialIffEval ι) :=
  (CompleteMeasuredSubmoduleSystem.relIdentity_19 S).trans (relEqSub (liftBound_5 S))
end absSubNonpos
end AppSubTheory

end ArithmeticProofFramework
