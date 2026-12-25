module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M N P : FiniteMassSubmoduleSystem.{u} R}
open RadialMetricAction
section repInProof_9
variable (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
@[simp] theorem coneEqApp (x : M.F) (a : ℝ) : (mapFiltration φ h x).step a = φ.app Unit (x.step a) := rfl
theorem isometryCone : Isometry (mapFiltration φ h) := .of_dist_eq (L2Filtration.distIdentity_30 _ _ _ φ.appIdentity)
theorem coneIdentity (x y : M.F) : mapFiltration φ h (x ⊞₂ y) = mapFiltration φ h x ⊞₂ mapFiltration φ h y :=
  L2Filtration.rangeStepEq_2 _ _ _ φ.appIdentity x y
theorem coneIdentity_2 (t : ℝ≥0) (x : M.F) : mapFiltration φ h (t • x) = t • mapFiltration φ h x := L2Filtration.lipschitzWithMkOneEq _ _ _ t x
theorem coneEqZero : mapFiltration φ h 0 = 0 := L2Filtration.valueEqZero_47 _ _ _
theorem matrixIdentity_43 (x y : M.F) : conePairing (mapFiltration φ h x) (mapFiltration φ h y) = conePairing x y := L2Filtration.matrixIdentity_92 _ _ _ φ.appIdentity x y
theorem coneIdentity_3 (x : M.F) : (mapFiltration φ h x).rankMeasure = x.rankMeasure := L2Filtration.stepIdentityEq _ _ _ x
theorem coneIdentity_6 (A : ℝ≥0) (x : M.F) : mapFiltration φ h (x.truncate A) = (mapFiltration φ h x).truncate A := L2Filtration.stepIdentityApplyIteEq_2 _ _ _ A x
theorem coneInProof_5 {x x' : M.F} (e : L2Filtration.IsOpposite x x') : L2Filtration.IsOpposite (mapFiltration φ h x) (mapFiltration φ h x') :=
  e.isometryOfDistEq _ _ _ ((isometryCone φ h).dist_eq x x')
end repInProof_9

structure ClosedAppSubAppData (G : Type) [Group G] (M : FiniteMassSubmoduleSystem.{u} R) extends SubmoduleSystem.Action G M.toSubmoduleSystem where
  logLeNatAbs : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((hom g).app ι S) = FiniteMassSubmoduleSystem.rank S
namespace ClosedAppSubAppData
variable {G : Type} [Group G] (a : ClosedAppSubAppData G M)
theorem coneStep (g : G) : SubAppCondition (a.hom g) := a.logLeNatAbs g
def linearMapIff (g : G) (x : M.F) : M.F := mapFiltration (a.hom g) (a.logLeNatAbs g Unit) x
@[simp] theorem stepEqApp (g : G) (x : M.F) (c : ℝ) : (a.linearMapIff g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem xIdentity_9 (x : M.F) : a.linearMapIff 1 x = x := L2Filtration.ext (funext fun _ => a.one Unit _)
theorem mulIdentity_47 (g h : G) (x : M.F) : a.linearMapIff (g * h) x = a.linearMapIff g (a.linearMapIff h x) :=
  L2Filtration.ext (funext fun _ => a.mul g h Unit _)
@[reducible] def mulActionInProof : MulAction G M.F where
  smul := a.linearMapIff
  one_smul := a.xIdentity_9
  mul_smul := a.mulIdentity_47
theorem continuousContinuousEq (g : G) (x y : M.F) : a.linearMapIff g (x ⊞₂ y) = a.linearMapIff g x ⊞₂ a.linearMapIff g y := coneIdentity _ _ x y
theorem valueEqZero_66 (g : G) : a.linearMapIff g 0 = 0 := coneEqZero _ _
def comapSubmodule {H : Type} [Group H] (f : H →* G) : ClosedAppSubAppData H M := ⟨a.toAction.comapSubmodule f, fun h => a.logLeNatAbs (f h)⟩
@[simp] theorem comapSubmoduleIdentity_60 {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.comapSubmodule f).linearMapIff h x = a.linearMapIff (f h) x := rfl
end ClosedAppSubAppData
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
