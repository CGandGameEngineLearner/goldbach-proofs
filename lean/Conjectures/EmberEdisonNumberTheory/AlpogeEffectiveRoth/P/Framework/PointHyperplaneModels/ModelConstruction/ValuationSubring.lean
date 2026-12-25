module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.Approx
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {ε : ℝ} (Φ : ZModTailDistSigData X ε)
variable {a' : Action (eventuallyFixingGL p) N} (c : ZModSubAppLeComapData (a.comp (valuationEqOne_7 p succSuccInjective)) a') (b' : N.F)

def valuationSubringInProof (v : FpSpace p) : N.F := c.toLaxHom.mapFiltration (Φ.H v) ⊞₂ b'
variable {c b'}
theorem valuationSubringIdentity_12 (hb' : ∀ g, a'.smul g b' = b') (g : eventuallyFixingGL p) {v : FpSpace p} (hvImpl : v ≠ 0) :
    a'.smul g (valuationSubringInProof Φ c b' v) = valuationSubringInProof Φ c b' (g.1 v) := by
  rw [valuationSubringInProof, coneIdentityActIdentityEq, hb', valuationSubringInProof, ← Φ.hToLinearMapIdentity g v hvImpl]
  exact congrArg (· ⊞₂ b') (c.zModEq g _).symm
theorem matrixIdentity_274 (hb' : ∀ g, a'.smul g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    conePairing (valuationSubringInProof Φ c b' (pointVector s)) (valuationSubringInProof Φ c b' (pointVector t)) = conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)) := by
  obtain ⟨g, hg₀, hg₁⟩ := existsSmulInvNeZero h
  rw [← matrixIdentity_104 a' g (valuationSubringInProof Φ c b' (e p 0)), valuationSubringIdentity_12 Φ hb' g (valueNeZero_3 0), valuationSubringIdentity_12 Φ hb' g (valueNeZero_3 1), hg₀, hg₁]

variable (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom Φ.b b')
include hc
theorem valuationSubringIdentity_31 (v : FpSpace p) : valuationSubringInProof Φ c b' v ⊞₂ c.toLaxHom.mapFiltration Φ.b = c.toLaxHom.mapFiltration (Φ.H v) :=
  hc.topInProof.symm.xIdentity_4 (hc.comapBound _).symm
theorem valuationSubringInProof_67 (v : FpSpace p) : L2Filtration.PairingsCancelOnSteps (c.toLaxHom.mapFiltration Φ.b) b' (valuationSubringInProof Φ c b' v) :=
  hc.topInProof.stepInProof (hc.comapBound _) hc.topInProof.constSmulConst
theorem matrixIdentity_760 (z : M.F) (v : FpSpace p) :
    conePairing (c.toLaxHom.mapFiltration z) (valuationSubringInProof Φ c b' v) = conePairing (c.toLaxHom.mapFiltration z) (c.toLaxHom.mapFiltration (Φ.H v)) - conePairing z Φ.b := by
  have h₁ := hc.topInProof.symm.matrixBound (hc.comapBound (Φ.H v)).symm (hc.comapBound z).symm
  rw [hc.topInProof.matrixIdentity_61 (hc.comapBound z), hc.lowIdentity] at h₁
  exact h₁
theorem matrixEqZero_95 {v : FpSpace p} (hvImpl : v ≠ 0) : conePairing (valuationSubringInProof Φ c b' v) (c.toLaxHom.mapFiltration Φ.b) = 0 := by
  rw [matrixIdentity, matrixIdentity_760 Φ hc, matrixIdentity, matrixEqPow]
  exact sub_eq_zero.2 ((hc.lowIdentity _).trans (matrixEqPow_2 Φ hvImpl))
theorem valuationSubringEqPow_2 {v : FpSpace p} (hvImpl : v ≠ 0) : radius (valuationSubringInProof Φ c b' v) ^ 2 = radius Φ.H₀ ^ 2 - radius Φ.b ^ 2 := by
  have h₁ := powEqMatrix (valuationSubringInProof Φ c b' v) (c.toLaxHom.mapFiltration Φ.b)
  rw [valuationSubringIdentity_31 Φ hc, matrixEqZero_95 Φ hc hvImpl, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq, matrixEqMatrixEq Φ hvImpl] at h₁
  linarith
theorem valuationSubringEqZero_3 : (valuationSubringInProof Φ c b' (e p 0)).firstMoment = 0 := by
  have h₁ := L2Filtration.addIdentity (valuationSubringInProof Φ c b' (e p 0)) (c.toLaxHom.mapFiltration Φ.b)
  rw [valuationSubringIdentity_31 Φ hc, matrixAntisymmEq, matrixAntisymmEq, matrixEqKeyEq] at h₁
  linarith
theorem matrixNonpos_3 (hb' : ∀ g, a'.smul g b' = b') {ξ : N.F} (hξ : ∀ᶠ n in atTop, a'.smul (subgroupZMod_5 p 0 n) ξ = ξ) :
    conePairing (valuationSubringInProof Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hξ
  obtain ⟨ex, htbImpl⟩ := Φ.elimNeZero.impCompApplyEq (addRightEmbedding m)
  have hc' : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c.toLaxHom (trdegEqCardinal ((fun n => Φ.H (e p n)) ∘ addRightEmbedding m)) b' := by rwa [htbImpl]
  have bound := fun n => (ex.powLeDist_6 hc' n).trans_eq (mul_comm _ _)
  refine tNonpos (ξ := ξ) bound fun i => ?_
  rw [← matrixIdentity_104 a' (subgroupZMod_5 p 0 (i + m)), hm _ (Nat.le_add_left m i), valuationSubringIdentity_12 Φ hb' _ (valueNeZero_3 0), equivIdentity_5,
    Equiv.swap_apply_left]
  rfl
theorem matrixNonpos_4 (hb' : ∀ g, a'.smul g b' = b') : conePairing (valuationSubringInProof Φ c b' (e p 0)) (valuationSubringInProof Φ c b' (e p 1)) ≤ 0 := by
  refine matrixNonpos_3 Φ hc hb' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [valuationSubringIdentity_12 Φ hb' _ (valueNeZero_3 1), equivIdentity_5, Equiv.swap_apply_of_ne_of_ne one_ne_zero hn.ne]
theorem valuationSubringEqMatrix {x x' : M.F} (ho : L2Filtration.IsOpposite x x') (hb : L2Filtration.PairingsCancelOnSteps x x' Φ.b) {v : FpSpace p}
    (hH : L2Filtration.PairingsCancelOnSteps x x' (Φ.H v)) : L2Filtration.PairingsCancelOnSteps (c.toLaxHom.mapFiltration x) (c.toLaxHom.mapFiltration x') (valuationSubringInProof Φ c b' v) ∧
      conePairing (valuationSubringInProof Φ c b' v) (c.toLaxHom.mapFiltration x) = conePairing (Φ.H v) x - conePairing Φ.b x := by
  obtain ⟨o, -, k⟩ := topDistIdentity hc ho hb
  obtain ⟨k', e, -⟩ := matrixIdentity_36 c.toLaxHom o hH
  refine ⟨o.stepInProof k' k, ?_⟩
  rw [matrixIdentity, matrixIdentity_760 Φ hc, matrixIdentity, matrixIdentity x]
  exact congrArg (· - _) e

theorem matrixBound_34 [IsAlgClosed K] (hM : M.mass = 1) (hl : X.IsBalancedAt 0 Φ.H₀) (t : ℝ≥0) :
    matrixInProof_54 (fun s => Φ.H (pointVector s) ⊞₂ t • X.h 0) ^ 2 ≤ matrixInProof_54 (fun s => valuationSubringInProof Φ c b' (pointVector s)) ^ 2 +
      (p + 1) ^ 2 * (radius Φ.b ^ 2 + t ^ 2 * radius (X.f 0) ^ 2 - 2 * t * conePairing Φ.b (X.f 0)) := by
  have l := (eqOrNeElim X 0).symm
  have lb := (eventuallyOfForall Φ hl).symm
  have logInProof_23 := fun s : OnePoint (ZMod p) => (matrixEqEventually Φ hl (valueNeZero_5 s)).symm
  obtain ⟨o, cardFactorial, kb'⟩ := topDistIdentity hc l lb
  have primeWittVector_2 := fun s => valuationSubringEqMatrix Φ hc l lb (logInProof_23 s)
  have addBoundMinpolyIdentity := o.smul t
  have label : ∀ s, c.toLaxHom.mapFiltration (Φ.H (pointVector s) ⊞₂ t • X.h 0) =
      valuationSubringInProof Φ c b' (pointVector s) ⊞₂ (c.toLaxHom.mapFiltration Φ.b ⊞₂ t • c.toLaxHom.mapFiltration (X.h 0)) := fun s => by
    rw [← addBoundMinpolyIdentity.elimShiftEq (o.smulStepCondition (primeWittVector_2 s).1 t) (o.smulStepCondition cardFactorial t), valuationSubringIdentity_31 Φ hc, antisymmMatrixBoundEq,
      matrixEq]
    rw [matrixEq, matrixIdentity_2, matrixIdentity_2, (matrixIdentity_36 c.toLaxHom o (logInProof_23 s)).2.1]
  have supportIdentity : ∀ s, conePairing (valuationSubringInProof Φ c b' (pointVector s)) (c.toLaxHom.mapFiltration Φ.b ⊞₂ t • c.toLaxHom.mapFiltration (X.h 0)) = 0 := fun s => by
    have h₁ : conePairing Φ.H₀ (X.h 0) = conePairing Φ.b (X.h 0) := by
      rw [l.symm.matrixIdentity_61 hl, l.symm.matrixIdentity_61 lb.symm, matrixIdentity_197 Φ hl]
    rw [o.matrixIdentity_151 cardFactorial (primeWittVector_2 s).1 t, matrixEqZero_95 Φ hc (valueNeZero_5 s), (primeWittVector_2 s).2,
      matrixIdentity_329 Φ (zModEq_2 X) (valueNeZero_5 s), h₁, sub_self, mul_zero, add_zero]
  have level : radius (c.toLaxHom.mapFiltration Φ.b ⊞₂ t • c.toLaxHom.mapFiltration (X.h 0)) ^ 2 =
      radius Φ.b ^ 2 + t ^ 2 * radius (X.f 0) ^ 2 - 2 * t * conePairing Φ.b (X.f 0) := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq, l.symm.addMonoidAlgebraEqSupport,
      (matrixIdentity_36 c.toLaxHom o lb).2.1, l.symm.matrixIdentity_61 lb.symm]
    ring
  have split := matrixIdentity_366 ((subAppEq_2 c.toLaxHom).trans hM) (fun s => valuationSubringInProof Φ c b' (pointVector s))
    (addBoundMinpolyIdentity.box hc.topInProof (o.smulStepCondition cardFactorial t) (o.smulStepCondition kb' t))
    (fun s => addBoundMinpolyIdentity.boxHz hc.topInProof (o.smulStepCondition cardFactorial t) (o.smulStepCondition kb' t) (o.smulStepCondition (primeWittVector_2 s).1 t)
      (valuationSubringInProof_67 Φ hc _)) (Finset.sum_eq_zero fun s _ => supportIdentity s)
  have up := matrixBound_16 hM c.toLaxHom fun s => Φ.H (pointVector s) ⊞₂ t • X.h 0
  rw [← level]
  refine (pow_le_pow_left₀ (valueNonneg _) up 2).trans_eq (Eq.trans ?_ split)
  exact congrArg (fun z => matrixInProof_54 z ^ 2) (funext label)

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
