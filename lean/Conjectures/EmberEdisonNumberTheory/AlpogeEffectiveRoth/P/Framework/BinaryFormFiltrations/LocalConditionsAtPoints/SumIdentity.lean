module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubSat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.NatAbsLeStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem stepIdentity_55 {k' : ℕ} (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.saturatedFiltration.step (a + (∑ v, q v : ℤ)) = D.saturatedFiltration.step a := by
  let R : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R' : Fin k' → ℕ := Function.extend e (fun v => (R v + q v).toNat) 0
  have hR : ∀ v, (R' (e v) : ℤ) = R v + q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have hR0Impl : ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int : ∀ v, IsIntegerStepWithin (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have isIntegralIff : ∀ w, IsIntegerStepWithin (D'.z w) (R' w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).natAbsInProof (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, hR0Impl w hw]
      exact IsIntegerStepWithin.aevalIff
  have sum : ((∑ w, R' w : ℕ) : ℤ) = (∑ v, R v : ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' hR0Impl fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← SubSatTheory.dataEqStep D R int, ← SubSatTheory.dataEqStep D' R' isIntegralIff]
  exact SubSatTheory.stepIdentity_39 (SubSatTheory.nodeLabEq (D := SubSatTheory.dataInProof_4 D R int) (D' := SubSatTheory.dataInProof_4 D' R' isIntegralIff) hg hz h0 hR hR0Impl) sum a
theorem natAbsIdentity_4 {k' : ℕ} (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.saturatedFiltration.fiber (c • p) = (D.saturatedFiltration.fiber p).shift (∑ v, q v : ℤ) := by
  refine L2Filtration.ext (funext fun a => ?_)
  change (D'.saturatedFiltration.step a).fiber (c • p) = (D.saturatedFiltration.step (a - (∑ v, q v : ℤ))).fiber p
  rw [SaturatedFamily.matrixMatrixIdentityEq _ p hc, ← BinaryForms.stepIdentity_55 D D' e q hg hz h0, sub_add_cancel]
theorem stepBoundInProof_12 (D D' : Data M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.saturatedFiltration.step a ≤ D'.saturatedFiltration.step a := fun e => by
  simpa only [SubmoduleSystem.Sub.aIdentity_4] using
    SubSatTheory.stepBoundInProof_27 (f := 1) hg.symm (fun v b => (SubmoduleSystem.Sub.aIdentity_4 _).trans_le (hz v b)) a e
theorem stepIdentity_52 (D D' : Data M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.saturatedFiltration.step a = (D.saturatedFiltration.step a).algebraMapInProof_7 γ := by
  have int : ∀ v, IsIntegerStepWithin (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← SubSatTheory.dataEqStep D' D.R int]
  exact SubSatTheory.algebraMapIdentity_98 (D' := SubSatTheory.dataInProof_4 D' D.R int) γ hg hz rfl _
theorem addIdentity_63 (D D' : Data M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.saturatedFiltration.fiber p = D.saturatedFiltration.fiber (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  L2Filtration.ext (funext fun a => (congrArg (SaturatedFamily.fiber · p)
    (stepIdentity_52 D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (SaturatedFamily.algebraMapEqAdd _ _ p))
theorem appData_2 {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (D : Data M k) (D' : Data N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteMassSubmoduleSystem.mapFiltration φ hφ (D.z v)) (a : ℝ) :
    D'.saturatedFiltration.step a = (D.saturatedFiltration.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := SubSatTheory.existsMaxInt D D'
  rw [← SubSatTheory.dataEqStep D R h, ← SubSatTheory.dataEqStep D' R h']
  exact SaturatedFamily.ext (funext (SubSatTheory.appIdentity_35 (fun ι _ => appISupCongr φ hφ ι) (D := SubSatTheory.dataInProof_4 D R h) (D' := SubSatTheory.dataInProof_4 D' R h') hg
    (fun v b => congrArg (L2Filtration.step · b) (hz v)) rfl _))
theorem appData {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (D : Data M k) (D' : Data N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteMassSubmoduleSystem.mapFiltration φ hφ (D.z v)) (p : K × K) :
    D'.saturatedFiltration.fiber p = FiniteMassSubmoduleSystem.mapFiltration φ hφ (D.saturatedFiltration.fiber p) :=
  L2Filtration.ext (funext fun a => (congrArg (SaturatedFamily.fiber · p) (appData_2 φ hφ D D' hg hz a)).trans (SaturatedFamily.appIdentity_5 _ φ hφ p))
theorem dataIdentityDataLe {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.mapFiltration (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    radius (D.saturatedFiltration.fiber p) ≤ radius (D'.saturatedFiltration.fiber p') := by
  obtain ⟨R, h, h'⟩ := SubSatTheory.existsMaxInt D D'
  rw [← SubSatTheory.dataIdentity_2 D R h, ← SubSatTheory.dataIdentity_2 D' R h']
  set D₁ := SubSatTheory.dataInProof_4 D R h
  set D₁' := SubSatTheory.dataInProof_4 D' R h'
  have range : D₁'.sumR = D₁.sumR := rfl
  have meanInProof : ∑ v, (D₁'.z v).firstMoment = ∑ v, (D₁.z v).firstMoment :=
    Finset.sum_congr rfl fun v _ => (congrArg L2Filtration.firstMoment (hz v)).trans (d.matrixEq_3 _)
  have addBound_58 := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * D₁.sumR)) =>
    (d.rank_app _ _).ge.trans (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (leIInfSubLe d D₁ D₁' hg rfl hz (e + 1)))
  rw [D₁.rangeEqSum hp, ← range, D₁'.rangeEqSum hp', meanInProof, d.eNNRealLeMetric] at addBound_58
  exact (sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 (by linarith)
theorem stepDistinct (D : Data M k) (f : M.toSubmoduleSystem.subalgebraEnd) (hf : ∀ v a, ((D.z v).step a).subInProof_3 f ≤ (D.z v).step a) :
    (∀ e, (D.sections e).subInProof_3 f ≤ D.sections e) ∧ (∀ e e', (D.saturatedHullFamily e e').subInProof_3 f ≤ D.saturatedHullFamily e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.saturatedFiltration.fiber p).step a).subInProof_3 f ≤ (D.saturatedFiltration.fiber p).step a :=
  ⟨SubSatTheory.labLe rfl rfl hf, SubSatTheory.lLeSubSatLe rfl rfl hf, fun p _ a => SubSatTheory.iSupMonoTransLeLe (SubSatTheory.stepBoundInProof_27 rfl hf a) p⟩
theorem wordSubmoduleSystem (n n' : M.F) (hn : L2Filtration.IsOpposite n n') (D : Data M k) (hk : ∀ v, L2Filtration.PairingsCancelOnSteps n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : L2Filtration.PairingsCancelOnSteps n n' (D.saturatedFiltration.fiber p) := fun a => by
  have word : SubmoduleSystem.GeneratedBy {U | L2Filtration.PairingsCancelAt n n' U} Unit ((D.saturatedFiltration.fiber p).step a) := by
    rw [D.stepIdentity_4, D.isSaturatedIdentity _ hp]
    exact (D.submoduleSystem_2 (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [FiniteMassSubmoduleSystem.xIdentity_28] using FiniteMassSubmoduleSystem.genXIdentity hn (fun _ hU => hU) word
theorem sumIdentity_84 (c : TopIntSmulSubData M) (D D' : Data M k) (hg : D'.g = D.g)
    (hk : ∀ v, L2Filtration.PairingsCancelOnSteps c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.saturatedFiltration.fiber p = D.saturatedFiltration.fiber p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, supportIdentity, total, evalDistinct, steps, -, comapBound⟩ := c.iccIff
  refine (L2Filtration.zIdentity_6 (SubSatTheory.stepBoundInProof_26 supportIdentity total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let TrdegOverCondition : Data M k :=
      { D with z := fun v => (D.z v).shift (a v * m : ℤ), R := _, int := fun v => (D.int v).natAbsInProof _ }
    have shift := stepIdentity_55 D TrdegOverCondition (.refl _) (fun v => a v * m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.saturatedFiltration.step b).fiber p).subInProof_3 (π m) ≤ _
    rw [← shift]
    refine SubSatTheory.iSupMonoTransLeLe (SubSatTheory.stepBoundInProof_27 (D := TrdegOverCondition) hg (fun v b' => ?_) _) p
    rw [hz]
    exact SubSatTheory.natAbsLeStep evalDistinct (fun b'' => (comapBound _).1 (hk v b'')) (a v) m b'
  · simp only [D.sumIdentity_3 hp, D'.sumIdentity_3 hp, hz, L2Filtration.addIdentity, L2Filtration.mulIdentity_2, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end BinaryForms
end ArithmeticProofFramework
