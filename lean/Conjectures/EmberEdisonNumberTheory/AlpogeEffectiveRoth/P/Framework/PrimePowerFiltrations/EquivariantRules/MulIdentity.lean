module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.TowerConstants
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

section AevalIdentityDenseConditionCondition
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def rangeBound (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def onePointInfinite (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem rangeBoundIdentity_5 (z : Fin k → M.F) (s : ℤ) :
    hZImpl p c z s = frobeniusLimit p (rangeBound K c) (onePointInfinite c z) ((s : K) : OnePoint K) := rfl
omit [Infinite K] in
private theorem rangeBoundIffOnePoint {v : OnePoint K} : v ∈ rangeBound K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [rangeBound]

variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem onePointIdentity_32 (z : Fin k → M.F) (i : Fin k) : onePointInfinite c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [onePointInfinite, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]
omit [Infinite K] in
private theorem coeffEqRange {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ rangeBound K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)
private theorem rangeBoundIdentity_6 {z : Fin k → M.F} {w : OnePoint K → M.F} (h : ∀ i, w ((c i : K) : OnePoint K) = z i)
    (s : ℤ) : hZImpl p c z s = frobeniusLimit p (rangeBound K c) w ((s : K) : OnePoint K) := by
  refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
  obtain ⟨i, rfl⟩ := rangeBoundIffOnePoint.1 hvImpl
  exact (onePointIdentity_32 hc z i).trans (h i).symm

theorem distBound_19 (z z' : Fin k → M.F) (s : ℤ) : dist (hZImpl p c z s) (hZImpl p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  refine (distBound_8 p (rangeBound K c) (onePointInfinite c z) (onePointInfinite c z') _).trans_eq ?_
  simp only [coeffEqRange hc, onePointIdentity_32 hc]
theorem sumBound_9 (z : Fin k → M.F) (s : ℤ) : radius (hZImpl p c z s) ≤ ∑ v, radius (z v) := by
  refine (sumBound_5 p (rangeBound K c) (onePointInfinite c z) _).trans_eq ?_
  simp only [coeffEqRange hc, onePointIdentity_32 hc]
theorem appInProof {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ S : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S) (z : Fin k → M.F) (s : ℤ) :
    hZImpl p c (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z v)) s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (hZImpl p c z s) := by
  rw [rangeBoundIdentity_6 p hc (w := fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (onePointInfinite c z v)) fun i => by rw [onePointIdentity_32 hc]]
  exact appRangeCondition p _ _ _ φ hφ
theorem rangeBoundOnePointEq (hM : M.mass = 1) (D : BinaryForms.Data M k) (hg : ∀ v, D.g v = BinaryForms.toZeroMatrix ((c v : K) : OnePoint K)) (s : ℤ) :
    hZImpl p c D.z s = (D.h hM).fiber ((s : K), 1) :=
  singleLeSumZeroLeEq p (rangeBound K c) (onePointInfinite c D.z) _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => rangeBoundIffOnePoint)
    (fun v => by simp [BinaryForms.Data.natDegreeNeEval, hg, BinaryForms.toZeroMatrix, BinaryForms.homogeneousCoords]) fun v => (onePointIdentity_32 hc _ v).symm
theorem mulIdentity_245 {a a' : M.F} (h : L2Filtration.IsOpposite a a') {y : Fin k → M.F} (hy : ∀ v, L2Filtration.PairingsCancelOnSteps a a' (y v)) (α : ℝ≥0)
    (s : ℤ) : hZImpl p c (fun v => y v ⊞₂ α • a) s = hZImpl p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  rw [rangeBoundIdentity_6 p hc (w := fun v => onePointInfinite c y v ⊞₂ α • a) fun i => by rw [onePointIdentity_32 hc],
    sumIdentity_6 p _ _ _ h (fun v hvImpl => ?_) fun _ => α, coeffEqRange hc, rangeBoundIdentity_5]
  · simp
  · obtain ⟨i, rfl⟩ := rangeBoundIffOnePoint.1 hvImpl
    rw [onePointIdentity_32 hc]
    exact hy i
end AevalIdentityDenseConditionCondition

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ Δ : Type}
theorem appActGt {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (g : mixedRenamingGroup) (z : Fin k → W.M.F) (s : ℤ) : g • hZImpl p c z s = hZImpl p c (fun v => g • z v) s :=
  (appInProof p hc (W.act.hom g) (W.rank_act g Unit) z s).symm
theorem injectiveAlgebraicClosure {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    {Z : MixedSampleSpace → Γ} {z : Fin k → W.M.F} (hz : ∀ v, IsFixedByStabilizer Z (z v)) (s : ℤ) : IsFixedByStabilizer Z (hZImpl p c z s) := fun g hg => by
  rw [appActGt hc]
  exact congrArg (hZImpl p c · s) (funext fun v => hz v g hg)
theorem injectiveGtAlgebraicClosure (hp : 7 ≤ p) : Function.Injective fun i => ((toNNRealSubmodule i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i i' h
  have lt : ∀ i, toNNRealSubmodule i ∈ Set.Iio p := fun i => by
    have : toNNRealSubmodule i ≤ 3 := by revert i; decide
    exact Set.mem_Iio.2 (by omega)
  have inj : Function.Injective toNNRealSubmodule := by decide
  simp only [Int.cast_natCast] at h
  exact inj (CharP.natCast_injOn_Iio (AlgebraicClosure (ZMod p)) p (lt i) (lt i') h)
variable [W.IsDense]
theorem mulIdentity_104 [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E)
    (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, IsFixedByStabilizer Z (y v)) (α : ℝ≥0) (s : ℤ) :
    hZImpl p c (fun v => α • entropyFiltration W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • entropyFiltration W E ⊞₂ hZImpl p c y s := by
  obtain ⟨B, hB, hZ'⟩ := hE.rangeIdentity hi
  simp only [← hB.top, boxMidIdentityEq (_ • B.top W)]
  exact mulIdentity_245 p hc B.topInProof (fun v => FamElimInrDepNilData.lamInProof_4 ((hy v).existsMvPolynomialAeval hZ')) α s

end ArithmeticProofFramework.ResidueGeometry
