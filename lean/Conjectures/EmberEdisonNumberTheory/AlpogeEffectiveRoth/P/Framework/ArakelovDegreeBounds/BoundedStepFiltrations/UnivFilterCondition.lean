module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

def StepCondition {L : Type*} [CompleteRankLattice L] (z : L2Filtration L) (R : ℝ) : Prop := z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def StepStepConditionCondition {L : Type*} [CompleteRankLattice L] (z : L2Filtration L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ StepCondition z R

variable {K : Type} [Field K] [Infinite K]

structure SubBoundedLatticeHomData (M : FiniteMassSubmoduleSystem.{0} K) (hM : M.mass = 1) where
  S : Type
  [rk : CompleteRankLattice S]
  hOneIdentity_3 : totalRank S = 1
  ev : K → S →o M.Sub Unit
  aevalEqEval_2 : ∀ s x, val (ev s x) = val x
  specMapIdentity_4 : ∀ s, ev s ⊤ = ⊤
  coeffEqSupport : BoundedLatticeHom (M.Sub Unit) S
  hUIdentity : ∀ s U, ev s (coeffEqSupport U) = U
  dg : S → ℝ≥0∞
  valueEqZero_43 : ∀ U, dg (coeffEqSupport U) = 0
  cBound_2 : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞), Tendsto (fun i => RealValuedLattice.rankDistance (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤ dg x + dg y
  push : ∀ φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem, (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧ (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : BinaryForms.Data M k), ∃ h : L2Filtration S,
    (∀ s a, ev s (h.step a) = ((D.h hM).fiber (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).ringHomEqSupport ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = L2Filtration.ofLatticeElement (U v)) →
      (∀ v, D.g v = BinaryForms.toZeroMatrix (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ conePairing (L2Filtration.ofLatticeElement x) h
attribute [instance] SubBoundedLatticeHomData.rk

namespace SubBoundedLatticeHomData
variable {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} (L : SubBoundedLatticeHomData M hM)
def evalIdentity_14 (s : K) (ξ : L2Filtration L.S) : M.F := L2Filtration.mapRankPreserving (L.ev s) (L.aevalEqEval_2 s) (L.specMapIdentity_4 s) ξ
def stepSub_2 (ξ : L2Filtration L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem orderHomClassMonoEq (U : M.Sub Unit) : val (L.coeffEqSupport U) = val U := by rw [← L.aevalEqEval_2 0, L.hUIdentity]
def constantCoeffIdentity_2 (x : M.F) : L2Filtration L.S :=
  L2Filtration.mapRankPreserving (⟨L.coeffEqSupport, OrderHomClass.mono L.coeffEqSupport⟩ : M.Sub Unit →o L.S) L.orderHomClassMonoEq L.coeffEqSupport.map_top' x
variable {ι : Type} [Fintype ι]
def subalgebraEnd_2 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2Filtration L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.evalIdentity_14 (ν i) ξ) ^ 2) / 2 + ϑ * (L.stepSub_2 ξ).toReal
def matrixEvalIdentity (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2Filtration L.S) : ℝ :=
  (𝔼 i, conePairing (z i) (L.evalIdentity_14 (ν i) ξ)) - ϑ * (L.stepSub_2 ξ).toReal
def StepSubSubalgebraEndCondition (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2Filtration L.S) : Prop :=
  L.stepSub_2 ξ ≠ ∞ ∧ ∀ ζ, L.stepSub_2 ζ ≠ ∞ → L.subalgebraEnd_2 ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.subalgebraEnd_2 ν ϑ z ζ
end SubBoundedLatticeHomData

open Classical in
def UnivFilterCondition {ι K : Type} [Fintype ι] (ν : ι → K) (π : ℝ) : Prop :=
  ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι

end ArithmeticProofFramework.ResidueGeometry
