module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.AppSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι]

theorem onePointIdentity_5 (a : K) : BinaryForms.toZeroMatrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem onePointNeZero (a : K) : (BinaryForms.toZeroMatrix (a : OnePoint K)).det ≠ 0 := by simp [onePointIdentity_5]
theorem pairwiseNeOnePoint {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    BinaryForms.toZeroMatrix (c v : OnePoint K) 0 0 * BinaryForms.toZeroMatrix (c w : OnePoint K) 0 1 ≠
      BinaryForms.toZeroMatrix (c v : OnePoint K) 0 1 * BinaryForms.toZeroMatrix (c w : OnePoint K) 0 0 := fun v w hvw => by
  simpa [onePointIdentity_5] using (h.ne hvw).symm
theorem ceilNonposCastOne (U : M.Sub Unit) : BinaryForms.IsIntegerStepWithin (L2Filtration.ofLatticeElement U : M.F) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop U (by norm_num), L2Filtration.stepEqBot_3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2Filtration.stepEqBot_2, h₀, h₁]
def dataInProof_2 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) : BinaryForms.Data M k where
  g v := BinaryForms.toZeroMatrix (c v : OnePoint K)
  det v := onePointNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePoint h
  z v := L2Filtration.ofLatticeElement (U v)
  R _ := 1
  int v := ceilNonposCastOne (U v)
def subInProof_72 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit := z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def injectiveData (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((dataInProof_2 (ν ∘ σ) h fun v => subInProof_72 ϑ r (z (σ v)) v).h hM).fiber (s, 1)).shift (-(r * ϑ))
  else 0
open Classical in
def injectiveData_2 (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((dataInProof_2 (ν ∘ σ) h fun v => subInProof_72 ϑ r (z (σ v)) v).h hM).ringHomEqSupport
  else 0

end ArithmeticProofFramework.ResidueGeometry
