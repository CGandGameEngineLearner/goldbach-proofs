module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

variable {ι : Type} [Fintype ι]

def mulExpect (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem valueNonneg_81 (f : ι → ℝ) : 0 ≤ mulExpect f := Real.sqrt_nonneg _

theorem powIdentity_94 (f : ι → ℝ) : mulExpect f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

theorem aBound_2 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : mulExpect f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩

theorem sqrtLeSqrtExpectLeExpectLe {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : mulExpect f ≤ mulExpect g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)

theorem cIdentity_9 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : mulExpect (fun _ : ι => c) = c := by
  rw [mulExpect, Fintype.expect_const, Real.sqrt_sq hc]

theorem mulIdentity_335 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : mulExpect (fun i => c * f i) = c * mulExpect f := by
  simp only [mulExpect, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem addBound_235 (f g : ι → ℝ) : mulExpect (fun i => f i + g i) ≤ mulExpect f + mulExpect g := by
  refine aBound_2 (add_nonneg (valueNonneg_81 f) (valueNonneg_81 g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ mulExpect f * mulExpect g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (valueNonneg_81 f) (valueNonneg_81 g))).2
    rw [mul_pow, powIdentity_94, powIdentity_94]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, powIdentity_94]
  linarith

theorem addBound_106 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : mulExpect f ≤ mulExpect g + (c + mulExpect e) :=
  calc mulExpect f ≤ mulExpect fun i => g i + (c + e i) := sqrtLeSqrtExpectLeExpectLe h₀ h
    _ ≤ mulExpect g + mulExpect fun i => c + e i := addBound_235 _ _
    _ ≤ mulExpect g + (mulExpect (fun _ : ι => c) + mulExpect e) := by gcongr; exact addBound_235 _ _
    _ = mulExpect g + (c + mulExpect e) := by rw [cIdentity_9 hc]

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
