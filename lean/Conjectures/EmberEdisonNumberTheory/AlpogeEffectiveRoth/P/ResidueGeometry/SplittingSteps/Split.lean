module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.DistLeAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {K : Type} [Field K] [Infinite K] {W : GaussianGeometry K}

theorem distBound_69 (L : SubBoundedLatticeHomData W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    (g : mixedRenamingGroup) {z z' : ι → W.M.F} {ξ finiteIndexInProof : L2Filtration L.S} (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (h' : L.StepSubSubalgebraEndCondition ν ϑ z' finiteIndexInProof) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, UnivFilterCondition ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, StepCondition (z i) R) (c : K) :
    dist (g • L.evalIdentity_14 c ξ) (L.evalIdentity_14 c finiteIndexInProof) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := InjInjectivePadicValNatData.subEqApp L g
  obtain ⟨ζ, hζ, -⟩ := L.existsMatrixIsUnit hν pos hR hπ (fun i => g • z i) fun i => (stepCondition_3 (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ hValuePos_4 h hζ]
  exact (L.distBound_40 c ζ finiteIndexInProof).trans ((hζ.evalBoundInProof h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
theorem submoduleMatrix_47 (L : SubBoundedLatticeHomData W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    {Z : MixedSampleSpace → Γ} {z : ι → W.M.F} (hz : ∀ i, IsFixedByStabilizer Z (z i)) {ξ : L2Filtration L.S} (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (c : K) :
    IsFixedByStabilizer Z (L.evalIdentity_14 c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := InjInjectivePadicValNatData.subEqApp L g
  rw [← ev, ← push ν ϑ z ξ ξ hValuePos_4 h (by simpa only [hz _ g hg] using h)]

private theorem lamBound_30 (c : ℕ) : ∀ᶠ s : Sc in subIff_2, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.tiImpl (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.tiImpl (c + 1) ^ 2 := by
  filter_upwards [cLeLam 20, cBound 1, lamBound 64 (14 * c + 6)] with s hl hJ₁ hJImpl
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.tiImpl, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.tiImpl (c + 1) ^ 2 := by rw [Sc.tiImpl, inv_pow]; field_simp; ring

theorem split (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ {K : Type} [Field K] [Infinite K] (W : GaussianGeometry K) [W.IsDense]
    (L : SubBoundedLatticeHomData W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : MixedSampleSpace → Γ) (Z : MixedSampleSpace → Δ) (x pointSubmodule z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ mvPolynomialInProof_1018 ξ : L2Filtration L.S),
    UnivFilterCondition ν s.J⁻¹ → s.tiImpl c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → IsUniformLocal E → Indep E Z →
    (∀ i, IsPolarToInvariants (x i) ∧ IsFixedByStabilizer E (x i) ∧ StepCondition (pointSubmodule i) R ∧ dist (pointSubmodule i) (x i) ≤ s.tiImpl (c + 1)) → IsPolarToInvariants x₀ → IsFixedByStabilizer E x₀ →
    (∀ i, IsFixedByStabilizer Z (z i) ∧ StepCondition (z i) R ∧ radius (z i) ≤ m) →
    StepCondition χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalIdentity_14 (ν i) χ) (x i) ≤ 3) → dist (L.evalIdentity_14 c₀ χ) x₀ ≤ 3 →
    L.StepSubSubalgebraEndCondition ν ϑ z mvPolynomialInProof_1018 → StepCondition mvPolynomialInProof_1018 R → L.StepSubSubalgebraEndCondition ν ϑ (fun i => pointSubmodule i ⊞₂ z i) ξ → StepCondition ξ (2 * R) →
    dist (L.evalIdentity_14 c₀ ξ) (x₀ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [lamBound_30 c] with s ⟨hl, hJImpl, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x pointSubmodule z x₀ c₀ χ mvPolynomialInProof_1018 ξ
    hν hValuePos_4 hR _ hE hi hx n₀ f₀ hz hχ fin stepSub_4 isOpenMemTarget distLeMul_2 h₀ r₀ h r
  have pos : 0 < s.lam := by linarith
  have hLeTransIdentity_21 : 0 ≤ ϑ := le_trans (by unfold Sc.tiImpl; positivity) hValuePos_4
  have hLamEqBy_3 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hValuePos_4 (by positivity))
    rw [Sc.tiImpl, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.tiImpl (c + 1) ≤ 1 / 20 := by
    rw [Sc.tiImpl, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact InjInjectivePadicValNatData.distLeAdd_8 hν (by positivity) (one_le_pow₀ (by linarith)) hLamEqBy_3 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin stepSub_4
    isOpenMemTarget distLeMul_2 h₀ r₀ (submoduleMatrix_47 L hLeTransIdentity_21 (fun i => (hz i).1) h₀) h r

end ArithmeticProofFramework.ResidueGeometry
