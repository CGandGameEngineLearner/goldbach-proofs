module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.FinitePlaceEqFinrank

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

variable {K : Type} [Field K] [Infinite K] {W : GaussianGeometry K} [W.IsDense] {L : SubBoundedLatticeHomData W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}

private theorem dLeMul {ϑ P d B : ℝ} (hP : 0 ≤ P) (hValuePos_4 : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right hValuePos_4 hd]

private theorem powLeAdd_21 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]

theorem distLeAdd_8 {π P τ ϑ R m : ℝ} {N : ℕ} {x pointSubmodule z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ mvPolynomialInProof_1018 ξ : L2Filtration L.S}
    (hν : UnivFilterCondition ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (hValuePos_4 : 1 ≤ ϑ * P) (hRP : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : IsUniformLocal E) (hi : Indep E Z)
    (hx : ∀ i, IsPolarToInvariants (x i) ∧ IsFixedByStabilizer E (x i) ∧ StepCondition (pointSubmodule i) R ∧ dist (pointSubmodule i) (x i) ≤ τ) (n₀ : IsPolarToInvariants x₀) (f₀ : IsFixedByStabilizer E x₀)
    (hz : ∀ i, IsFixedByStabilizer Z (z i) ∧ StepCondition (z i) R ∧ radius (z i) ≤ m) (hχ : StepCondition χ R) (fin : L.stepSub_2 χ ≠ ∞)
    (stepSub_4 : ϑ * (L.stepSub_2 χ).toReal ≤ 1) (isOpenMemTarget : ∀ i, dist (L.evalIdentity_14 (ν i) χ) (x i) ≤ 3) (distLeMul_2 : dist (L.evalIdentity_14 c₀ χ) x₀ ≤ 3)
    (h₀ : L.StepSubSubalgebraEndCondition ν ϑ z mvPolynomialInProof_1018) (r₀ : StepCondition mvPolynomialInProof_1018 R) (submoduleMatrixEvalIdentity : ∀ c, IsFixedByStabilizer Z (L.evalIdentity_14 c mvPolynomialInProof_1018))
    (h : L.StepSubSubalgebraEndCondition ν ϑ (fun i => pointSubmodule i ⊞₂ z i) ξ) (r : StepCondition ξ (2 * R)) :
    dist (L.evalIdentity_14 c₀ ξ) (x₀ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have hLeTransIdentity_21 : 0 ≤ ϑ := by nlinarith
  have isSymmInProof_32 : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (valueNonneg _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aevalIdentityAeval : ∀ i, radius (z i) ≤ P := fun i => ((hz i).2.1.filterLeB W.mass).1.trans hRP
  have hR : 0 ≤ R := (valueNonneg _).trans ((hz i₀).2.1.filterLeB W.mass).1
  have hPointSubmoduleIdentity_5 : ∀ i, radius (pointSubmodule i ⊞₂ z i) ≤ 2 * P := fun i => by
    linarith [spanLeCard (pointSubmodule i) (z i), ((hx i).2.2.1.filterLeB W.mass).1, aevalIdentityAeval i]
  have hENNRealIdentity_7 := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg stepSub_4
  have d₀ := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg (completionIdentityLeToReal h₀ hLeTransIdentity_21 aevalIdentityAeval).2
  have d := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg (completionIdentityLeToReal h hLeTransIdentity_21 hPointSubmoduleIdentity_5).2
  have drop : 2 * (π * (2 * R * ((L.stepSub_2 χ).toReal + (L.stepSub_2 mvPolynomialInProof_1018).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := aevalEqZero_3 (β := 7 / 2) hν hLeTransIdentity_21 hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := pointSubmodule) (fun i => by
    linarith [dist_triangle_right (pointSubmodule i) (L.evalIdentity_14 (ν i) χ) (x i), (hx i).2.2.2, isOpenMemTarget i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, hLow_2, low⟩ := finitePlaceEqFinrank L (κ := 3 * τ) (ε := τ) hν hπ hLeTransIdentity_21 (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) hPointSubmoduleIdentity_5 h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) isSymmInProof_32 <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (χ ⊞₂ mvPolynomialInProof_1018) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (toRealDistinct hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ hLow_2
    nlinarith [sq_nonneg (dist ζ mvPolynomialInProof_1018)]
  have fib := distLePow_14 hν hR hχ fin r₀ h₀.1 (mBound_10 h₀ hLeTransIdentity_21 fun i => (hz i).2.2) isOpenMemTarget distLeMul_2
    (fun i => (matrixIdentity _ _).trans (matrixEqZero_3 hi (hx i).1 (hx i).2.1 (submoduleMatrixEvalIdentity _)))
    ((matrixIdentity _ _).trans (matrixEqZero_3 hi n₀ f₀ (submoduleMatrixEvalIdentity _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (powLeAdd_21 hm close (fib.trans (by linarith)))
  have last : dist (L.evalIdentity_14 c₀ χ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018) (x₀ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018) ≤ 3 :=
    (distBound _ _ _ _).trans (by simpa using distLeMul_2)
  linarith [dist_triangle4 (L.evalIdentity_14 c₀ ξ) (L.evalIdentity_14 c₀ (χ ⊞₂ mvPolynomialInProof_1018)) (L.evalIdentity_14 c₀ χ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018) (x₀ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018),
    L.distBound_40 c₀ ξ (χ ⊞₂ mvPolynomialInProof_1018), dist_comm ξ (χ ⊞₂ mvPolynomialInProof_1018)]

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
