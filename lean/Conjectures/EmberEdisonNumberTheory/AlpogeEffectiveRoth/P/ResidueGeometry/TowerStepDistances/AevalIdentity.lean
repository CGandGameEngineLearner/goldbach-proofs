module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.High

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

theorem conjHEEq_2 {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} [Fintype Γ] {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x)
    {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') : polynomialIff (x E) = polynomialIff (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 hEImpl.1 (bothInProof hE hEImpl)
  rw [← hx g E hE, (polynomialIffIdentity g _).1]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowBoundAddBoundLamSqLeData s n C₀ p)
  {T : TowerConstantsImpl W n s.lam s.subringMembership} {j : ℕ} (hj : j < n)
include h

omit [W.IsDense] in
theorem lamIdentityLeLam {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : radius (s.lamIdentity • entropyFiltration W E) ≤ s.lam * s.t := by
  rw [valuationIdentity_3, h.lamIdentityEqLam]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.hLe_6])).2 h.lamStrictBound.le
  rw [radius_sq_entropyFiltration_eq_entropy hE.1, hE.H, ZMod.card]
  exact h.hLogLePow

include hj
omit [W.IsDense] in
theorem lamBound_19 {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : radius (hiN s.subringMembership s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  rw [valuationIdentity_3]
  refine mul_le_mul h.lamBound_17.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.hLe_6])).2 (valueNonneg _)
    (by linarith [h.lamStrictBound])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.hPowEqMul j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.expBound_2, h.addBound_6, h.hLe_6]

omit [W.IsDense] in
theorem lamBound_20 {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : radius (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.hLamBound j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lamStrictBound]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.hLe_6], by nlinarith [h.addBound_6, h.hLe_6]⟩

theorem aevalIdentity_8 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (realInProof_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (MixedSampleSpace → ZMod q) → W.M.F} {X : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'}
    (hS : submoduleInProof_7 T j δ yo) (hP : SubmoduleZModIndepLamData T j δ (2 * q') yo) (hu : IsUniformLocal (pairVariables X X')) {E₀ : MixedSampleSpace → ZMod (p ^ n)}
    (eqvInProof_53 : IsUniformLocal E₀) (hSubmoduleDistinct_4 : eventProbability (fun ω => E₀ ω ≠ submoduleInProof_2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (hvImpl : radius (polynomialIff (projFixedByStabilizer X' (ρ • yo X ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X (lieLeNorm X'))))) ≤ δ) :
    ∃ yh, SubmoduleSubmoduleConditionCondition T j (5 * ε) yh ∧
      ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm X') → dist (projFixedByStabilizer X' (ρ • yo X ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X (lieLeNorm X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨eqvInProof_51, -, iX⟩ := indepIff.1 hu
  obtain ⟨cardGt, s4Impl⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3Impl⟩ := h.ncardCard 3
  have hLamBound_4 : (1 : ℝ) ≤ ρ := hρ
  have hMulEqLeMulOfOneLeLeft : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) hLamBound_4
  have algebraMapInProof_148 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have hq0Impl : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * s.t := mul_nonneg h.lamStrictBound.le (by linarith [h.hLe_6])
  have hlt' : s.lam * s.t ≤ ρ * (s.lam * s.t) := le_mul_of_one_le_left hlt hLamBound_4
  have eqv : Eqv (submoduleZMod_17 s.lamIdentity ρ yo : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F) := eqvSubmoduleZMod s.lamIdentity ρ hS.eqv
  have up := submoduleZModSubmodule_3 hj hS.eqv hP (by linarith) s.lamIdentity ρ
  obtain ⟨E₁, hSubmodule_9, hIndepIdentity_15, hSubmodule_16⟩ := existsSubmoduleZMod (V := submoduleInProof_2 (p ^ n) (lieLeNorm X')) iX.symm (by traceDivisibilityY) eqvInProof_53
  replace hSubmodule_16 := hSubmodule_16.trans hSubmoduleDistinct_4
  have d₁ := distLeAdd_13 hj h hS (ρ := ρ) hq hP (by linarith [h.powBoundInProof_87]) (by linarith) eqvInProof_51 hSubmodule_9 hIndepIdentity_15.symm
    (hSubmodule_16.trans (by linarith))
  have hν : ∀ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E → radius (polynomialIff (submoduleZMod_17 s.lamIdentity ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [conjHEEq_2 eqv hE hSubmodule_9]
    refine (distBound_16 _ _).trans ((add_le_add hvImpl ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := low hj h hS realInProof_31 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
    refine (spanLeCard _ _).trans ?_
    rw [valuationIdentity_3]
    linarith [lamIdentityLeLam (W := W) h hEImpl, mul_le_mul_of_nonneg_left (lamBound_20 (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * hiN s.subringMembership s.lam)
    (h.lamBound_17.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) hLamBound_4)) up
    (fun E E' hE => by simpa only [mul_smul] using distLeMul_27 hj hS.eqv hP (by linarith) s.lamIdentity ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
      refine (spanLeCard _ _).trans ?_
      rw [mul_smul, valuationIdentity_3 ρ]
      linarith [show radius (s.lam.toNNReal • entropyFiltration W E) ≤ _ from lamIdentityLeLam h hE,
        mul_le_mul_of_nonneg_left (lamBound_19 (T := T) h hj hEImpl) ρ.coe_nonneg]) hν
  refine ⟨submoduleZMod_17 s.lamIdentity ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := isOpenMemTarget h.powBoundLamLe h.logBound_27 eqv up hSubmodule_9 hE.1
    ((addBound_5 hSubmodule_16 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.mulLeOne_3 (ϱ := s.lamIdentity) (by rw [h.lamIdentityEqLam]; linarith [h.lamStrictBound])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
