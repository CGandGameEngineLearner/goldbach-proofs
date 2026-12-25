import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixEqMul

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem injectiveGtAdd {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem distBound_160 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (toNNRealInProof_10 α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (toNNRealInProof_10 α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y) ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [addIdentity_5, one, one_smul, toNNRealInProof_10]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y) (α.toNNReal • x) :=
        distBound _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, RadialMetricAction.distIdentity, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j : ℕ} {t l η : ℝ} (T : TowerConstantsImpl W n l η) (hj : j < n)
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
include hj hE

private theorem shiftZModEqvEq (hl : 0 ≤ lo η l) (σ : ℤ) :
    radius (aevalNeIdeal T j E₁ E₂ σ) = sumIdentity_16 η l j ∧ (aevalNeIdeal T j E₁ E₂ σ).firstMoment = 0 := by
  have hL := TranscendentalAevalCondition.shiftZMod hE σ
  have h₂ := (indepIff.1 hE).2.1
  have sq := SrcSubMembershipConstSrcData.powEqMatrixIdentity (T.eqvReflSubmoduleMatrix (j + 1) hj) (T.eqvReflSubmoduleMatrix j hj.le).eqv hE σ
  rw [(T.hPowEqMul (j + 1) hj E₁ (indepIff.1 hE).1).1, (T.hPowEqMul j hj.le E₂ h₂).1] at sq
  have hsq : radius (T.G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * windowMass η) := by
    rw [show (2 * j + 1) * windowMass η = ((j + 1 : ℕ) : ℝ) * windowMass η + j * windowMass η by push_cast; ring, ← sq,
      Real.sqrt_sq (valueNonneg _)]
  have hlab : aevalNeIdeal T j E₁ E₂ σ = toNNRealSubmodule_2 η l • (T.G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [aevalNeIdeal, TranscendentalAevalCondition.lab, TranscendentalAevalCondition.addIdentity_35]
  refine ⟨by rw [hlab, valuationIdentity_3, toNNRealSubmodule_2, Real.coe_toNNReal _ hl, hsq, sumIdentity_16], ?_⟩
  rw [hlab, L2Filtration.mulIdentity_2, L2Filtration.addIdentity, valueEqZero_92 ((T.eqvReflSubmoduleMatrix (j + 1) hj).isCentered _ hL),
    valueEqZero_92 ((T.eqvReflSubmoduleMatrix j hj.le).isCentered _ h₂), add_zero, mul_zero]

private theorem finsuppMembership (logBound : ParWidthFactorialBoundTestData p n t η l) : SumIdentityDistCondition W t η l (sumIdentity_16 η l j) (aevalNeIdeal T j E₁ E₂) := by
  have hw := TranscendentalAevalCondition.subInProof logBound.par.eta_pos logBound.par.eta_lt (by linarith [logBound.par.two_le_l])
  have existsToAlgebraIsIntegral : 0 < lo η l := by linarith [hw.mulBoundInProof_2, logBound.par.two_le_l]
  have t1 : 1 ≤ t := by linarith [logBound.factorialBound]
  have expLeNorm : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [logBound.pow, logBound.factorialBound]
  have k3 : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := expLeNorm.trans (Nat.le_ceil l)
    exact_mod_cast this
  have mvPolynomialIff : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [logBound.par.lp, logBound.par.two_le_l])
  have mvPolynomialInProof : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨hPar_10, hPar_9⟩ := shiftZModEqvEq T hj hE existsToAlgebraIsIntegral.le σ
  refine ⟨hPar_10, hPar_9, fun g hg => ?_⟩
  have hα : 2 * Real.exp (windowMass η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one mvPolynomialInProof]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast k3
    linarith [hw.expBound_4, hw.small]
  obtain ⟨norm, isOpenMemTarget⟩ := T.toNNRealDist j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ k3
    (injectiveGtAdd (ZMod p) mvPolynomialIff) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * radius (aevalNeIdeal T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - radius g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (hiEnd η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * toNNRealSubmodule_2 η l)⁻¹ • g)
      (T.ValuationMvPolynomialCondition j (1 - 1 / ⌈l⌉₊) (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ T.ValuationMvPolynomialCondition j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * windowMass η) / ⌈l⌉₊ := by
    subst hg
    exact isOpenMemTarget
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(shiftZModEqvEq T hj hE existsToAlgebraIsIntegral.le _).1] at this
    rw [sumIdentity_22]
    linarith
  have hL := TranscendentalAevalCondition.shiftZMod hE σ
  have monicInProof_35 := (indepIff.1 hE).2.1
  have detIdentity_3 : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one mvPolynomialInProof).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have hIccEqDetIdentity : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [detIdentity_3.2], by linarith [detIdentity_3.1]⟩
  have d₁ : dist (T.ValuationMvPolynomialCondition j (1 - 1 / ⌈l⌉₊) (isHomogeneousMemAlgebraMap E₁ E₂ σ)) (T.ValuationMvPolynomialCondition j 1 (isHomogeneousMemAlgebraMap E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(windowMass η) := by
    rw [TranscendentalAevalCondition.addIdentity_35, TranscendentalAevalCondition.distEqMul T hj hIccEqDetIdentity hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(windowMass η) := by
    have := TranscendentalAevalCondition.distEqMul T hj (α := 0) ⟨le_rfl, zero_le_one⟩ monicInProof_35
    rwa [show T.ValuationMvPolynomialCondition j 0 E₂ = T.G j E₂ by simp [TowerConstantsImpl.ValuationMvPolynomialCondition, toNNRealInProof_10], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.ValuationMvPolynomialCondition j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(windowMass η) :=
    (distBound_160 detIdentity_3 _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * toNNRealSubmodule_2 η l with hc
  have rangeIdentity_9 : (c : ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, toNNRealSubmodule_2, Real.coe_toNNReal _ existsToAlgebraIsIntegral.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [rangeIdentity_9, NNReal.coe_zero] at this
    exact (mul_pos mvPolynomialInProof existsToAlgebraIsIntegral).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • aevalNeIdeal T j E₁ E₂ σ = c • (T.ValuationMvPolynomialCondition j 1 (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [aevalNeIdeal, TranscendentalAevalCondition.lab, smul_smul]
  have signIdentity : dist (c⁻¹ • g) (T.ValuationMvPolynomialCondition j 1 (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * windowMass η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(windowMass η) + 1 / ⌈l⌉₊ * √(windowMass η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((distBound _ _ _ _).trans (add_le_add d₁.le d₂)))
  have equivPerm : √(windowMass η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← logBound.width]
    exact Real.sqrt_le_sqrt hw.expBound_2
  have hEquivIdentity_11 : 0 ≤ √(windowMass η) := Real.sqrt_nonneg _
  have r2 : √(2 * windowMass η) = √2 * √(windowMass η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • aevalNeIdeal T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.ValuationMvPolynomialCondition j 1 (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.ValuationMvPolynomialCondition j 1 (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ T.G j E₂) := RadialMetricAction.distIdentity _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * windowMass η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(windowMass η) + 1 / ⌈l⌉₊ * √(windowMass η))) := by
        rw [← rangeIdentity_9]
        exact mul_le_mul_of_nonneg_left signIdentity c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(windowMass η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) hEquivIdentity_11)
          (by linarith [logBound.par.two_le_l])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem evalIdentity_9 : PrimeNeZeroCondition := by
  intro p _ _ submoduleInProof_29 n j t η l S E₁ E₂ logBound hj hE
  have evalEqZero_3 := finsuppMembership S.T hj hE logBound
  refine ⟨evalEqZero_3, fun σ => ?_⟩
  obtain ⟨hPar_10, hPar_9, aevalEqAlgebraMap⟩ := evalEqZero_3 σ
  refine ⟨by rw [(S.coneIdentityMatrixIdentityEq _).2, hPar_10], by rw [(S.coneIdentityMatrixIdentityEq _).1, hPar_9], fun g hg => ?_⟩
  have mvPolynomialIff : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [logBound.par.lp, logBound.par.two_le_l])
  obtain ⟨factorialBound, isOpenMemTarget⟩ := aevalEqAlgebraMap _ rfl
  rw [hg, ← S.appIncGt (injectiveGtAdd _ mvPolynomialIff), (S.coneIdentityMatrixIdentityEq _).2, ← S.isometryDistEqEq, S.distIdentity_8]
  exact ⟨factorialBound, isOpenMemTarget⟩

end Arithmetic.E.WidthExponentTheory
