module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Trans
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanGtIndicatorIdentity

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData
open RadialMetricAction DependsOnIndATheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ} {η l : ℝ}

theorem toNNRealIdentity_4 (x y : PrimePowerFiltrationRule W n) {α : ℝ} (hα : 0 ≤ α) (E : MixedSampleSpace → ZMod (p ^ n)) :
    toNNRealInProof_10 α (x E) (y E) = normLeBoundedContinuousFunction x y α.toNNReal E := by
  lift α to ℝ≥0 using hα
  rw [toNNRealInProof_10, normLeBoundedContinuousFunction, Real.toNNReal_coe]
  rfl
theorem yIdentity (x y : PrimePowerFiltrationRule W n) : normLeBoundedContinuousFunction x y 1 = y := funext fun E => by simp [normLeBoundedContinuousFunction]

theorem algebraMapEqMatrixDependent {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : ∃ E' : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (pairVariables E E') :=
  let ⟨E', u, ind⟩ := isRatLeSqrt (ZMod (p ^ n)) hE.1
  ⟨E', indepIff.2 ⟨hE, u, ind.symm⟩⟩

variable [W.IsDense] {D : PrimeDigitModel W}
theorem finsuppIdentityEmpty (D : PrimeDigitModel W) (hp : 3 ≤ p) : IntegrableDoubleFactorialCondition (0 : W.M.F) := by
  obtain ⟨E, -, -, hE, -⟩ := finsuppIdentity (Empty → ZMod p) ∅
  simpa [boxSum] using D.spanGtIndicatorIdentity hp (E := fun α ω => E ω α) hE (fun _ => 0) fun α => α.elim

theorem powEqMatrixIdentity {x y : PrimePowerFiltrationRule W n} (hx : IsCenteredEquivariant x) (hy : Eqv y) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (s : ℤ) : radius (x (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ y E₂) ^ 2 = radius (x E₁) ^ 2 + radius (y E₂) ^ 2 := by
  obtain ⟨u₁, lamSubmodule, ind⟩ := indepIff.1 (shiftZMod hE s)
  rw [powEqMatrix, matrixEqZero_3 ind (hx.isCentered _ u₁) (hx.eqv.aevalEqU u₁) (hy.aevalEqU lamSubmodule),
    conjHEEq hx.eqv u₁ (indepIff.1 hE).1, mul_zero, add_zero]

variable (T : SubReadSurjReadData D n η l) {j : ℕ}

theorem hELeRfl (hp : 3 ≤ p) (hj : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) : IntegrableDoubleFactorialCondition (T.G j E) := by
  obtain _ | j := j
  · exact T.valueEqZero_21 E ▸ finsuppIdentityEmpty D hp
  · obtain ⟨E', hEImpl⟩ := algebraMapEqMatrixDependent hE
    exact yIdentity (T.G j) (T.G (j + 1)) ▸ (T.spanGtIndicatorIdentity j hj 1 le_rfl E E' hEImpl).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem toNNRealEqPow (h : IsAdmissibleWindow p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    IntegrableDoubleFactorialCondition (toNNRealInProof_10 α (T.G j E) (T.G (j + 1) E)) ∧ radius (toNNRealInProof_10 α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * windowMass η ∧
      dist (toNNRealInProof_10 α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * windowMass η := by
  have le : α.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hα.2
  have w₀ : 0 ≤ windowMass η := by linarith [h.expBound_2.1, h.eta_pos]
  obtain ⟨E', hEImpl⟩ := algebraMapEqMatrixDependent hE
  have self := T.matrixEqAdd_6 j hj _ le _ le E hE
  have top := T.matrixEqAdd_6 j hj _ le 1 le_rfl E hE
  rw [matrixEqPow, Real.coe_toNNReal _ hα.1] at self
  rw [yIdentity, Real.coe_toNNReal _ hα.1, NNReal.coe_one] at top
  rw [toNNRealIdentity_4 _ _ hα.1, integrableOnEqIoi, self, top, (T.matrixEqMul_2 (j + 1) hj E hE).2]
  refine ⟨(T.spanGtIndicatorIdentity j hj _ le E E' hEImpl).1, mul_le_mul_of_nonneg_right ?_ w₀, ?_⟩
  · nlinarith [hα.1, hα.2]
  · push_cast
    ring

variable {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
include hE

omit [W.IsDense] in
theorem toNNRealSubmodule_4 (hp : 7 ≤ p) {r : PrimePowerFiltrationRule W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) x 6
    IsPolarToInvariants u ∧ aevalEqRange W (toNNRealSubmodule_3 η l) u = T.q j (isHomogeneousMemAlgebraMap E₁ E₂ 6) ⊞₂ hiN η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : MixedSampleSpace → Δ) (y : Fin 3 → W.M.F), Indep (pairVariables E₁ E₂) Z → (∀ v, IsFixedByStabilizer Z (y v)) →
      hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) y 6 := by
  intro x u
  have shift : OnePointCondition r (T.G j) := by
    rcases hr with rfl | rfl
    exacts [T.addIdentity_44 j hj, T.hLtInProof_4 j hj]
  have label : ∀ v, lab (PrimePowerFiltrationRule.mul l.toNNReal r) (PrimePowerFiltrationRule.mul l.toNNReal (T.G j)) E₁ E₂ (existsIdealMvPolynomial p (toNNRealSubmodule v)) = x v := fun v =>
    (shift.smul l.toNNReal).labIdentity_2 hE _
  have powEqDet : existsIdealMvPolynomial p 6 = (6 : ZMod p) := by simp [existsIdealMvPolynomial]
  obtain ⟨split, topInProof_2, cut⟩ := T.labToNNReal j hj r hr E₁ E₂ hE
  have hu := univIdentity_3 label 6
  refine ⟨?_, ?_, fun Z y hZImpl hy => ?_⟩
  · rwa [← rangeBoundIdentity, ← powEqDet, ← hu] at topInProof_2
  · rwa [← rangeBoundIdentity, ← powEqDet, ← hu, OnePointCondition.labIdentity_2 (T.hLtInProof_3 j hj) hE] at cut
  · have ext := (injectiveGtOnePoint (injectiveGtZMod_3 hp)).extend_apply y fun _ => 0
    rw [univIdentity_3 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), univIdentity_3 ext]
    refine (split Z _ _ _ hZImpl fun v hvImpl => ?_).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, existsIdealMvPolynomial p (toNNRealSubmodule i) = v := by simpa [rangeBound] using hvImpl
    exact (ext i).symm ▸ hy i

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem toNNRealDist (h : IsAdmissibleWindow p η l) {α : ℝ} (hα : 2 * Real.exp (windowMass η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      toNNRealSubmodule_2 η l • (toNNRealInProof_10 α (T.G j (isHomogeneousMemAlgebraMap E₁ E₂ (c v))) (T.G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * radius (x v)) ^ 2 - radius (hZImpl p c x s) ^ 2 ≤ 2 * k * lo η l * (hiEnd η l - lo η l)) ∧
    dist (((k : ℝ≥0) * toNNRealSubmodule_2 η l)⁻¹ • hZImpl p c x s)
      (toNNRealInProof_10 (α - 1 / k) (T.G j (isHomogeneousMemAlgebraMap E₁ E₂ s)) (T.G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ s)) ⊞₂
        toNNRealInProof_10 (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * windowMass η) / k := by
  intro x
  have k₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k₀ : (0 : ℝ) < k := by linarith
  have isLocalHomInProof_8 : 0 ≤ lo η l := mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_lt])
  have hLabel : lo η l ≤ hiEnd η l := by rw [lo, hiEnd]; nlinarith [h.eta_pos, h.two_le_l]
  have inv : 1 / k ≤ α := by
    refine le_trans (div_le_div_of_nonneg_right ?_ k₀.le) hα
    linarith [Real.one_le_exp (show 0 ≤ windowMass η by linarith [h.expBound_2.1, h.eta_pos])]
  have inv₀ : (0 : ℝ) ≤ 1 / k := by positivity
  lift α to ℝ≥0 using inv₀.trans inv
  have le : α ≤ 1 := by exact_mod_cast hα₁
  have coe_inv : (1 / k : ℝ) = ((k : ℝ≥0)⁻¹ : ℝ≥0) := by simp
  have inv' : (k : ℝ≥0)⁻¹ ≤ α := by rwa [coe_inv, NNReal.coe_le_coe] at inv
  obtain ⟨eqvRefl, -, -⟩ := T.zModGt_2 j hj α le
  have low := T.eqvReflSubmoduleMatrix j hj.le
  have label : ∀ t, lab (normLeBoundedContinuousFunction (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (existsIdealMvPolynomial p t) =
      normLeBoundedContinuousFunction (T.G j) (T.G (j + 1)) α (isHomogeneousMemAlgebraMap E₁ E₂ t) ⊞₂ T.G j E₂ := OnePointCondition.labIdentity_2 (T.addIdentity_101 j hj α le) hE
  have hx : ∀ v, x v = toNNRealSubmodule_2 η l • (normLeBoundedContinuousFunction (T.G j) (T.G (j + 1)) α (isHomogeneousMemAlgebraMap E₁ E₂ (c v)) ⊞₂ T.G j E₂) := fun v => by
    simp only [x, toNNRealIdentity_4 _ _ α.coe_nonneg, Real.toNNReal_coe]
  obtain ⟨norm, -, isOpenMemTarget⟩ := T.zeroGe j hj α le (rangeBound p c) E₁ E₂ (existsIdealMvPolynomial p s) hE
    (by rw [onePointIdentity hc, mul_comm (k : ℝ)]; exact (div_le_iff₀ k₀).1 hα)
  rw [← univIdentity_3 (z := x) fun v => by rw [hx, label]; rfl, onePointIdentity hc] at norm isOpenMemTarget
  refine ⟨fun v => ?_, ?_⟩
  · have statement_eq_proof_type : radius (x v) ^ 2 = radius ((lo η l).toNNReal •
        lab (normLeBoundedContinuousFunction (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (existsIdealMvPolynomial p s)) ^ 2 := by
      rw [hx, label, valuationIdentity_3, valuationIdentity_3, mul_pow, mul_pow, powEqMatrixIdentity eqvRefl low.eqv hE, powEqMatrixIdentity eqvRefl low.eqv hE, toNNRealSubmodule_2]
    have completionIdentity : 0 ≤ 2 * k * lo η l * (hiEnd η l - lo η l) := by have := sub_nonneg.2 hLabel; positivity
    rw [mul_pow, statement_eq_proof_type, norm]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ completionIdentity, pow_le_pow_left₀ isLocalHomInProof_8 hLabel 2]
  · obtain ⟨hTsubLeSelf, -, -⟩ := T.zModGt_2 j hj (α - (k : ℝ≥0)⁻¹) (tsub_le_self.trans le)
    obtain ⟨hAboveInv, -, above⟩ := T.zModGt_2 j hj (k : ℝ≥0)⁻¹ (inv'.trans le)
    have shift := OnePointCondition.trans (T.addIdentity_101 j hj _ (tsub_le_self.trans le)) hTsubLeSelf.eqv low hAboveInv.eqv above
    rw [shift.labIdentity_2 hE] at isOpenMemTarget
    rwa [coe_inv, ← NNReal.coe_sub inv', toNNRealIdentity_4 _ _ (NNReal.coe_nonneg _), toNNRealIdentity_4 _ _ (NNReal.coe_nonneg _),
      Real.toNNReal_coe, Real.toNNReal_coe]

omit [W.IsDense] in
theorem distLeMul_6 (s : ℤ) : dist (hZImpl p c (fun v => T.q j (isHomogeneousMemAlgebraMap E₁ E₂ (c v)) ⊞₂ hiN η l • T.G j E₂) s)
    ((k : ℝ≥0) • (T.q j (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ hiN η l • T.G j E₂)) ≤ 7 * l * √(windowMass η) := by
  have label := OnePointCondition.labIdentity_2 (y := PrimePowerFiltrationRule.mul (hiEndNNReal η l) (T.G j)) (T.hLtInProof_3 j hj) hE
  have isOpenMemTarget := T.labDist j hj (rangeBound p c) E₁ E₂ (existsIdealMvPolynomial p s) hE ((onePointIdentity hc).symm ▸ hk)
  dsimp only at isOpenMemTarget
  rwa [← univIdentity_3 fun v => label (c v), onePointIdentity hc, label] at isOpenMemTarget

end ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData
