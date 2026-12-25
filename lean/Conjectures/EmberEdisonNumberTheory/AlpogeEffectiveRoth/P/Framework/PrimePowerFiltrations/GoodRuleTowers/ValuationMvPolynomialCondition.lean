module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.MemLabel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ExistsDifferentiableExp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

abbrev ValuationMvPolynomialCondition (G : PrimePowerFiltrationRule W j) (G' : PrimePowerFiltrationRule W (j + 1)) (α : ℝ≥0) : PrimePowerFiltrationRule W (j + 1) := fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem mulIdentity_113 (h : IsAdmissibleWindow p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ} (hk : 2 * Real.exp (windowMass η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * windowIndicator η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (expEqPow_2 k γ μ : ℝ) = (k * α * lo η l - μ) * windowIndicator η l μ ∧ (existsDifferentiableExp γ μ : ℝ) = μ * windowIndicator η l μ := by
  have existsToAlgebraIsIntegral := valuePos_9 h
  by_cases hw : μ ∈ window η l
  · have e₁ : (γ μ : ℝ) = lo η l * α := by simpa [indicatorBaseEqOne hw] using e μ
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk existsToAlgebraIsIntegral.le
      have := hw.2.trans_eq (expIdentity_21 h)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := mulIdentity_124 (existsToAlgebraIsIntegral.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right existsToAlgebraIsIntegral.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, indicatorBaseEqOne hw, NNReal.coe_one]
      ring
    · rw [b, indicatorBaseEqOne hw, NNReal.coe_one,    mul_one]
  · have e₀ : γ μ = 0 := by simpa [indicatorBaseEqZero hw] using e μ
    simp [e₀, toNNRealToNNRealLeIffLeCoeEq (k     := k) e₀, indicatorBaseEqZero hw]

private theorem logHeightBound_3 (h : IsAdmissibleWindow p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * windowIndicator η l μ| ≤ η / k * windowIndicator η l μ := by
  by_cases hw : μ ∈ window η l
  · have existsToAlgebraIsIntegral := valuePos_9 h
    have up : μ ≤ lo η l * (1 + η) := (hw.2.trans_eq (expIdentity_21 h)).le.trans (by gcongr; exact h.expBound_2.2.2)
    have e : μ / (k * lo η l) - k⁻¹ = (μ - lo η l) / lo η l / k := by field_simp
    rw [indicatorBaseEqOne hw, NNReal.coe_one, mul_one, mul_one, e,
      abs_of_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hw.1.le) existsToAlgebraIsIntegral.le) hk.le)]
    gcongr
    rw [div_le_iff₀ existsToAlgebraIsIntegral]
    linarith
  · simp [indicatorBaseEqZero hw]

private def indicatorMeasurableSetLe_2 (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (windowTent η l μ : ℝ)}.indicator (windowTent η l)
private theorem indicatorMeasurableSetLe (k : ℕ) : IsBoundedWeight p (indicatorMeasurableSetLe_2 η l k) := (unfoldFunProp η l).indicatorInProof (measurableSet_le
  (measurable_id.const_mul 2) ((measurable_coe_nnreal_real.comp (unfoldFunProp (p := p) η l).1).const_mul _))
private theorem mulIdentity_343 (h : IsAdmissibleWindow p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (indicatorMeasurableSetLe_2 η l k μ = 0 ∨ 2 * μ ≤ k * (indicatorMeasurableSetLe_2 η l k μ : ℝ) ∧ (indicatorMeasurableSetLe_2 η l k μ : ℝ) ≤ μ) ∧
      |(k * windowTent η l μ : ℝ) - k * indicatorMeasurableSetLe_2 η l k μ| ≤ 2 * hiEnd η l * windowIndicator η l μ ∧
      |(expEqPow_2 k (indicatorMeasurableSetLe_2 η l k) μ : ℝ) - k * indicatorMeasurableSetLe_2 η l k μ| ≤ hiEnd η l * windowIndicator η l μ ∧
      |(existsDifferentiableExp (indicatorMeasurableSetLe_2 η l k) μ : ℝ) - 0| ≤ hiEnd η l * windowIndicator η l μ := by
  have valueNeZero_2 : 0 < μ := zero_lt_one.trans_le hμ.1
  have hi0Impl : 0 ≤ hiEnd η l := mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_pos])
  obtain ⟨small, supp⟩ := h.memLowLe μ
  by_cases factorialBound : 2 * μ ≤ k * (windowTent η l μ : ℝ)
  · have e : indicatorMeasurableSetLe_2 η l k μ = windowTent η l μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (windowTent η l μ : ℝ)}) factorialBound _
    have hw : μ ∈ window η l := supp.1 (pos_of_ne_zero fun e₀ => by rw [e₀] at factorialBound; simp at factorialBound; linarith)
    obtain ⟨a, b⟩ := mulIdentity_124 (γ := indicatorMeasurableSetLe_2 η l k) valueNeZero_2 (e ▸ factorialBound)
    have low : η * l / 2 ≤ lo η l := by rw [lo]; nlinarith [h.two_le_l, h.eta_pos, h.eta_lt]
    rw [a, b, e, indicatorBaseEqOne hw]
    refine ⟨.inr ⟨factorialBound, small.trans (low.trans hw.1.le)⟩, by simpa using hi0Impl, ?_, ?_⟩ <;>
      simpa [abs_of_pos valueNeZero_2] using hw.2.le
  · have e : indicatorMeasurableSetLe_2 η l k μ = 0 := Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (windowTent η l μ : ℝ)}) factorialBound _
    obtain ⟨a, b⟩ := toNNRealToNNRealLeIffLeCoeEq (k := k) e
    rw [a, b, e]
    refine ⟨.inl rfl, ?_, by simpa using mul_nonneg hi0Impl (NNReal.coe_nonneg _),
      by simpa using mul_nonneg hi0Impl (NNReal.coe_nonneg _)⟩
    rw [NNReal.coe_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hw : μ ∈ window η l
    · rw [indicatorBaseEqOne hw, NNReal.coe_one]
      linarith [hw.2, not_le.1 factorialBound]
    · simp [indicatorBaseEqZero hw, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hw))]

variable [W.IsDense] {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG
theorem liftInProof_10 {G' : PrimePowerFiltrationRule W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowIndicator η l) (ValuationMvPolynomialCondition G G' α) := by
  simpa [tsub_add_cancel_of_le hα] using ((O.liftInProof_2 h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)

omit [W.IsDense] h hG in
private theorem aevalIdentityEqCard {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    aevalIdentity_3 O γ g C s = O.Z.F (expEqPow_2 C.card γ) (matrixIdentity_10 g s) ⊞₂ O.Z.F (existsDifferentiableExp γ) (matrixIdentity_10 g (onePointZMod_15 s)) :=
  O.Z.cardIdentity_11 (linearIndependentZMod g) hγ C e (sDistinct s)

theorem zeroGe_2 {G' : PrimePowerFiltrationRule W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) (g : stableGLModPow p j)
    (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (windowMass η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := onePointZMod_11 (fun E => c • ValuationMvPolynomialCondition G G' α E) (fun E => c • G.up (j + 1) E) g
    radius (fibZMod p C x s) ^ 2 = C.card ^ 2 * radius (x s) ^ 2 - 2 * C.card * α * lo η l * (hiEnd η l - lo η l) +
      (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (fibZMod p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibZMod p C x s) (onePointZMod_11 (ValuationMvPolynomialCondition G G' (α - (C.card : ℝ≥0)⁻¹)) (ValuationMvPolynomialCondition G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * windowMass η) / C.card := by
  intro c x
  have existsToAlgebraIsIntegral := valuePos_9 h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ existsToAlgebraIsIntegral.le
  have hq : O.Lift c (c • α • windowIndicator η l) fun E => c • ValuationMvPolynomialCondition G G' α E := by
    simpa using (liftInProof_10 h hG hG' hα).smul h hG c
  set γ := c • α • windowIndicator η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * windowIndicator η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have coneAckMembershipNe := mulIdentity_113 h hα hk eγ
  have aevalEqAlgebraMap := aevalIdentityEqCard (O := O) hq.isBoundedWeight g C (fun μ _ => (coneAckMembershipNe μ).1) s
  have law := O.castGtNeSec h hG
  have d₀ := matrixIdentityNeZero g s
  have d₁ := matrixIdentityNeZero g (onePointZMod_15 s)
  have ind := linearIndependentZMod_4 (linearIndependentZMod g) s
  have on := smulMeasurableRealToNNReal hq.isBoundedWeight C.card
  have off := indicatorMeasurableSetSingleton hq.isBoundedWeight
  have hLawIdentity := powIdentity_35 O.Z law h d₁ off 0 1 fun μ _ => by rw [(coneAckMembershipNe μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [powEqCard h hG hq, powEqMatrixIdentity h hG hq, aevalEqAlgebraMap, powEqMatrix, O.Z.matrixEqZero_7 on off ind, hLawIdentity,
      powIdentity_35 O.Z law h d₀ on (C.card * α * lo η l) (-1) fun μ _ => by rw [(coneAckMembershipNe μ).2.1]; ring,
      powIdentity_35 O.Z law h d₀ hq.isBoundedWeight (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [distIdentity_49 h hG hq, aevalEqAlgebraMap, ← boxEqTop (O.Z.F (_ • γ) _), ← valueEqZero_25 O.Z d₁,
      distIdentity_33 O.Z ind on off (hq.isBoundedWeight.smul _) constMeasure, valueEqZero_25 O.Z d₁, ← radius, hLawIdentity,
      distEqPow_2 O.Z law h d₀ on (hq.isBoundedWeight.smul _) 0 (-1) fun μ _ => by simp [(coneAckMembershipNe μ).2.1, eγ]; ring]
    ring
  have isNonarchimedeanFactorial : (2 : ℝ) ≤ C.card * α := le_trans (by linarith [Real.add_one_le_exp (windowMass η), h.expBound_2.1, h.eta_pos]) hk
  have k2Impl : (2 : ℝ) ≤ C.card := isNonarchimedeanFactorial.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hα)
  have mvPolynomialInProof : (0 : ℝ) < C.card := by linarith
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' mvPolynomialInProof]
    linarith
  have toSubringInProof : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]
    exact (mul_pos mvPolynomialInProof existsToAlgebraIsIntegral).ne'
  have l₀ := liftInProof_10 h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := liftInProof_10 h hG hG' (inv.trans hα)
  obtain ⟨mem, grImpl⟩ := addEqAevalIdentity h hG hq g C s
  obtain ⟨mem', hClsIdentity⟩ := finsuppSingleEqMatrixIdentity h hG l₀ l₁ g s
  have T := starIdentity O h hG g
  rw [← (distIdentity_9 h hG O.T ((isClosedInProof_3 h hG g).1.smul _ _ mem) (AtTopMatrixCondition.uMembership mem')).1, O.T.huMatrixEq, ← LiftingModel.embed, ← LiftingModel.embed,
    grImpl, hClsIdentity, boxIdentity _ (aevalIdentity_3 O γ g C s), smul_smul, inv_mul_cancel₀ toSubringInProof, aevalEqAlgebraMap, boxIdentity, ← O.Z.smulEq on _ d₀,
    ← O.Z.smulEq off _ d₁,
    T.distBound (T.boxOnePoint (memInProof O h hG g (on.smul _) d₀) (memInProof O h hG g (off.smul _) d₁))
      (T.boxOnePoint (memInProof O h hG g l₀.isBoundedWeight d₀) (memInProof O h hG g l₁.isBoundedWeight d₁))]
  have hValuePos_3 : 0 ≤ η / C.card := div_nonneg h.eta_pos.le mvPolynomialInProof.le
  have b₀ := distLeReal O.Z law h d₀ (on.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.isBoundedWeight hValuePos_3 fun μ _ => by
    refine (logHeightBound_3 h mvPolynomialInProof μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv, NNReal.coe_natCast,
      hc, (coneAckMembershipNe μ).2.1]
    field_simp
    ring
  have b₁ := distLeReal O.Z law h d₁ (off.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.isBoundedWeight hValuePos_3 fun μ _ => by
    refine (logHeightBound_3 h mvPolynomialInProof μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc, (coneAckMembershipNe μ).2.2]
    ring
  have finsuppStrictBound : 0 ≤ windowMass η := by linarith [h.expBound_2.1, h.eta_pos]
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.eta_pos.le (Real.sqrt_nonneg _)) mvPolynomialInProof.le)).1 ?_
  rw [distIdentity_33 O.Z ind (on.smul _) (off.smul _) l₀.isBoundedWeight l₁.isBoundedWeight]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt finsuppStrictBound, Real.sq_sqrt (by linarith)]
  ring

theorem distCard {q : PrimePowerFiltrationRule W (j + 1)} (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := onePointZMod_11 q (fun E => hiEndNNReal η l • G.up (j + 1) E) g
    dist (fibZMod p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowMass η) := by
  intro Φ
  have law := O.castGtNeSec h hG
  have ψ' := indicatorMeasurableSetLe (p := p) (η := η) (l := l) C.card
  have hi0Impl : 0 ≤ hiEnd η l := mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_pos])
  have pass : ∀ v, dist (O.Z.F ((C.card : ℝ≥0) • windowTent η l) (matrixIdentity_10 g v))
      (O.Z.F ((C.card : ℝ≥0) • indicatorMeasurableSetLe_2 η l C.card) (matrixIdentity_10 g v)) ≤ 2 * hiEnd η l * √(windowMass η) := fun v => distLeReal O.Z law h (matrixIdentityNeZero g v) (hq.isBoundedWeight.smul _) (ψ'.smul _)
    (by linarith) fun μ hμ => by simpa using (mulIdentity_343 h C.card hμ).2.1
  have fieldEqCorollaries : dist (aevalIdentity_3 O (windowTent η l) g C s) (aevalIdentity_3 O (indicatorMeasurableSetLe_2 η l C.card) g C s) ≤ 2 * hiEnd η l * √(windowMass η) := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact (distBound_33 _ s).trans (by rw [Finset.sum_empty]; positivity)
    have mvPolynomialInProof : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (distBound_33 C s).trans ((Finset.sum_le_card_nsmul _ _ (2 * hiEnd η l * √(windowMass η) / C.card) fun v _ => ?_).trans_eq ?_)
    · have := pass v
      rw [O.Z.smulEq hq.isBoundedWeight _ (matrixIdentityNeZero g v), O.Z.smulEq ψ' _ (matrixIdentityNeZero g v), RadialMetricAction.distIdentity] at this
      rwa [le_div_iff₀' mvPolynomialInProof]
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ mvPolynomialInProof.ne']
  have han : dist (aevalIdentity_3 O (indicatorMeasurableSetLe_2 η l C.card) g C s) (O.Z.F ((C.card : ℝ≥0) • indicatorMeasurableSetLe_2 η l C.card) (matrixIdentity_10 g s)) ≤
      hiEnd η l * √(windowMass η) + hiEnd η l * √(windowMass η) := by
    rw [aevalIdentityEqCard ψ' g C fun μ hμ => (mulIdentity_343 h C.card hμ).1, ← boxEqTop (O.Z.F (_ • _) _),
      ← valueEqZero_25 O.Z (matrixIdentityNeZero g (onePointZMod_15 s))]
    exact (distBound _ _ _ _).trans (add_le_add
      (distLeReal O.Z law h (matrixIdentityNeZero g s) (smulMeasurableRealToNNReal ψ' _) (ψ'.smul _) hi0Impl fun μ hμ => by
        simpa using (mulIdentity_343 h C.card hμ).2.2.1)
      (distLeReal O.Z law h (matrixIdentityNeZero g _) (indicatorMeasurableSetSingleton ψ') constMeasure hi0Impl fun μ hμ =>
        (mulIdentity_343 h C.card hμ).2.2.2))
  have powEqDet : 6 * hiEnd η l ≤ 7 * l := by rw [hiEnd]; nlinarith [h.two_le_l, h.eta_lt]
  rw [distIdentity_49 h hG hq]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three fieldEqCorollaries han ((dist_comm _ _).trans_le (pass s))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right powEqDet (Real.sqrt_nonneg (windowMass η))]

end ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
