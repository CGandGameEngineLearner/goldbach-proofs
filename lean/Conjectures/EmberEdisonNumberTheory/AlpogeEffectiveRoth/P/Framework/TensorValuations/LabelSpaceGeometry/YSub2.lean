module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.YSub

@[expose] public section

open Finset

namespace ArithmeticProofFramework.SubIntegralTheory.IndepCondition
open SpaceAnalyticAtCondition

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : IndepCondition P Z Ω)
  {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]

def IntegralPushCondition (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type) (_ : ∀ v, Fintype (Y' v))
    (T : (∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ MemExpCondition D.O (tensorKroneckerProduct (push Sum.inl B) U) T ∧ D.IntegralCondition T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem IntegralPushCondition.mono (h : D.IntegralPushCondition U r) (hr : r ≤ r') : D.IntegralPushCondition U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.valuePos_48 B).le)⟩

omit [∀ v, Fintype (Y v)] in
theorem IntegralPushCondition.valueNonneg_3 (h : D.IntegralPushCondition U r) : 0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.valueNonneg_3 (D.valuePos_48 B)

variable [Nonempty P]

theorem IntegralPushCondition.finrankBound {W : (∀ v, Y' v) → ℚ} (h : D.IntegralPushCondition U r) (hW : IsRationalTensorRestriction W U) : D.IntegralPushCondition W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.inlLeRfl_2 hT.valuationLeMul ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace hW), hT⟩

theorem existsIntegral {V : Type} {A : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) : ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ IsRationalTensorRestriction T T' ∧ IsRationalTensorRestriction T' T := by
  obtain ⟨q, hq, hT⟩ := cNeNatAbs T
  have := IsRationalTensorRestriction.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, IsRationalTensorRestriction.smul _ T⟩

theorem IntegralPushCondition.self (U : (∀ v, Y v) → ℚ) : D.IntegralPushCondition U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := existsIntegral U
  refine ⟨fun _ => Unit, inferInstance, equalityTensor univ, Y, inferInstance, T, integralInProof_2 _, neIffArbitrary _,
    MemExpCondition.zXCondition_2 hT (IsRationalTensorRestriction.trans ?_ h₁), (IntegralCondition.self hT).mono ?_⟩
  · exact IsRationalTensorRestriction.sub' (fun _ => Prod.snd) fun x => by simp [tensorKroneckerProduct, push, equalityTensor]
  · rw [φ, D.F.mvPolynomialIdentity]
    simpa using D.eqOrNeTransLeLe h₂

theorem IntegralPushCondition.add (h : D.IntegralPushCondition U r) (h' : D.IntegralPushCondition U' r') : D.IntegralPushCondition (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.valueNonneg_3)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.valueNonneg_3)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h0Impl, hle', hT'⟩ := h'
  have hNeInProof : T ≠ 0 := fun e => valueNeZero_9 (pushNeZero h0 _) hU (sEqZero (e ▸ hle))
  have hne' : T' ≠ 0 := fun e => valueNeZero_9 (pushNeZero h0Impl _) hU' (sEqZero (e ▸ hle'))
  have p₁ := hT.kroneckerMapEqTrace (hB'.push Sum.inl)
  have p₂ := hT'.kroneckerMapEqTrace (hB.push Sum.inl)
  have l₁ : MemExpCondition D.O (tensorKroneckerProduct (push Sum.inl (tensorKroneckerProduct B B')) U) (tensorKroneckerProduct T (push Sum.inl B')) :=
    (hle.kroneckerMapEqTrace _ (hB'.push _)).inlLeRfl_2 p₁.valuationLeMul <| IsRationalTensorRestriction.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂ : MemExpCondition D.O (tensorKroneckerProduct (push Sum.inl (tensorKroneckerProduct B B')) U') (tensorKroneckerProduct T' (push Sum.inl B)) :=
    (hle'.kroneckerMapEqTrace _ (hB.push _)).inlLeRfl_2 p₂.valuationLeMul <| IsRationalTensorRestriction.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [tensorKroneckerProduct, push]; ring
  obtain ⟨R, hR, powBoundInProof_76⟩ := p₁.existsIntegralCondition p₂ (valueNeZero_9 hNeInProof (pushNeZero h0Impl _)) (valueNeZero_9 hne' (pushNeZero h0 _)) l₁ l₂
  refine ⟨_, inferInstance, tensorKroneckerProduct B B', _, inferInstance, R, hB.kroneckerMapEqTrace hB', valueNeZero_9 h0 h0Impl, ?_, powBoundInProof_76.mono (le_of_eq ?_)⟩
  · rwa [show tensorKroneckerProduct (push Sum.inl (tensorKroneckerProduct B B')) (U + U') = _ + _ from funext fun _ => mul_add ..]
  · rw [D.pushIdentity_5 h0, D.pushIdentity_5 h0Impl, D.mulIdentity_334 h0 h0Impl]
    ring

theorem IntegralPushCondition.existsIntegralFinrankBound (h : D.IntegralPushCondition U r) (W : (∀ v, Y' v) → ℚ) : D.IntegralPushCondition (tensorKroneckerProduct W U) (D.u W * r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := existsIntegral W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.kroneckerMapEqTrace hW
  refine IntegralPushCondition.finrankBound (U := tensorKroneckerProduct W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.kroneckerMapEqTrace _ hW).inlLeRfl_2 p.valuationLeMul ?_, p.mono ?_⟩ (h₁.kroneckerMapEqTrace (IsRationalTensorRestriction.reflImpl U))
  · exact IsRationalTensorRestriction.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [tensorKroneckerProduct]; ring
  · calc r * D.φ B * D.u W' ≤ r * D.φ B * D.u W := mul_le_mul_of_nonneg_left (D.eqOrNeTransLeLe h₂) hT.valueNonneg_3
      _ = _ := by ring

theorem IntegralPushCondition.hTExistsIntegral {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0) (h : D.IntegralPushCondition (tensorKroneckerProduct (push Sum.inl T) U) r) :
    D.IntegralPushCondition U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := existsIntegral T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.finrankBound ((h₂.push Sum.inl).kroneckerMapEqTrace (IsRationalTensorRestriction.reflImpl U))
  have hφ : D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.finrankBound h₂ id) (D.F.finrankBound h₁ id)]
  refine ⟨_, inferInstance, tensorKroneckerProduct B T', Y₁, _, R, hB.kroneckerMapEqTrace hT', valueNeZero_9 hB0 (h₁.lamNeZero h0),
    hle.inlLeRfl_2 hR.valuationLeMul ?_, hR.mono (le_of_eq ?_)⟩
  · exact IsRationalTensorRestriction.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.mulIdentity_334 hB0 (h₁.lamNeZero h0), hφ]
    field_simp [(D.valuePos_48 T).ne']

theorem IntegralPushCondition.hUExistsIntegral {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : MemExpCondition D.O S T) (h : D.IntegralPushCondition (tensorKroneckerProduct T U) r) :
    D.IntegralPushCondition (tensorKroneckerProduct S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := existsIntegral U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.finrankBound ((IsRationalTensorRestriction.reflImpl T).kroneckerMapEqTrace h₂)
  refine IntegralPushCondition.finrankBound (U := tensorKroneckerProduct S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((IsRationalTensorRestriction.reflImpl S).kroneckerMapEqTrace h₁)
  have step := (hST.kroneckerMapEqTrace _ ((hB.push Sum.inl).kroneckerMapEqTrace hU')).trans hR.valuationLeMul (hle.inlLeRfl_2 hR.valuationLeMul
    (IsRationalTensorRestriction.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.inlLeRfl_2 hR.valuationLeMul (IsRationalTensorRestriction.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..)

theorem IntegralPushCondition.logBound_2 (h : D.IntegralPushCondition (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.inlLeRfl_2 hT.valuationLeMul (IsRationalTensorRestriction.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.valuePos_48 B)).1 this

variable (D)

noncomputable def ν (U : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ (P ⊕ Z)) : ℝ := sInf {r | D.IntegralPushCondition U.f r}

variable {D} {A A' : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem dimBound_7 (h : D.IntegralPushCondition A.f r) : D.ν A ≤ r := csInf_le ⟨0, fun _ h => IntegralPushCondition.valueNonneg_3 h⟩ h

theorem rBound_18 (h : ∀ r', D.IntegralPushCondition A.f r' → r ≤ r') : r ≤ D.ν A := le_csInf ⟨_, IntegralPushCondition.self A.f⟩ h

theorem mulBoundInProof_83 {c : ℝ} (hc : 0 < c) (h : ∀ r, D.IntegralPushCondition A.f r → D.IntegralPushCondition A'.f (c * r)) : D.ν A' ≤ c * D.ν A := by
  rw [← div_le_iff₀' hc]
  exact rBound_18 fun r hr => (div_le_iff₀' hc).2 (dimBound_7 (h r hr))

theorem monoRBound : MulUnusedSectionVarsTheory.ProjectiveVarietiesCondition_2 D.ν where
  mono S T h := rBound_18 fun _ hr => dimBound_7 (hr.finrankBound h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine rBound_18 fun r hr => ?_
    rw [sub_le_comm]
    exact rBound_18 fun r' hr' => sub_le_iff_le_add'.2 (dimBound_7 (hr.add hr'))
  zero X _ := le_antisymm ((dimBound_7 (IntegralPushCondition.self _)).trans_eq D.valuationLeGam) (rBound_18 fun _ h => h.valueNonneg_3)

theorem oneIdentity_60 : D.ν 1 = 1 := by
  refine le_antisymm ((dimBound_7 (IntegralPushCondition.self _)).trans_eq ?_) (rBound_18 fun _ h => h.logBound_2)
  have h1 : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.expIdentity_46 h1).trans (by rw [valueEqZero_305, zero_div, Real.exp_zero])

end ArithmeticProofFramework.SubIntegralTheory.IndepCondition
