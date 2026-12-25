module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.Field
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ThreeToNNReal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

def aevalIdentity_3 (γ : ℝ → ℝ≥0) : M.F := field B (hom (algebraMapIdentity N) γ) fun t => hom (completionIdentity N s t) γ
def differentiableOnGtFderiv (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := existsMatrixTrace N (γ μ / μ.toNNReal) s

theorem completionIdentityGt_3 (hγ : IsBoundedWeight p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    SignIdentityWittVectorCondition (differentiableOnGtFderiv N s γ') (hom (algebraMapIdentity N) γ) fun t => hom (completionIdentity N s t) γ where
  base := (cardInProof_22 N).measurableRealToNNRealContinuous hγ
  completionIdentity t := (cardCompletionIdentity N s t).measurableRealToNNRealContinuous hγ
  supp t μ h0 := by rw [differentiableOnGtFderiv, ← h μ (toNNRealDistinct N s t h0).1, (toNNRealDistinct N s t h0).2]
theorem completionIdentityGt (hγ : IsBoundedWeight p γ) : SignIdentityWittVectorCondition (differentiableOnGtFderiv N s γ) (hom (algebraMapIdentity N) γ) fun t => hom (completionIdentity N s t) γ :=
  completionIdentityGt_3 N s hγ fun _ _ => rfl
theorem completionIdentityGt_2 (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    SignIdentityWittVectorCondition (differentiableOnGtFderiv N s (γ + γ')) (hom (algebraMapIdentity N) γ) (fun t => hom (completionIdentity N s t) γ) ∧
      SignIdentityWittVectorCondition (differentiableOnGtFderiv N s (γ + γ')) (hom (algebraMapIdentity N) γ') fun t => hom (completionIdentity N s t) γ' :=
  ⟨completionIdentityGt_3 N s hγ fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_left h],
    completionIdentityGt_3 N s hγ' fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_right h]⟩
theorem mulEqSubringIdentity (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    aevalIdentity_3 B N s (γ + γ') = aevalIdentity_3 B N s γ ⊞₂ aevalIdentity_3 B N s γ' := by
  have parts := completionIdentityGt_2 N s hγ hγ' h0
  simp only [aevalIdentity_3, (cardInProof_22 N).addIdentity_176 h0, (cardCompletionIdentity N s _).addIdentity_176 h0]
  exact parts.1.fieldIdentity_5 B parts.2
theorem aevalIdentityIdentity_90 {I : Set ℝ} (hγ : IsBoundedWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    aevalIdentity_3 B N s (ω • γ) = algebraMapIdentity N ω • V B γ ⊞₂ onePointZMod_10 N ω • natDegreeNeEval B γ (existsMatrixTrace N ω s) := by
  have maxEqAdd : ∀ t, hom (completionIdentity N s t) (ω • γ) = completionIdentity N s t ω • γ := fun t => hI ▸ indicatorIdentity_10 _ (cardCompletionIdentity N s t).zero ω I
  have specIdentity_5 : hom (algebraMapIdentity N) (ω • γ) = algebraMapIdentity N ω • γ := hI ▸ indicatorIdentity_10 _ (cardInProof_22 N).zero ω I
  rw [aevalIdentity_3, (completionIdentityGt N s (hγ.smul ω)).fieldIdentity_8 B (s := existsMatrixTrace N ω s) fun u hu μ _ => by simp [maxEqAdd, completionIdentity, hu.symm],
    specIdentity_5, maxEqAdd, flatMemEq B hγ, natDegreeNeEval, B.smulEq hγ _ (valueNeZero_5 _)]
  simp [completionIdentity]
theorem distLeCard_10 (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (aevalIdentity_3 B N s γ) (aevalIdentity_3 B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have evalBoundInProof : ∀ f, EvalBoundThreeData N.card f → ∀ μ ∈ Set.Ico 1 (p : ℝ), |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε :=
    fun f hf μ hμ => (hf.subLeMul_4 (zero_lt_one.trans_le hμ.1)).trans
      (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact (completionIdentityGt N s hγ).distLeCard_13 B (completionIdentityGt N s hγ') (by positivity) (evalBoundInProof _ (cardInProof_22 N))
    fun t => evalBoundInProof _ (cardCompletionIdentity N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.SuccCondition (y v))
def AevalIdentityCondition_3 (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  fibZMod p N (fun v => natDegreeNeEval B γ v ⊞₂ y v) s = aevalIdentity_3 B N s γ ⊞₂ fibZMod p N y s

theorem constIndicatorIdentity : AevalIdentityCondition_3 B N s y 0 := by
  have h0 : IsBoundedWeight p 0 := .const 0
  have indicatorIdentity := aevalIdentityIdentity_90 B N s (I := ∅) h0 (Set.indicator_empty _).symm 0
  rw [_root_.zero_smul, (cardInProof_22 N).zero, valueEqZero_167, RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_3, boxEqTop] at indicatorIdentity
  rw [AevalIdentityCondition_3, indicatorIdentity, xIdentity]
  exact memMapInvFunEq N s fun v _ => by rw [natDegreeNeEval, valueEqZero_121 B h0 (valueNeZero_5 v) fun _ _ => rfl, xIdentity]
include hy
theorem AevalIdentityCondition_3.h0SmulApply {I : Set ℝ} (hγ : IsBoundedWeight p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : AevalIdentityCondition_3 B N s y γ') : AevalIdentityCondition_3 B N s y (ω • γ + γ') := by
  have h0Impl : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have onePointInfinite : ∀ v ∈ N, natDegreeNeEval B (ω • γ + γ') v ⊞₂ y v = ω • natDegreeNeEval B γ v ⊞₂ (natDegreeNeEval B γ' v ⊞₂ y v) := fun v hvImpl => by
    have mem : ∀ β, IsBoundedWeight p β → natDegreeNeEval B β v ∈ AlgebraMapCondition_3 (onePointZMod_30 B fun _ => v) := fun β hβ =>
      (topExacts B _).zModIff (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [natDegreeNeEval, B.addIdentity_13 (hγ.smul ω) hγ' (valueNeZero_5 v), ← B.smulEq hγ ω (valueNeZero_5 v)]
    exact AlgebraMapCondition_3.elimInProof (mem _ (hγ.smul ω)) (AlgebraMapCondition_3.comapBoundZeroLeOneLe (mem _ hγ')) (exactsInProof_2 (hy v hvImpl) _)
  have parts := completionIdentityGt_2 N s (hγ.smul ω) hγ' h0Impl
  rw [AevalIdentityCondition_3, memMapInvFunEq N s onePointInfinite,
    cardIdentity_65 hγ hI ω N fun v hvImpl => (matrixIdentityBox_2 hγ' hγ h0 v).box (matrixIdentityBox hγ (hy v hvImpl)), h,
    mulEqSubringIdentity B N s (hγ.smul ω) hγ' h0Impl, ← algebraMapIdentity, ← aevalIdentityIdentity_90 B N s hγ hI]
  exact (AlgebraMapCondition_3.elimInProof (parts.1.zModIff B) (AlgebraMapCondition_3.comapBoundZeroLeOneLe (parts.2.zModIff B))
    (exactsInProof_2 (B.succCondition.fib N y s hy) _)).symm
theorem toNNRealGt_2 {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    IsBoundedWeight p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      AevalIdentityCondition_3 B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨.const 0, constIndicatorIdentity B N s⟩
  | succ n ih =>
    have indicatorIdentity : IsBoundedWeight p ((κ ⁻¹' {n}).indicator Real.toNNReal) := IsBoundedWeight.idImpl.indicatorInProof (hκ (measurableSet_singleton n))
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨(indicatorIdentity.smul _).add ih.1, AevalIdentityCondition_3.h0SmulApply B N s hy indicatorIdentity rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h : κ μ < n <;> simp [h, Nat.ne_of_lt]

omit hy [Fact p.Prime] in
theorem measurableLtMul (hγ : IsBoundedWeight p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have hLe_2 : (0 : ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have : (γ μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right hLe_2.le hμ.1
  · have pos : 0 < δ * μ := mul_pos hLe_2 (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le hLe_2.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith

theorem realUniv (hγ : IsBoundedWeight p γ) : AevalIdentityCondition_3 B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C : ℝ := (3 + Fintype.card (OnePoint (ZMod p))) * (N.card * p * R)
  have isOpenMemTarget : ∀ δ : ℝ≥0, 0 < δ →
      dist (fibZMod p N (fun v => natDegreeNeEval B γ v ⊞₂ y v) s) (aevalIdentity_3 B N s γ ⊞₂ fibZMod p N y s) ≤ δ * C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := measurableLtMul hγ hδ
    obtain ⟨hγ', e⟩ := toNNRealGt_2 B N s hy hκ (fun j => j * δ) n
    set γ' := fun μ : ℝ => if κ μ < n then (κ μ : ℝ≥0) * δ * μ.toNNReal else 0
    have close : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁ : dist (fibZMod p N (fun v => natDegreeNeEval B γ v ⊞₂ y v) s) (fibZMod p N (fun v => natDegreeNeEval B γ' v ⊞₂ y v) s) ≤
        N.card * (δ * p * R) := by
      rw [← nsmul_eq_mul]
      refine (distBound_33 N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (distBound _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact distLeReal B hγ hγ' (valueNeZero_5 v) (by positivity) close
    have h₂ := (distBound (aevalIdentity_3 B N s γ) (fibZMod p N y s) (aevalIdentity_3 B N s γ') (fibZMod p N y s)).trans_eq
      (by rw [dist_self, add_zero])
    have h₃ := distLeCard_10 B N s hγ hγ' (by positivity) close
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall isOpenMemTarget))

omit hy in
theorem aevalIdentityIdentity_14 (hγ : IsBoundedWeight p γ) : fibZMod p N (natDegreeNeEval B γ) s = aevalIdentity_3 B N s γ := by
  have := realUniv B N s (y := fun _ => 0) (fun _ _ => B.succCondition.cone.zero) hγ
  simpa only [AevalIdentityCondition_3, boxEqTop, valueEqZero_38] using this

omit hy in
theorem iciBound {d d' : FpSpace p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : WeightedProjectiveModel p M, B'.m = B.m ∧
    (∀ y, B.SuccCondition y → B'.SuccCondition y) ∧ ∀ γ, IsBoundedWeight p γ → ∀ v, B.F γ (onePointZMod_9 p d d' v) = natDegreeNeEval B' γ v := by
  obtain ⟨φ, fin, dual⟩ := ringHomEqLamSubmodule _ hd
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity _ φ fin dual
  let B' : WeightedProjectiveModel p M :=
    { B with φ := B.φ.comp (B.a.hom g), rank_app := fun ι _ S => (B.rank_app ι _).trans (B.a.rank_hom_app g ι S) }
  have hF : ∀ γ, IsBoundedWeight p γ → ∀ v ≠ 0, B'.F γ v = B.F γ (g.1 v) := fun γ hγ v hvImpl => by
    rw [diteEqLeftConstEq_2 B' hγ, diteEqLeftConstEq_2 B hγ, ← PointHyperplaneModel.smul_F _ g v hvImpl]; rfl
  have hH : ∀ γ, IsBoundedWeight p γ → ∀ ψ, IsNonzeroFinitelySupported p ψ → B'.H γ ψ = B.H γ (toLinearMapOnePoint g ψ) := fun γ hγ ψ hψ => by
    rw [diteEqLeftConstEq B' hγ, diteEqLeftConstEq B hγ, ← PointHyperplaneModel.smul_H _ g ψ hψ]; rfl
  refine ⟨B', rfl, fun y hy v ψ hψ hvImpl => ?_, fun γ hγ v => ?_⟩
  · rw [hF 1 (.const 1) v fun e => hvImpl (by simp [e]), hH 1 (.const 1) ψ hψ]
    exact hy _ _ (hψ.toLinearMapOnePoint g) (by simpa using hvImpl)
  · have h₀ : g.1 (e p 0) = d := (hg 0).1
    have h₁ : g.1 (e p 1) = d' := (hg 1).1
    rw [natDegreeNeEval, hF γ hγ _ (valueNeZero_5 v)]
    induction v <;> simp [onePointZMod_9, pointVector, h₀, h₁]

end ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
