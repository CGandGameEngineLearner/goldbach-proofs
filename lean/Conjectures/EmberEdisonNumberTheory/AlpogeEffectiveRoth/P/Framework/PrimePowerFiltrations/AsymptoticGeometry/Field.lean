module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M)

section flatInProof_16
variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') {d : FpSpace p} (hd : d ≠ 0)
omit [Fact p.Prime] in
theorem aevalMemAdjoin_2 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) := h
include hγ
omit [Fact p.Prime] in
theorem integrableGt_3 {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ((aevalMemAdjoin_2 h).mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
include hγ' in
theorem integrableGtGaussianReal {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := integrableGt_3 (hγ.mul hγ') h
include hd
include hγ' in
theorem monoIcoEq (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.monoIcoEq hγ hγ' ((aevalMemAdjoin_2 B.icoEqZero).mono h) hd
theorem valueEqZero_121 (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [monoIcoEq B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.smulEq hγ 0 hd, RadialMetricAction.valueEqZero_3]
include hγ' in
theorem distLeReal {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have i₁ := integrableGtGaussianReal hγ hγ B.icoEqZero
  have i₂ := integrableGtGaussianReal hγ' hγ' B.icoEqZero
  have i₃ := (integrableGtGaussianReal hγ hγ' B.icoEqZero).const_mul 2
  have i₄ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) B.m := i₁.add i₂
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, B.matrixEqIntegral hγ hγ hd, B.matrixEqIntegral hγ' hγ' hd, B.matrixEqIntegral hγ hγ' hd,
    ← integral_const_mul, ← integral_add i₁ i₂, ← integral_sub i₄ i₃, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (i₄.sub i₃) (integrable_const _) ((aevalMemAdjoin_2 B.icoEqZero).mono fun μ hμ => ?_)
  have := sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  beta_reduce
  linarith
end flatInProof_16

section Frame
variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
theorem existsFinDual (h : s ≠ t) : ∃ 𝒦 : Set M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ γ, IsBoundedWeight p γ → natDegreeNeEval B γ s ∈ 𝒦 ∧ natDegreeNeEval B γ t ∈ 𝒦 := by
  obtain ⟨φ, fin, dual⟩ := ringHomEqLamSubmodule _ (linearIndependentZMod_5 h)
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatIdentity _ φ fin dual
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩
def onePointZMod_15 (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty
theorem tDistinct (t : OnePoint (ZMod p)) : onePointZMod_15 t ≠ t := by induction t <;> simp [onePointZMod_15]
include hγ
theorem flatMemEq (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [V, V, B.smulEq hγ c (valueNeZero_3 0), B.smulEq hγ c (valueNeZero_3 1), boxIdentity]
include hγ'
theorem addIdentity_254 {β β'} (hβ : IsBoundedWeight p β) (hβ' : IsBoundedWeight p β') (h : s ≠ t) :
    natDegreeNeEval B γ s ⊞₂ natDegreeNeEval B γ' t ⊞₂ (natDegreeNeEval B β s ⊞₂ natDegreeNeEval B β' t) = natDegreeNeEval B (γ + β) s ⊞₂ natDegreeNeEval B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := existsFinDual B h
  rw [flat.elimBoxEq_2 (mem _ hγ).1 (mem _ hγ').2 (mem _ hβ).1 (mem _ hβ').2,
    ← B.addIdentity_13 hγ hβ (valueNeZero_5 s), ← B.addIdentity_13 hγ' hβ' (valueNeZero_5 t)]
theorem addIdentity_312 : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  have h := tDistinct (p := p) OnePoint.infty
  rw [(setoidMembershipSetoidEq B (hγ.add hγ') h).1, (setoidMembershipSetoidEq B hγ h).1, (setoidMembershipSetoidEq B hγ' h).1, addIdentity_254 B hγ hγ hγ' hγ' h]
theorem integralIdentity_24 (t) : conePairing (natDegreeNeEval B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  obtain ⟨𝒦, flat, mem⟩ := existsFinDual B (tDistinct t)
  rw [(setoidMembershipSetoidEq B hγ' (tDistinct t)).1, flat.add _ (mem _ hγ').1 _ (mem _ hγ').2 _ (mem _ hγ).2,
    matrixEqIntegral_4 B hγ hγ', matrixEqIntegral_4 B hγ hγ']
  simp [(tDistinct t).symm]
theorem distLeReal_2 {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  have h₀ := distLeReal B hγ hγ' (valueNeZero_3 0) hε h
  have h₁ := distLeReal B hγ hγ' (valueNeZero_3 1) hε h
  exact (distBound _ _ _ _).trans (by linarith)
end Frame

def onePointZMod_30 (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, IsBoundedWeight p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, IsBoundedWeight p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (natDegreeNeEval B b t, hyp B b (onePointZMod_15 t))}
theorem topExacts (σ : ℝ → OnePoint (ZMod p)) : CommuteMvPolynomialCondition (onePointZMod_30 B σ) where
  topInProof := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [zeroNeOneSub B ha, B.topInProof hb (linearMapZeroApply _) (valueNeZero_72 (tDistinct t))]
  comapBound := by
    have ne := tDistinct (p := p) OnePoint.infty
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩)
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', -, rfl⟩)
      · rw [(setoidMembershipSetoidEq B ha ne).1, (setoidMembershipSetoidEq B ha ne).2]
        exact ⟨IdealIndRenameBindData.box (zeroNeOneSub B ha') (setoidInProof_7 B ha' ha _).2.1 (setoidInProof_7 B ha' ha _).2.1,
          IdealIndRenameBindData.box (zeroNeOneSub B ha') (setoidInProof_7 B ha' ha _).2.2 (setoidInProof_7 B ha' ha _).2.2⟩
      · have o := B.topInProof hb' (linearMapZeroApply _) (valueNeZero_72 (tDistinct t'))
        have k := matrixNonposMatrixIdentity o (zeroNeOneSub B ha) (((zeroNeOneSub B ha).sEqStep _).2 (setoidInProof_7 B ha hb' t').2.1)
          (((zeroNeOneSub B ha).sEqStep _).2 (setoidInProof_7 B ha hb' (onePointZMod_15 t')).2.2)
        exact ⟨(o.sEqStep _).1 k.1, (o.sEqStep _).1 k.2⟩
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · exact ⟨(setoidInProof_7 B ha' hb t).2.1, (setoidInProof_7 B ha' hb _).2.2⟩
      rcases eq_or_ne t t' with rfl | h
      · simp [IdealIndRenameBindData, matrixEqIntegral_4 B hb hb', matrixEqIntegral_6 B hb hb', matrixEqIntegral_5 B hb hb', matrixIdentity (hyp B b _) (natDegreeNeEval B b' t),
          matrixEqIntegral_6 B hb' hb, (tDistinct t).symm, mul_comm]
      · have h0 : ∀ μ, b μ * b' μ = 0 := fun μ => by_contra fun e =>
          h ((hσ μ (left_ne_zero_of_mul e)).symm.trans (hσ' μ (right_ne_zero_of_mul e)))
        have h0Impl : ∀ μ, b' μ * b μ = 0 := fun μ => mul_comm (b μ) _ ▸ h0 μ
        simp [IdealIndRenameBindData, matrixIdentity_327 B hb hb' h0, matrixIdentity (hyp B b _) (natDegreeNeEval B b' t'), matrixIdentity_327 B hb' hb h0Impl]
theorem exactsInProof_2 {B : WeightedProjectiveModel p M} {y : M.F} (h : B.SuccCondition y) (σ) : AtTopCondition_3 (onePointZMod_30 B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  exacts [(matrixIdentityBox ha h).setoidInProof_7 ha, (matrixIdentityBox hb h).topSetoid hb (tDistinct t)]

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ boxSum Finset.univ fun t => natDegreeNeEval B (b t) t
def onePointZMod_23 (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ := 2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)
structure SignIdentityWittVectorCondition (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : Prop where
  base : IsBoundedWeight p a
  completionIdentity : ∀ t, IsBoundedWeight p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

namespace SignIdentityWittVectorCondition
variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0} (h : SignIdentityWittVectorCondition σ a b)
  {s t : OnePoint (ZMod p)}
include h
theorem topExactsInlMem : V B a ∈ AlgebraMapCondition_3 (onePointZMod_30 B σ) := (topExacts B σ).zModIff (.inl ⟨a, h.base, rfl⟩)
theorem addMemLifts (t) : natDegreeNeEval B (b t) t ∈ AlgebraMapCondition_3 (onePointZMod_30 B σ) :=
  (topExacts B σ).zModIff (.inr ⟨b t, t, h.completionIdentity t, h.supp t, rfl⟩)
theorem zModIff : field B a b ∈ AlgebraMapCondition_3 (onePointZMod_30 B σ) :=
  (topExacts B σ).evalIffSmul_5.box _ (h.topExactsInlMem B) _ ((topExacts B σ).evalIffSmul_5.spanMembership fun t _ => h.addMemLifts B t)
theorem fieldIdentity_5 (h' : SignIdentityWittVectorCondition σ a' b') : field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (topExacts B σ).evalIffSmul_5
  rw [field, field, field, flat.elimBoxEq_2 (h.topExactsInlMem B) (flat.spanMembership fun t _ => h.addMemLifts B t) (h'.topExactsInlMem B)
    (flat.spanMembership fun t _ => h'.addMemLifts B t), addIdentity_312 B h.base h'.base,
    ← flat.spanIdentity_5 (fun t _ => h.addMemLifts B t) fun t _ => h'.addMemLifts B t]
  exact congrArg _ (spanIdentity fun t _ => B.addIdentity_13 (h.completionIdentity t) (h'.completionIdentity t) (valueNeZero_5 t))
theorem fieldEqZero {y : M.F} (hy : B.SuccCondition y) : conePairing y (field B a b) = 0 := by
  have cone := (topExacts B σ).matrixIdentity_363 (exactsInProof_2 hy σ)
  have mulIdentity_41 : ∀ γ, IsBoundedWeight p γ → ∀ t, conePairing y (natDegreeNeEval B γ t) = 0 := fun γ hγ t => (hy.coneAckMembershipNe hγ).1 _ (valueNeZero_5 t)
  refine (cone.box _ ⟨h.topExactsInlMem B, ?_⟩ _ (cone.spanInProof fun t _ => ⟨h.addMemLifts B t, mulIdentity_41 _ (h.completionIdentity t) t⟩)).2
  have pos := matrixIdentityBox h.base hy
  have pair := setoidMembershipSetoidEq B h.base (tDistinct OnePoint.infty)
  have h₁ : 0 ≤ conePairing y (V B a) := pair.1 ▸ matrixNonneg_5 (pos _).1 (pos _).1
  have h₂ : 0 ≤ conePairing y (V' B a) := pair.2 ▸ matrixNonneg_5 (pos _).2 (pos _).2
  linarith [(zeroNeOneSub B h.base).matrixNonpos y]
open Classical in
theorem fieldEqSpan (hst : s ≠ t) : field B a b = natDegreeNeEval B (a + b s) s ⊞₂ natDegreeNeEval B (a + b t) t ⊞₂
    boxSum ((Finset.univ.erase s).erase t) fun u => natDegreeNeEval B (b u) u := by
  have flat := (topExacts B σ).evalIffSmul_5
  rw [field, flat.spanIdentity_6 hst (h.addMemLifts B), ← flat.elimInProof (h.topExactsInlMem B)
    (flat.box _ (h.addMemLifts B s) _ (h.addMemLifts B t)) (flat.spanMembership fun u _ => h.addMemLifts B u),
    (setoidMembershipSetoidEq B h.base hst).1, addIdentity_254 B h.base h.base (h.completionIdentity s) (h.completionIdentity t) hst]
theorem fieldEqAdd (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = natDegreeNeEval B (a + b s) s ⊞₂ natDegreeNeEval B (a + b t) t := by
  rw [h.fieldEqSpan B hst, spanEqZero_3, boxEqTop]
  intro u hu
  simp only [Finset.mem_erase] at hu
  exact valueEqZero_121 B (h.completionIdentity u) (valueNeZero_5 u) (h0 u hu.2.1 hu.1)
theorem fieldIdentity_8 (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ natDegreeNeEval B (b s) s := by
  rw [field, (topExacts B σ).evalIffSmul_5.spanIdentity_9 (u := fun t => natDegreeNeEval B (b t) t) (Finset.mem_univ s) (h.addMemLifts B s)
    fun u _ hu => valueEqZero_121 B (h.completionIdentity u) (valueNeZero_5 u) (h0 u hu)]
theorem distLeCard_13 {σ'} (h' : SignIdentityWittVectorCondition σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) : dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  rw [add_mul]
  refine (distBound _ _ _ _).trans (add_le_add (distLeReal_2 B h.base h'.base hε ha) ((distBound_7 _ _ _).trans ?_))
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun t _ => distLeReal B (h.completionIdentity t) (h'.completionIdentity t) (valueNeZero_5 t) hε (hb t)
theorem integrableGt_4 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => onePointZMod_23 (a μ) fun t => b t μ) m :=
  ((integrableGtGaussianReal h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((integrableGtGaussianReal (h.completionIdentity t) h.base hm).const_mul 2).add (integrableGtGaussianReal (h.completionIdentity t) (h.completionIdentity t) hm))
theorem fieldEqIntegral : radius (field B a b) ^ 2 = ∫ μ, onePointZMod_23 (a μ) (fun t => b t μ) ∂B.m := by
  classical
  have flat := (topExacts B σ).evalIffSmul_5
  have mem := fun t (_ : t ∈ Finset.univ) => h.addMemLifts B t
  have VVImpl : conePairing (V B a) (V B a) = 2 * ∫ μ, (a μ * a μ : ℝ) ∂B.m := by
    have pair := (setoidMembershipSetoidEq B h.base (tDistinct OnePoint.infty)).1
    have add := IdealIndRenameBindData.matrixIdentity_15 (zeroNeOneSub B h.base) (setoidInProof_7 B h.base h.base (onePointZMod_15 OnePoint.infty)).2.1
      (setoidInProof_7 B h.base h.base OnePoint.infty).2.1
    rw [← pair, matrixIdentity _ (natDegreeNeEval B a _), matrixIdentity _ (natDegreeNeEval B a _), integralIdentity_24 B h.base h.base,
      integralIdentity_24 B h.base h.base] at add
    rw [add, two_mul]
  have pImpl : ∀ t, conePairing (boxSum Finset.univ fun u => natDegreeNeEval B (b u) u) (natDegreeNeEval B (b t) t) = ∫ μ, (b t μ * b t μ : ℝ) ∂B.m :=
    fun t => by simp [matrixIdentity _ (natDegreeNeEval B (b t) t), flat.matrixBound_2 (h.addMemLifts B t) mem, matrixEqIntegral_4 B (h.completionIdentity t) (h.completionIdentity _)]
  have nonUnitalNonAssocRingLeftDistrib : ∀ t, conePairing (V B a) (natDegreeNeEval B (b t) t) = ∫ μ, (b t μ * a μ : ℝ) ∂B.m :=
    fun t => by rw [matrixIdentity, integralIdentity_24 B (h.completionIdentity t) h.base]
  have i₁ := (integrableGtGaussianReal h.base h.base B.icoEqZero).const_mul 2
  have i₂ := fun t => (integrableGtGaussianReal (h.completionIdentity t) h.base B.icoEqZero).const_mul 2
  have i₃ := fun t => integrableGtGaussianReal (h.completionIdentity t) (h.completionIdentity t) B.icoEqZero
  have i₄ : ∀ t, Integrable (fun μ => (2 * (b t μ * a μ) + b t μ * b t μ : ℝ)) B.m := fun t => (i₂ t).add (i₃ t)
  rw [field, powEqMatrix, ← matrixEqPow, ← matrixEqPow, VVImpl, flat.matrixBound_2 (flat.spanMembership mem) mem,
    flat.matrixBound_2 (h.topExactsInlMem B) mem]
  simp only [pImpl, nonUnitalNonAssocRingLeftDistrib, onePointZMod_23]
  rw [integral_add i₁ (integrable_finsetSum _ fun t _ => i₄ t), integral_finsetSum _ fun t _ => i₄ t]
  simp only [integral_add (i₂ _) (i₃ _), integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end SignIdentityWittVectorCondition

end ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
