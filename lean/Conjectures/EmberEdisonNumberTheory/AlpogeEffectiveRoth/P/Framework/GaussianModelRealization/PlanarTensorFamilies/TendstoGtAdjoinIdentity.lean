module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.CardLeN

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem valuationBoundFilter (I : Finset BinaryIndex) : ∀ᶠ j in (elimDistinct : Filter ℕ), Nonempty (UniformDyadicSample I j) :=
  ((eventually_ge_atTop #I).mono fun _ => UniformDyadicSample.nonempty_of_isPushforward).filter_mono Nat.hyperfilter_le_atTop

theorem valueNeZero_76 [Nonempty (UniformDyadicSample I j)] (x : PartitionPath BinaryIndex) : ∃ ω, (cMFieldProperties_2 I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (UniformDyadicSample I j)›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (cMFieldProperties_2 I j x).T ω (Option.rec ω fun e => ω.lab (x e)) = 0 := congrFun h _
  simp [cMFieldProperties_2, cMFieldProperties_3] at h1

theorem tendstoGtEvalIff (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((cMFieldProperties_2 I j x).evalIff a).idealMembership) atTop (𝓝 0) := by
  simpa only [mvPolynomialMatrix.evalIffEqMul_3 _ ha, mul_zero] using (tendstoGtAtTop_12 I x).const_mul a

theorem tendstoGtEvalIff_3 (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (evalEqZero s (mvPolynomialMatrix.subInProof_9 _) ((cMFieldProperties_2 I j x).evalIff (s * a))).ex F s) elimDistinct
      (𝓝 (Real.exp (a ^ 2 * valuationBound_22 I x ^ 2 / 2))) := by
  refine (hvImpl.one a ha).congr fun j => ?_
  have h := kroneckerMapTraceEnd.evalIffIdentity_4 F (G := 1) hF (evalEqZero 1 (mvPolynomialMatrix.subInProof_9 _) ((cMFieldProperties_2 I j x).evalIff a)) hs
  rw [← evalIffIdentity_11, evalIffIdentity_6, evalIffIdentity, mul_one] at h
  rw [h]
  exact le_antisymm (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 (mvPolynomialMatrix.ZXCondition.reflImpl _) (eqvEvalIff hx ha).1) one_pos)
    (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 (mvPolynomialMatrix.ZXCondition.reflImpl _) (eqvEvalIff hx ha).2) one_pos)

theorem tendstoGtEvalIff_2 (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (evalEqZero s (mvPolynomialMatrix.subInProof_9 _) ((cMFieldProperties_2 I j x).evalIff (s * a))).zMod_7 F) elimDistinct
      (𝓝 (s * (a ^ 2 * valuationBound_22 I x ^ 2 / 2))) := by
  have h := ((tendstoGtEvalIff_3 hF hx hvImpl hs ha).log (Real.exp_pos _).ne').const_mul s
  rw [Real.log_exp] at h
  refine h.congr' ((valuationBoundFilter I).mono fun j hj => ?_)
  beta_reduce
  rw [expIdentity_7 F (valueNeZero_156 s (by exact valueNeZero_76 x)), Real.log_exp, mul_div_cancel₀ _ hs.ne']

theorem tendstoGtAdjoinIdentity (hF : F.IsPositivelyHomogeneous) (hx : x.IsFinitelySupportedFiltration) (hvImpl : FlatTendstoElimDistinctUltrafilter F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (β : ℝ) : Tendsto (fun j => (adjoinIdentity_5 s ((cMFieldProperties_2 I j x).evalIff (s * a)) (s * β)).ex F s) elimDistinct
      (𝓝 (expMax (a * valuationBound_22 I x) β 0)) := by
  refine (hvImpl.two a ha β).congr fun j => ?_
  have h := evalIffIdentity_3 F hF hs 1 1 (fun _ : Unit => mvPolynomialMatrix.subInProof_9 _)
    (fun o : Bool => if o then ((cMFieldProperties_2 I j x).evalIff a).up β else mvPolynomialMatrix.subInProof_9 _) fun _ _ => 1
  simp only [apply_ite (mvPolynomialMatrix.evalIff · s), evalIffIdentity_6, evalIffIdentity_14, evalIffIdentity, mul_one] at h
  rw [adjoinIdentity_5, h]
  refine le_antisymm (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun _ => mvPolynomialMatrix.ZXCondition.reflImpl _) (fun o => ?_) _) one_pos)
    (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (fun _ => mvPolynomialMatrix.ZXCondition.reflImpl _) (fun o => ?_) _) one_pos)
  · cases o
    · exact mvPolynomialMatrix.ZXCondition.reflImpl _
    · exact (eqvEvalIff hx ha).1.up le_rfl
  · cases o
    · exact mvPolynomialMatrix.ZXCondition.reflImpl _
    · exact (eqvEvalIff hx ha).2.up le_rfl

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
