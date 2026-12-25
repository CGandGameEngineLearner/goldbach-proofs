module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.MassSubgroupZMod
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 IsDenseAtTopTheory ConjMetricSpaceTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

section flatInProof_16
variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
include hm
omit [Fact p.Prime] in
theorem IsBoundedWeight.integrableInProof (hγ : IsBoundedWeight p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem IsBoundedWeight.sSupIdentity (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have int : ∀ {a b : ℝ → ℝ≥0}, IsBoundedWeight p a → IsBoundedWeight p b → Integrable (fun μ => (a μ * b μ : ℝ)) m :=
    fun ha hb => (ha.mul hb).integrableInProof hm
  rw [← integral_const_mul, ← integral_add (int hγ hγ) (int hγ' hγ')]
  refine .trans (integral_congr_ae (.of_forall fun μ => ?_))
    (integral_sub ((int hγ hγ).add (int hγ' hγ')) ((int hγ hγ').const_mul 2))
  simp only
  ring
end flatInProof_16

namespace WeightedProjectiveModel
variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
theorem valueEqZero_25 {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.smulEq (IsBoundedWeight.const 0) 0 hd
include hγ hγ'
theorem distEqIntegral_3 {d} (hd : d ≠ 0) : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [hγ.sSupIdentity B.icoEqZero hγ', integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, B.matrixEqIntegral hγ hγ hd, B.matrixEqIntegral hγ' hγ' hd,
    B.matrixEqIntegral hγ hγ' hd]
private theorem addIdentity_1014 {d d' : FpSpace p} (hd : LinearIndependent (ZMod p) ![d, d']) {φ} (hφ : IsNonzeroFinitelySupported p φ)
    (h₀ : φ d = 0) (h₁ : φ d' ≠ 0) : B.F γ d ⊞₂ B.F (γ + γ') d' = (B.F γ d ⊞₂ B.F γ d') ⊞₂ B.F γ' d' := by
  have ne : d ≠ 0 := hd.ne_zero 0
  have ne' : d' ≠ 0 := hd.ne_zero 1
  rw [B.addIdentity_13 hγ hγ' ne']
  refine (RadialMetricAction.IdealIndRenameBindData.elimInProof (B.topInProof hγ' hφ h₁) ?_ ?_).symm
  · rw [RadialMetricAction.IdealIndRenameBindData, B.matrixEqZero_7 hγ hγ' hd, B.matrixEqZero_13 hγ hγ' hφ ne h₀, add_zero]
  · rw [RadialMetricAction.IdealIndRenameBindData, B.matrixEqIntegral hγ hγ' ne', B.matrixEqIntegral_2 hγ hγ' hφ h₁, add_neg_cancel]
end WeightedProjectiveModel

theorem ConjMetricSpaceTheory.linearIndependentZMod_6 (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : FpSpace p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  simp at h₀ h₁
  simpa [h₀] using h₁

theorem WeightedProjectiveModel.finsuppIdentity_11 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
    (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  have hδ := hγ'.intermediateFieldGt hγ.1
  have i₀ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : FpSpace p), Finsupp.single 1 1] := linearIndependentZMod_2 zero_ne_one
  have i₁ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 + Finsupp.single 1 1 : FpSpace p), Finsupp.single 1 1] := by
    simpa using linearIndependentZMod_6 (1 : ZMod p)
  have split : γ' =ᵐ[B.m] γ + (γ' - γ) := by
    filter_upwards [mem_ae_iff.2 B.icoEqZero] with μ hμ using (add_tsub_cancel_of_le (le μ hμ)).symm
  have fin : ∀ c : ZMod p, IsNonzeroFinitelySupported p (Finsupp.lapply 1 - c • Finsupp.lapply 0) := fun c =>
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single 1 1),
      (eventually_ge_atTop 2).mono fun n hn => by
        simp [e, Finsupp.single_eq_of_ne (show 1 ≠ n by omega), Finsupp.single_eq_of_ne (show 0 ≠ n by omega)]⟩
  rw [B.monoIcoEq hγ' (hγ.add hδ) split (by simp), B.addIdentity_1014 hγ hδ i₁ (fin 1) (by simp) (by simp),
    B.addIdentity_1014 hγ hδ i₀ (fin 0) (by simp) (by simp), B.addIdentity_9 hγ i₀]

namespace LiftingModel
variable [W.IsDense] (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {g : stableGLModPow p j}
def NegZeroBoxCondition (g : stableGLModPow p j) (y : O.T.N.F) : Prop :=
  ∀ i, RadialMetricAction.IdealIndRenameBindData (O.G' (column g i)) (O.lowRange g i) y ∧ conePairing (O.G' (column g i)) y = 0
omit [W.IsDense] in
theorem huMatrixEq (c : ℝ≥0) (u : W.M.F) : O.embed (c • u) = c • O.embed u := O.T.huMatrixEq c u
include h hG
section subInProof_15
variable {u u' : W.M.F} (hu : u ∈ subInProof_15 G g) (hu' : u' ∈ subInProof_15 G g)
include hu hu'
theorem huMatrixEq_2 : O.embed (u ⊞₂ u') = O.embed u ⊞₂ O.embed u' := (distIdentity_9 h hG O.T hu hu').2.1
theorem matrixIdentity_227 : conePairing (O.embed u) (O.embed u') = conePairing u u' := (distIdentity_9 h hG O.T hu hu').2.2
theorem distIdentity_38 : dist (O.embed u) (O.embed u') = dist u u' := (distIdentity_9 h hG O.T hu hu').1
theorem uIdentity_3 (e : O.embed u = O.embed u') : u = u' := by
  rw [← dist_eq_zero, ← O.distIdentity_38 h hG hu hu', e, dist_self]
end subInProof_15

omit O in
theorem matrixEqMul_25 {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    conePairing (G.up (j + 1) L) (G.up (j + 1) L) = j * windowMass η := by
  rw [matrixEqPow, hG.powEqFinrank h (hL.comp (polynomialIdentityZMod j.le_succ))]
omit O in
theorem finsuppGeSubmoduleZMod (g : stableGLModPow p j) (i : ℕ) : AtTopMatrixCondition G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (evenForm (column g i))) :=
  have up := hG.matrixGtIndicatorBase h j.le_succ
  finsuppSingle_4 h hG g i up.1.eqv (by simpa using up.2.2.1) fun L hL => by simpa using matrixEqMul_25 h hG hL
omit O in
theorem finsuppGeSubmoduleZMod_2 (g : stableGLModPow p j) (i : ℕ) : AtTopMatrixCondition G g (Finsupp.single i (1 : ℝ≥0)) (entropyFiltration W (evenForm (column g i))) :=
  finsuppSingle_4 h hG g i eqvSubmodule (by simpa using submoduleInProof_68) fun L hL => by
    simpa using (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.2.1 L hL
theorem matrixEqMul_17 (g : stableGLModPow p j) (i : ℕ) : conePairing (O.G' (column g i)) (O.G' (column g i)) = j * windowMass η := by
  rw [O.matrixIdentity_227 h hG (finsuppGeSubmoduleZMod h hG g i).zModIff (finsuppGeSubmoduleZMod h hG g i).zModIff, matrixEqMul_25 h hG (submoduleZModFinrankIdentity_7 g i)]

theorem subgroupZModEvalIff (g : stableGLModPow p j) {γ} (hγ : IsBoundedWeight p γ) {d} (hd : d ≠ 0) : O.NegZeroBoxCondition g (O.Z.F γ d) := fun i =>
  ⟨((O.finrankIdentityEqZero h hG g i).1.sEqStep _).1 (O.finrankIdentityEqZero_2 h hG hγ g i hd).1,
    ((O.succCondition_2 h hG (zModNeZero g i)).coneAckMembershipNe hγ).1 d hd⟩
theorem evalIffSmul_7 (g : stableGLModPow p j) : SmulBoxSpanDisjointUnionRightData {y | O.NegZeroBoxCondition g y} where
  zero i := ⟨evalIff_2 _ _, matrixEqZero _⟩
  smul c y hy i := ⟨(hy i).1.smul c, by rw [matrixIdentity_2, (hy i).2, mul_zero]⟩
  box x hx y hy i := ⟨RadialMetricAction.IdealIndRenameBindData.box (O.finrankIdentityEqZero h hG g i).1 (hx i).1 (hy i).1, by
    rw [RadialMetricAction.IdealIndRenameBindData.matrixIdentity_15 (O.finrankIdentityEqZero h hG g i).1 (hx i).1 (hy i).1, (hx i).2, (hy i).2, add_zero]⟩
theorem finrankIdentityMatrix {y y' : O.T.N.F} (hy : O.NegZeroBoxCondition g y) (hy' : O.NegZeroBoxCondition g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (column g 0) ⊞₂ b • O.G' (column g 1)
    let x' := a' • O.G' (column g 0) ⊞₂ b' • O.G' (column g 1)
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine (distIdentity_39 (smulBoxIdentityGe _ _).coneGen (O.evalIffSmul_7 h hG g) ?_ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ hy hy').2
  rintro _ ⟨a, b, rfl⟩ y hy
  obtain ⟨topInProof, off⟩ := O.finrankIdentityEqZero h hG g 1
  have comapBoundZeroLeOneLe := (topInProof.sEqStep _).1 (off _ ((hG.matrixGtIndicatorBase h j.le_succ).1.eqv.submoduleZModFinrankIdentity_8 g one_ne_zero)).1
  rw [matrixIdentity, RadialMetricAction.IdealIndRenameBindData.matrixBound (valueEqZero_12 topInProof b) ((RadialMetricAction.IdealIndRenameBindData.smul comapBoundZeroLeOneLe a).stepCondition b) ((hy 1).1.stepCondition b),
    matrixIdentity_2, matrixIdentity_2, matrixIdentity y, matrixIdentity y, (hy 0).2, (hy 1).2]
  simp
theorem matrixIdentity_230 {y y' : O.T.N.F} (hy : O.NegZeroBoxCondition g y) (hy' : O.NegZeroBoxCondition g y') (a a' : ℝ≥0) :
    conePairing (a • O.G' (column g 0) ⊞₂ y) (a' • O.G' (column g 0) ⊞₂ y') = a * a' * (j * windowMass η) + conePairing y y' ∧
    (a • O.G' (column g 0) ⊞₂ y) ⊞₂ (a' • O.G' (column g 0) ⊞₂ y') = (a + a') • O.G' (column g 0) ⊞₂ (y ⊞₂ y') := by
  simpa [matrixIdentity_9, O.matrixEqMul_17 h hG, addIdentity_5] using O.finrankIdentityMatrix h hG hy hy' a 0 a' 0
theorem finrankIdentityIdentity_7 {y y' : O.T.N.F} (hy : O.NegZeroBoxCondition g y) (hy' : O.NegZeroBoxCondition g y') (a b : ℝ≥0) :
    (a • O.G' (column g 0) ⊞₂ y) ⊞₂ (b • O.G' (column g 1) ⊞₂ y') =
      (a • O.G' (column g 0) ⊞₂ b • O.G' (column g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa using (O.finrankIdentityMatrix h hG hy hy' a 0 0 b).2
end LiftingModel

end ArithmeticProofFramework.ResidueGeometry
