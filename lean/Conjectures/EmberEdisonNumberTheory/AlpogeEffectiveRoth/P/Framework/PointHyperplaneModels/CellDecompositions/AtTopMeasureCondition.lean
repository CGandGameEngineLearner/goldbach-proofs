module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.AddIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.AdjoinIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
namespace PerfectRingInftyTheory

def arithmeticAllDegreesForm_2 (X : PointHyperplaneModel a) (j : ℕ) (c : TopIntSmulSubData M) (v : FpSpace p) : M.F :=
  (univInvFun_2 fun s => X.F (onePointZMod_17 v s)).subInProof_12 j (0 : K) c
structure AtTopMeasureCondition (X : PointHyperplaneModel a) (j : ℕ) (c : TopIntSmulSubData M) (η : ℝ) : Prop where
  inv : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) c.z = c.z ∧ a.smul (valuationEqOne_7 p succSuccInjective g) c.z' = c.z'
  comapBound : ∀ x, X.IsBalancedAt 0 x → L2Filtration.PairingsCancelOnSteps c.z c.z' x
  isOpenMemTarget : dist (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) (X.f 0) ≤ η
  valuationIff_2 : dist (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z') (X.h 0) ≤ η

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem supportMonomialIdentity_3 {n n' m m' : M.F} (h : L2Filtration.IsOpposite n n') (h' : L2Filtration.IsOpposite m m') (e : n = m) (e' : n' = m') (j θ ϱ) :
    supportMonomial_3 p h j θ ϱ = supportMonomial_3 p h' j θ ϱ := by subst e e'; rfl
omit [Infinite K] [Algebra (ZMod p) K] in
theorem supportMonomialTop (hM : M.mass = 1) (X : PointHyperplaneModel a) (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) :
    AtTopMeasureCondition X j (supportMonomial_3 p X.antipodal j θ ϱ) (dist (X.f 0) ((X.f 0).truncate ϱ) + 2 / p ^ j) := by
  have Q : (Frobenius.ofPerfectRing K p).Q j = (p : ℝ≥0) ^ j := Nat.cast_pow p j
  refine ⟨fun g => ?_, fun x => supportMonomial_5 X.antipodal j θ ϱ, ?_, ?_⟩
  · have topInProof := (coneInProof_5 (a.hom (valuationEqOne_7 p succSuccInjective g)) (a.rank_hom_app _ Unit)).2 X.antipodal
    have h := appSupportMonomial (p := p) X.antipodal j θ ϱ _ _ topInProof
    rw [supportMonomialIdentity_3 (p := p) topInProof X.antipodal (equivSwapEq X g) (equivSwapEq_2 X g)] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [Q]; exact (distBound_129 X.antipodal j θ ϱ hM hθ).1
  · rw [Q]; exact (distBound_129 X.antipodal j θ ϱ hM hθ).2

variable (X : PointHyperplaneModel a) (j : ℕ) (c : TopIntSmulSubData M)
theorem matrixZModGt : arithmeticAllDegreesForm_2 X j c (e p 0) = (univInvFun_2 fun s => X.F (pointVector s)).subInProof_12 j (0 : K) c := by rw [arithmeticAllDegreesForm_2, repIdentityZModEq]
theorem matrixIdentity_427 : radius X.onePointInfty_3 = matrixInProof_54 fun s => X.F (pointVector s) := rfl
theorem mulZeroEq {r : ZMod p} (hr : r ≠ 0) (v : FpSpace p) : arithmeticAllDegreesForm_2 X j c (r • v) = arithmeticAllDegreesForm_2 X j c v := by
  obtain ⟨γ, h₁, h₂⟩ := onePointIdentity_14 hr
  simp only [arithmeticAllDegreesForm_2, inftyRootEq X hr h₁ h₂]
  rw [← zModEqOnePoint (p := p), subAppGt (fun s => X.F (onePointZMod_17 v s)), h₂, mul_zero]
theorem matrixIdentitySumIdentityEq_2 : (arithmeticAllDegreesForm_2 X j c (e p 0)).rankMeasure = X.onePointInfty_3.rankMeasure := by rw [matrixZModGt, onePointIdentity_16, onePointInfty_3]
theorem matrixIdentitySumIdentityEq : radius (arithmeticAllDegreesForm_2 X j c (e p 0)) = radius X.onePointInfty_3 := by rw [matrixZModGt, matrixIdentity_211, matrixIdentity_427]
theorem valueEqZero_307 : (arithmeticAllDegreesForm_2 X j c (e p 0)).firstMoment = 0 := by
  rw [L2Filtration.firstMoment, matrixIdentitySumIdentityEq_2, ← L2Filtration.firstMoment, onePointInfty_3, sumIdentity_174]
  exact Finset.sum_eq_zero fun s _ => X.normIdentity (valueNeZero_5 s)
theorem distIdentity_79 (A : ℝ≥0) : dist (arithmeticAllDegreesForm_2 X j c (e p 0)) ((arithmeticAllDegreesForm_2 X j c (e p 0)).truncate A) =
    dist X.onePointInfty_3 (X.onePointInfty_3.truncate A) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, L2Filtration.distEqMax, L2Filtration.distEqMax, matrixIdentitySumIdentityEq_2]
theorem appCone_5 (θ : ℝ) (ϱ : ℕ) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) {n n' : N.F} (hn : L2Filtration.IsOpposite n n')
    (hk : ∀ x, L2Filtration.PairingsCancelOnSteps n n' (FiniteMassSubmoduleSystem.mapFiltration φ hφ x)) : ∑ s, conePairing (FiniteMassSubmoduleSystem.mapFiltration φ hφ (X.F (pointVector s))) n ≤
      conePairing (FiniteMassSubmoduleSystem.mapFiltration φ hφ (arithmeticAllDegreesForm_2 X j (supportMonomial_3 p X.antipodal j θ ϱ) (e p 0))) n := by
  have topInProof := (coneInProof_5 φ hφ).2 X.antipodal
  obtain ⟨hz, hz'⟩ := appSupportMonomial (p := p) X.antipodal j θ ϱ φ hφ topInProof
  rw [matrixZModGt, appHz_2 _ _ _ _ φ hφ _ hz hz']
  exact matrixBound_81 _ _ _ (supportMonomial_5 topInProof j θ ϱ (matrixNonposMatrixIdentity topInProof hn (hk _) (hk _)).1)

namespace AtTopMeasureCondition
variable {X j c} {η : ℝ} (h : AtTopMeasureCondition X j c η)
include h
theorem appHzAIdentityEq (g : eventuallyFixingGL p) {v : FpSpace p} (hvImpl : v ≠ 0) :
    a.smul (valuationEqOne_7 p succSuccInjective g) (arithmeticAllDegreesForm_2 X j c v) = arithmeticAllDegreesForm_2 X j c (g.1 v) := by
  rw [arithmeticAllDegreesForm_2, Action.smul, appHz_2 _ _ _ _ _ _ c (h.inv g).1.symm (h.inv g).2.symm, arithmeticAllDegreesForm_2]
  congr 2
  funext s
  exact (X.smul_F _ _ (valueNeZero_146 hvImpl s)).trans (congrArg X.F (inftyEq_2 g v s))
theorem aIdentity {Z : M.F} (hZImpl : X.IsBalancedAt 0 Z) : ∑ s, conePairing (X.F (pointVector s)) Z ≤ conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) Z := by
  rw [matrixZModGt]; exact matrixBound_81 _ _ _ (h.comapBound Z hZImpl)
theorem topSetoidMembershipEq : conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) X.V = (p + 1) * radius (X.f 0) ^ 2 ∧ IdealIndRenameBindData X.V X.V' (arithmeticAllDegreesForm_2 X j c (e p 0)) := by
  obtain ⟨eq, -, par⟩ := matrixIdentity_323 j (0 : K) X.zeroNeOneSub (zModOnePoint_3 X) (h.comapBound _ (topBox_2 X))
    (h.comapBound _ (topBox X))
  rw [← matrixZModGt] at eq par
  simp only [matrixEqPow_10, onePointEqAdd] at eq
  exact ⟨eq, par⟩
omit [Infinite K] [Algebra (ZMod p) K] in
theorem distLeMul_8 {y : M.F} (hy : L2Filtration.PairingsCancelOnSteps c.z c.z' y) : polynomialMvPolynomial_2 (X.f 0) (X.h 0) y ≤ 2 * η * radius y := by
  set δ := ((Frobenius.ofPerfectRing K p).Q j)⁻¹
  have par : IdealIndRenameBindData (δ • c.z) (δ • c.z') y := IdealIndRenameBindData.stepCondition ((c.topInProof.sEqStep y).1 hy) δ
  have h₁ := (matrixLeDist y _ _).trans (mul_le_mul_of_nonneg_left h.isOpenMemTarget (valueNonneg y))
  have h₂ := (matrixLeDist y _ _).trans (mul_le_mul_of_nonneg_left h.valuationIff_2 (valueNonneg y))
  rw [IdealIndRenameBindData] at par
  rw [polynomialMvPolynomial_2]; linarith
theorem mulBoundInProof_66 : polynomialMvPolynomial_2 (X.f 0) (X.h 0) (arithmeticAllDegreesForm_2 X j c (e p 0)) ≤ 2 * η * radius X.onePointInfty_3 := by
  rw [← matrixIdentitySumIdentityEq X j c]; exact h.distLeMul_8 (submonoidEnd.submonoidEndComapBound _ _ _ _)
theorem matrixIdentity_201 : conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (X.f 1) =
    conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (X.h 0) + (p + 1) * radius (X.f 0) ^ 2 := by
  rw [topTopBoxEq, IdealIndRenameBindData.matrixBound X.zeroNeOneSub (onePointInfty_8 X) h.topSetoidMembershipEq.2, h.topSetoidMembershipEq.1]
theorem parMatrixIdentityEq :
    polynomialMvPolynomial_2 (X.f 1) (X.h 1) (arithmeticAllDegreesForm_2 X j c (e p 0)) = polynomialMvPolynomial_2 (X.f 0) (X.h 0) (arithmeticAllDegreesForm_2 X j c (e p 0)) := by
  have par := h.topSetoidMembershipEq.2
  rw [polynomialMvPolynomial_2, polynomialMvPolynomial_2, h.matrixIdentity_201, topTopBoxEq_2,
    IdealIndRenameBindData.matrixBound ((boxMidIdentityEq _ _).trans X.zeroNeOneSub) (zModOnePoint_4 X).symm par.symm, ← h.topSetoidMembershipEq.1]
  rw [IdealIndRenameBindData] at par
  linarith
theorem valueNonpos_4 : polynomialMvPolynomial_2 (X.f 2) (X.h 2) (arithmeticAllDegreesForm_2 X j c (e p 0)) ≤ 0 := by
  have h₁ := h.aIdentity (eqOrNeInr_2 X 2)
  have h₂ := h.aIdentity (eqOrNeInr X 2)
  simp only [matrixEqZero_61, matrixEqZero_49, Finset.sum_const_zero] at h₁ h₂
  rw [polynomialMvPolynomial_2]; linarith
omit [Infinite K] [Algebra (ZMod p) K] in
theorem valueNonneg_3 : 0 ≤ η := dist_nonneg.trans h.isOpenMemTarget
theorem comapBoundZeroLeOneLe (i : ℕ) (hi : i ≤ 2) : polynomialMvPolynomial_2 (X.f i) (X.h i) (arithmeticAllDegreesForm_2 X j c (e p 0)) ≤ 2 * η * radius X.onePointInfty_3 := by
  have := h.valueNonneg_3
  have := valueNonneg X.onePointInfty_3
  interval_cases i
  · exact h.mulBoundInProof_66
  · exact h.parMatrixIdentityEq.trans_le h.mulBoundInProof_66
  · exact h.valueNonpos_4.trans (by positivity)
theorem powLeMul_7 : |conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (X.f 0) + conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (X.f 1) - (p + 1) * radius (X.f 0) ^ 2| ≤
    2 * η * radius X.onePointInfty_3 := by
  have h₁ := h.mulBoundInProof_66
  have h₂ := X.antipodal.matrixNonpos (arithmeticAllDegreesForm_2 X j c (e p 0))
  rw [polynomialMvPolynomial_2] at h₁
  rw [h.matrixIdentity_201, abs_le]
  constructor <;> linarith
end AtTopMeasureCondition

theorem submonoidEndIdentity_12 (Y : PointHyperplaneModel a) (s : OnePoint (ZMod p)) :
    submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (Y.F (pointVector s)) (univInvFun_2 fun s => X.F (pointVector s)) =
      submonoidEnd.isIntegralToSubring (0 : K) (Y.f 0) (univInvFun_2 fun s => X.F (pointVector s)) := by
  classical
  obtain ⟨g, γ, h₀, hg⟩ := zModIdentity_3 (a := a) s
  have aevalEqAlgebraMap : (univInvFun_2 fun s => X.F (pointVector s)).hom (a.hom g) (a.rank_hom_app g Unit) =
      (univInvFun_2 fun s => X.F (pointVector s)).algebraMapInProof_7 (γ.map (algebraMap (ZMod p) K)) := by
    rw [← appZMod, ← algebraMapIdentity_101]
    exact congrArg univInvFun_2 (funext (hg X))
  have label : FiniteMassSubmoduleSystem.mapFiltration (a.hom g) (a.rank_hom_app g Unit) (Y.f 0) = Y.F (pointVector s) := by
    rw [← h₀, ← hg Y, zModIdentity_16, Action.smul]
  rw [← submonoidEnd.monotoneZeroLeOneEq _ (0 : K) (Y.f 0) (a.hom g) (a.rank_hom_app g Unit), aevalEqAlgebraMap, label, (submonoidEnd.matrixIdentity_137 _ 0 _ _ _).2.2,
    ← zModEqOnePoint (p := p), ← rationalPointSmul, h₀]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem distIdentity_121 {Y : PointHyperplaneModel a} (hY : X.IsBalancedAt 0 (Y.f 0)) (s : OnePoint (ZMod p)) :
    dist (X.F (pointVector s)) (Y.F (pointVector s)) = radius (Y.f 0 ⊞₂ X.h 0) := by
  obtain ⟨g, hg⟩ := existsInftyUIdentity s
  have topInProof : X.h 0 ⊞₂ X.f 0 = 0 := (boxMidIdentityEq _ _).trans X.antipodal
  rw [← hg, ← X.smul_F g _ (valueNeZero_3 0), ← Y.smul_F g _ (valueNeZero_3 0), Action.smul, Action.smul, (isometryCone_2 _ _).dist_eq,
    ← IdealIndRenameBindData.distBound topInProof (topBox_3 X 0).symm (IdealIndRenameBindData.symm ((X.antipodal.sEqStep _).1 hY)), dist_comm,
    show X.F (e p 0) ⊞₂ X.h 0 = 0 from X.antipodal, radius]
variable {X j c} in
theorem AtTopMeasureCondition.existsArithmeticAbelianHeights {η : ℝ} (h : AtTopMeasureCondition X j c η) {Y : PointHyperplaneModel a} (hY : X.IsBalancedAt 0 (Y.f 0)) :
    Y.aevalIdentity_4 ≤ X.aevalIdentity_4 + 2 * (p + 1) * conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) +
      2 * ((p + 1) * radius (Y.f 0 ⊞₂ X.h 0)) ^ 2 + 4 * (p + 1) * η * radius X.onePointInfty_3 := by
  set ξ : MonotoneCharZeroCondition p M := univInvFun_2 fun s => X.F (pointVector s)
  set δ := ((Frobenius.ofPerfectRing K p).Q j)⁻¹
  have env := ((matrixSumIdentity fun s => X.F (pointVector s)).powLeDist_2 (matrixSumIdentity fun s => Y.F (pointVector s))).2
  simp only [sumIdentity_228, sumIdentity_77, leftInverseInvFunInjective, submonoidEndIdentity_12, distIdentity_121 X hY, onePointEqAdd, matrixIdentity_188] at env
  have S := valueNonneg X.onePointInfty_3
  have h7 := ξ.subLeMatrix_2 j (0 : K) c (Y.f 0)
  rw [yIdentity_11 c (h.comapBound _ hY), ← matrixZModGt, matrixIdentity] at h7
  have evalBoundInProof := ξ.subLeDist (0 : K) (δ • c.z) (X.f 0)
  rw [matrixIdentity_188, ← matrixIdentity_427] at evalBoundInProof
  have hEvalBoundIdentity := matrixLeDist (arithmeticAllDegreesForm_2 X j c (e p 0)) (Y.f 0 ⊞₂ δ • c.z') (Y.f 0 ⊞₂ X.h 0)
  have box := distBound (Y.f 0) (δ • c.z') (Y.f 0) (X.h 0)
  rw [dist_self, zero_add] at box
  rw [matrixIdentitySumIdentityEq] at hEvalBoundIdentity
  have con : submonoidEnd.isIntegralToSubring (0 : K) (Y.f 0) ξ - submonoidEnd.isIntegralToSubring (0 : K) (X.f 0) ξ ≤
      conePairing (arithmeticAllDegreesForm_2 X j c (e p 0)) (Y.f 0 ⊞₂ X.h 0) + 2 * η * radius X.onePointInfty_3 := by
    nlinarith [mul_le_mul_of_nonneg_right h.isOpenMemTarget S, mul_le_mul_of_nonneg_left (box.trans h.valuationIff_2) S]
  have k : (0 : ℝ) ≤ p + 1 := by positivity
  rw [aevalIdentity_4, aevalIdentity_4, matrixIdentity_427 Y, matrixIdentity_427 X] at *
  nlinarith [mul_le_mul_of_nonneg_left con k]

end PerfectRingInftyTheory
end ArithmeticProofFramework.ResidueGeometry
