module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.XLeExp
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.RangeRenamingOnePoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}
variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace IsDenseAtTopTheory
omit [W.IsDense] in
theorem sumBound_10 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, conePairing (z v) u ≤ conePairing (fibZMod p C z s) u := by
  refine le_trans (le_of_eq ?_) (matrixBound_6 p _ _ _ u)
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [Function.leftInverse_invFun (onePointEmbedding p).injective v]

omit [W.IsDense] in
theorem finsuppNeZero (v : OnePoint (ZMod p)) : onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  obtain ⟨g, hg, -⟩ := finrankIdentityIdentity_8 (j := 0) v
  rw [← zModEqFinsupp_3 (j := 0), ← hg]
  exact zModNeZero g 0

omit [W.IsDense] in
theorem univFinsuppEqUniv {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) (c : ℝ≥0) : B.univFinsupp c = radius (fibZMod p Finset.univ
    (fun v => B.F (c • 1) (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2 := by
  have one : IsBoundedWeight p 1 := IsBoundedWeight.const 1
  simp only [B.smulEq one c (finsuppNeZero _), WeightedProjectiveModel.univFinsupp]

omit [W.IsDense] in
theorem submoduleZModFinrankIdentity : IsUniformLocal (pairVariables (evenForm (basisVec 0 : VectorModPow p j)) (evenForm (basisVec 1 : VectorModPow p j))) :=
  (submoduleZModGt (1 : stableGLModPow p j) (Fin.valEmbedding (n := 2))).comp (uniqueApplySymmApply (piFinTwoEquiv fun _ => _))

theorem starIdentity_5 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    liftDigitFiltration D η l j c (c • γ) L = c • liftDigitFiltration D η l j 1 γ L := by
  have e : liftDigitWeight η l j c (c • γ) = c • liftDigitWeight η l j 1 γ := by
    funext i μ
    simp only [liftDigitWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_assoc]
  rw [liftDigitFiltration, e]
  have coneAckMembershipNe := exactsConst (η := η) (l := l) (j := j) (ϱ := 1) hγ
  exact (spanRangeIdentity coneAckMembershipNe coneAckMembershipNe c hL).2.1

def onePointZMod_11 (G : PrimePowerFiltrationRule W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  lab (fun L => c • lowDigitExtension G L) (fun L => c • G.up (j + 1) L) (evenForm (basisVec 0)) (evenForm (basisVec 1))

omit [W.IsDense] in
theorem submoduleZModIdentity_16 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    onePointZMod_11 G c v = c • lowDigitExtension G (evenForm (onePointZMod_27 j v)) ⊞₂ c • G.up (j + 1) (evenForm (onePointZMod_28 j v)) := by
  rw [inftyEq, submoduleZModIdentity_8]
  rfl

variable (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG

theorem univBound_2 (c : ℝ≥0) : radius (fibZMod p Finset.univ (onePointZMod_11 G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * windowMass η) + (D.B evenEmbedding).univFinsupp c := by
  have one : IsBoundedWeight p 1 := IsBoundedWeight.const 1
  have eqv : ∀ {x : PrimePowerFiltrationRule W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have isOpenMemTarget : ∀ {Ξ x y : W.M.F}, IsAsymptotic Ξ x y → IsAsymptotic Ξ (c • x) (c • y) := fun hn => by
    rw [IsAsymptotic, distMeasureIdentity, hn, mul_zero]
  have zero : ∀ L, IsUniformLocal L → liftDigitFiltration D η l j c 0 L = c • liftDigitFiltration D η l j 1 0 L := fun L hL => by
    rw [← starIdentity_5 (γ := 0) c (IsBoundedWeight.const 0) hL, _root_.smul_zero]
  have := (spanUnivGeMatrixCondition_2 (D := D) h (one.smul c) (eqv (hG.eqvReflInd h).eqv) (eqv (eqvReflSubmoduleMatrix h hG).eqv)
    (fun L hL => starIdentity_5 (D := D) c one hL ▸ isOpenMemTarget (hG.matrixInProof_207 h hL).1)
    (fun L hL => zero L hL ▸ isOpenMemTarget (hG.matrixInProof_207 h hL).2)
    submoduleZModFinrankIdentity Finset.univ OnePoint.infty).1
  rwa [univFinsuppEqUniv, (powEqIntegral_2 _).choose_spec.2.2 _ _ _ _ (linearIndependentZMod_2 zero_ne_one) _ (one.smul c), D.m_B,
    D.measureIdentity_2 (by linarith [h.seven_le])]

theorem finsuppSingle_16 (g : stableGLModPow p j) (i : ℕ) (c : ℝ≥0) : AtTopMatrixCondition G g (Finsupp.single i c) (c • lowDigitExtension G (evenForm (column g i))) ∧
    AtTopMatrixCondition G g (Finsupp.single i c) (c • G.up (j + 1) (evenForm (column g i))) := by
  have eqv : ∀ {x : PrimePowerFiltrationRule W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  refine ⟨finsuppSingle_4 h hG g i (eqv (hG.eqvReflInd h).eqv) ((hG.eqvReflEqv h).smul c) fun L hL => ?_,
    finsuppSingle_4 h hG g i (eqv (eqvReflSubmoduleMatrix h hG).eqv) ((hG.matrixGtIndicatorBase h j.le_succ).2.2.1.smul c) fun L hL => ?_⟩
  · rw [matrixIdentity_4, (hG.matrixIdentity_57 h hL).1]
  · rw [matrixIdentity_4, matrixEqPow, PrimePowerFiltrationRule.up, hG.powEqFinrank h (hL.comp (polynomialIdentityZMod j.le_succ))]

theorem finsuppSingle_22 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    AtTopMatrixCondition G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (onePointZMod_11 G c v) := by
  obtain ⟨g, h₀, h₁, span⟩ := finrankIdentityIdentity_8 (j := j) v
  have β : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, 1} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  rw [submoduleZModIdentity_16, ← h₀, ← h₁]
  exact ((finsuppSingle_16 h hG g 0 c).1.box h hG (finsuppSingle_16 h hG g 1 c).2).congr h hG
    (onesFinsuppEq h hG g 1 _ _ span c _ _ β β)
end IsDenseAtTopTheory

namespace LiftingModel
variable (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
open IsDenseAtTopTheory
include h hG

omit h hG [W.IsDense] in
def eqvInProof_8 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (onePointZMod_28 j v) ⊞₂ O.G' (onePointZMod_27 j v))

theorem succConditionEqFinsupp (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.SuccCondition (O.eqvInProof_8 c v) ∧ O.embed (onePointZMod_11 G c v) =
    O.Z.F (c • 1) (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.eqvInProof_8 c v := by
  obtain ⟨g, h₀, h₁, -⟩ := finrankIdentityIdentity_8 (j := j) v
  have one : IsBoundedWeight p 1 := IsBoundedWeight.const 1
  have k₀ := O.succCondition_2 h hG (zModNeZero g 0)
  have k₁ := O.succCondition_2 h hG (zModNeZero g 1)
  have cone := O.Z.succCondition.cone
  rw [O.Z.smulEq one c (finsuppNeZero v), ← zModEqFinsupp_3 (j := j), eqvInProof_8, submoduleZModIdentity_16, ← h₀, ← h₁]
  refine ⟨cone.smul c _ (cone.box _ k₁ _ k₀), ?_⟩
  obtain ⟨φ, hφ, hd⟩ := isHomogeneousIffClosure (zModNeZero g 0)
  have topInProof := O.Z.topInProof one hφ hd
  rw [embed, (distIdentity_9 h hG O.T (subset_closure ⟨_, (finsuppSingle_16 h hG g 0 c).1⟩)
    (subset_closure ⟨_, (finsuppSingle_16 h hG g 1 c).2⟩)).2.1, O.T.huMatrixEq, O.T.huMatrixEq, ← boxIdentity, ← boxIdentity]
  congr 1
  rw [boxMidIdentityEq, boxMidIdentityEq (O.Z.F _ _),
    IdealIndRenameBindData.elimInProof topInProof ((topInProof.sEqStep _).1 (k₁ _ φ hφ hd)) ((topInProof.sEqStep _).1 (k₀ _ φ hφ hd)),
    ← O.xLeExp h hG (zModNeZero g 0)]

theorem cardLePow_28 (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * windowMass η) ≤ radius (fibZMod p C (O.eqvInProof_8 c) s) ^ 2 := by
  have nV : radius (O.embed (coordBoxSum G 2)) ^ 2 = 2 * (j * windowMass η) := by
    rw [O.matrixIdentityEq_2, ← matrixEqPow, matrixEqMul_4 h hG, Nat.cast_ofNat]
  have hMatrixIdentity_129 : ∀ a : VectorModPow p j, reduceModP a ≠ 0 → a.support ⊆ Finset.range 2 → j * windowMass η ≤ conePairing (O.embed (coordBoxSum G 2)) (O.G' a) :=
    fun a ha ha' => by
      refine le_trans (ge_of_eq ?_) (O.matrixBound_8 _ _)
      rw [← onePointEqRangeRenaming h hG, matrixEqMul_3 h hG bot_le ha ha']
  have lab : ∀ v, c * radius (O.embed (coordBoxSum G 2)) ^ 2 ≤ conePairing (O.eqvInProof_8 c v) (O.embed (coordBoxSum G 2)) := fun v => by
    obtain ⟨g, h₀, h₁, -⟩ := finrankIdentityIdentity_8 (j := j) v
    have := matrixBound (O.embed (coordBoxSum G 2)) (O.G' (onePointZMod_28 j v)) (O.G' (onePointZMod_27 j v))
    have := hMatrixIdentity_129 _ (h₀ ▸ zModNeZero g 0) (supportSubsetRange_3 v).1
    have := hMatrixIdentity_129 _ (h₁ ▸ zModNeZero g 1) (supportSubsetRange_3 v).2
    rw [eqvInProof_8, matrixIdentity_4, matrixIdentity, nV]
    exact mul_le_mul_of_nonneg_left (by linarith) c.2
  have pos := (Finset.card_nsmul_le_sum C _ _ fun v _ => lab v).trans ((sumBound_10 C _ s _).trans
    ((le_abs_self _).trans (matrixLeMul _ _)))
  rw [mul_right_comm, mul_assoc 2, mul_comm (j * windowMass η), ← mul_assoc, mul_right_comm, ← nV, mul_comm, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (valueNonneg _)) ?_ 2
  rcases (valueNonneg (O.embed (coordBoxSum G 2))).eq_or_lt with e | e
  · rw [← e, mul_zero]
    exact valueNonneg _
  · refine le_of_mul_le_mul_right ?_ e
    rw [nsmul_eq_mul] at pos
    linarith

theorem univFinsuppBound (c : ℝ≥0) : O.Z.univFinsupp c ≤ (D.B evenEmbedding).univFinsupp c := by
  have one : IsBoundedWeight p 1 := IsBoundedWeight.const 1
  have le := univBound_2 h hG c
  obtain ⟨split, supportIdentity⟩ := O.Z.indicatorIdentityIdentity (linearIndependentZMod_2 zero_ne_one) (one.smul c) Finset.univ (O.eqvInProof_8 c)
    (fun v _ => (O.succConditionEqFinsupp h hG c v).1) OnePoint.infty
  rw [← O.matrixIdentityEq_2, embed, labEqCard h hG O.T _ fun v _ => finsuppSingle_22 h hG c v, funext fun v => (O.succConditionEqFinsupp h hG c v).2, split,
    powEqMatrix, supportIdentity, ← univFinsuppEqUniv] at le
  linarith [O.cardLePow_28 h hG c Finset.univ OnePoint.infty]

theorem castGtNeSec : O.Z.m = logMeasure p := by
  rw [← D.measureIdentity_2 (by linarith [h.seven_le]), ← D.m_B evenEmbedding]
  refine O.Z.measureRealEq _ ?_ (O.univFinsuppBound h hG)
  rw [← measureReal_eq_measureReal_iff, O.realEqLog h hG, D.m_B, D.isFiniteMeasureEqReal.2.2]
end LiftingModel

end ArithmeticProofFramework.ResidueGeometry
