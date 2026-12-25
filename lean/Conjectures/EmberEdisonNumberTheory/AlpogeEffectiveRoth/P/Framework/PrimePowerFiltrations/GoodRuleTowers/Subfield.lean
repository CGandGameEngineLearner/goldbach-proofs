module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Base

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ} {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j}

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem cLeMatrix (h : ∀ i, c ≤ conePairing (u i) z) (N : ℕ) : c ≤ conePairing (grpOver u N) z := by
  refine le_trans ?_ ((grpOverMembership u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ => h i
omit [IsCompleteCAT0 X] in
theorem cLeMatrix_2 (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ conePairing (u i) z) : c ≤ conePairing x z :=
  ge_of_tendsto' ((continuousGtMatrix.tendsto (x, z)).comp (lim.prodMk_nhds tendsto_const_nhds)) h
end Cone

def zModSubmoduleZMod (O : LiftingModel D η l G) (a b : VectorModPow p j) : O.T.N.F :=
  hiEndNNReal η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (windowTent η l) (reduceModP a)
def submoduleZMod_27 (D : PrimeDigitModel W) (η l : ℝ) (j : ℕ) : W.M.F :=
  liftDigitFiltration D η l j (hiEndNNReal η l) (windowTent η l) (submoduleZMod_6 p j 0) ⊞₂ liftDigitFiltration D η l j (hiEndNNReal η l) 0 (submoduleZMod_6 p j 1)

theorem matrixBound_8 (O : LiftingModel D η l G) (u u' : W.M.F) : conePairing u u' ≤ conePairing (O.embed u) (O.embed u') :=
  (L2Filtration.matrixIdentity_18 _ _ _ u u').1
theorem matrixIdentityEq_2 (O : LiftingModel D η l G) (u : W.M.F) : radius (O.embed u) = radius u := (L2Filtration.matrixIdentity_18 _ _ _ u u).2

variable [W.IsDense] (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG
theorem leSuccSubmoduleZMod : IsCenteredEquivariant (G.up (j + 1)) := (hG.matrixGtIndicatorBase h j.le_succ).1
theorem submoduleZModIdentity_2 {a b : ℕ} (hab : a ≠ b) :
    O.G' (basisVec a) ⊞₂ O.G' (basisVec b) = O.embed (G.up (j + 1) (submoduleZMod_6 p j a) ⊞₂ G.up (j + 1) (submoduleZMod_6 p j b)) :=
  (finrankIdentityIdentity_2 O h hG 1 hab).trans (by rw [columnBoxSum, spanIdentity_14 hab]; rfl)
theorem succCondition_3 {a b : VectorModPow p j} (ha : reduceModP a ≠ 0) (hb : reduceModP b ≠ 0) : O.Z.SuccCondition (O.G' a ⊞₂ O.G' b) :=
  O.Z.succCondition.cone.box _ (O.succCondition_2 h hG ha) _ (O.succCondition_2 h hG hb)
theorem powEqMul_5 {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) : radius (G.up (j + 1) L) ^ 2 = j * windowMass η :=
  hG.powEqFinrank h (hL.comp (polynomialIdentityZMod j.le_succ))
theorem matrixEqZero_17 {L L' : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal (pairVariables L L')) :
    conePairing (G.up (j + 1) L) (G.up (j + 1) L') = 0 :=
  let ⟨u, u', i⟩ := indepIff.1 hL
  matrixEqZero_3 i ((leSuccSubmoduleZMod h hG).isCentered L u) ((leSuccSubmoduleZMod h hG).eqv.aevalEqU u) ((leSuccSubmoduleZMod h hG).eqv.aevalEqU u')
theorem powEqMul_11 : radius (O.G' (basisVec 0) ⊞₂ O.G' (basisVec 1)) ^ 2 = 2 * (j * windowMass η) := by
  rw [submoduleZModIdentity_2 O h hG zero_ne_one, matrixIdentityEq_2, powEqMatrix, powEqMul_5 h hG (generalPositionSubmoduleZMod_2 0).valuationIdentity_2, powEqMul_5 h hG (generalPositionSubmoduleZMod_2 1).valuationIdentity_2,
    matrixEqZero_17 h hG (generalPositionSubmoduleZMod zero_ne_one).valuationIdentity_2]
  ring
theorem powEqMeasure_2 : radius (zModSubmoduleZMod O (basisVec 0) (basisVec 1)) ^ 2 =
    hiEndNNReal η l ^ 2 * (2 * (j * windowMass η)) + ∫ μ, (windowTent η l μ * windowTent η l μ : ℝ) ∂logMeasure p := by
  rw [zModSubmoduleZMod, powEqMatrix, valuationIdentity_3, mul_pow, powEqMul_11 O h hG, ← matrixEqPow (O.Z.F _ _),
    O.Z.matrixEqIntegral (unfoldFunProp η l) (unfoldFunProp η l) (zModNeZero_2 0), O.castGtNeSec h hG, matrixIdentity_4,
    ((succCondition_3 O h hG (zModNeZero_2 0) (zModNeZero_2 1)).coneAckMembershipNe (unfoldFunProp η l)).1 _ (zModNeZero_2 0)]
  ring
omit hG in
theorem submoduleZModEqMeasure : radius (submoduleZMod_27 D η l j) ^ 2 =
    hiEndNNReal η l ^ 2 * (2 * (j * windowMass η)) + ∫ μ, (windowTent η l μ * windowTent η l μ : ℝ) ∂logMeasure p := by
  have zero : IsBoundedWeight p 0 := IsBoundedWeight.const 0
  rw [← matrixEqPow, submoduleZMod_27, liftDigitFiltration, liftDigitFiltration, (addEqMatrix D (exactsConst (unfoldFunProp η l)) (exactsConst zero)
    (exactsConst (unfoldFunProp η l)) (exactsConst zero) (generalPositionSubmoduleZMod zero_ne_one).valuationIdentity_2).2, ← liftDigitFiltration, ← liftDigitFiltration,
    matrixEqMeasure h (unfoldFunProp η l) (unfoldFunProp η l) (generalPositionSubmoduleZMod_2 0).valuationIdentity_2, matrixEqMeasure h zero zero (generalPositionSubmoduleZMod_2 1).valuationIdentity_2]
  simp
  ring

theorem finsuppSingle_9 (g : stableGLModPow p j) (a : ℕ) : AtTopMatrixCondition G g (Finsupp.single a (-1)) ((matrixZModSubgroupZMod evenEmbedding g a).existsCharZeroIsAlgClosed W) := by
  have := monoOffPar h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rwa [finsuppIdentity_8, one_smul] at this
omit [Fact p.Prime] [W.IsDense] h hG in
theorem finsuppSingleEq (i : ℕ) : submoduleAddSubmonoid (subgroupZMod_7 p j i) {0, 1} = submoduleAddSubmonoid 1 {0, 1} :=
  coePairImagePairEq ((finrankIdentityEqSubmoduleSubfield i).2.2 0 (by omega) (by omega)) ((finrankIdentityEqSubmoduleSubfield i).2.2 1 (by omega) (by omega))
theorem finsuppSingle_10 (i : ℕ) : AtTopMatrixCondition G (subgroupZMod_7 p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (submoduleZMod_24 W j (2 * i + 2) (2 * i + 3)) := by
  rw [← subgroupZModEqSubmoduleZMod, matrixZModTopIdentityEq _ zero_ne_one]
  exact (finsuppSingle_9 h hG _ 0).box h hG (finsuppSingle_9 h hG _ 1)

variable {O} {primeInProof_36 primeInProof_37 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem finsuppSingleAevalIdentity (hu : AtTopMatrixCondition G 1 (finsuppSingle_6 {0, 1} (aevalIdentity_8 p l)) u) (i : ℕ) :
    AtTopMatrixCondition G 1 (finsuppSingle_6 {0, 1} (hiEndNNReal η l)) (submoduleZModMatrix j (aevalIdentity_4 η l) u i) := by
  refine finsuppSingle_5 h hG (finsuppSingleEq i) ?_
  have e : finsuppSingle_6 {0, 1} (hiEndNNReal η l) = finsuppSingle_6 {0, 1} (aevalIdentity_8 p l) +
      (aevalIdentity_4 η l : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [finsuppSingleEqFinsupp zero_ne_one, finsuppSingleEqFinsupp zero_ne_one, vojtaConjectureEqArithmetic h, smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (finsuppSingle_5 h hG (finsuppSingleEq i).symm hu).box h hG ((finsuppSingle_10 h hG i).smul h hG (aevalIdentity_4 η l))

theorem finitePlaceLeInfinitePlace (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (hS : MeasurableSet S) (hA : window η l ⊆ S)
    (hu : MvPolynomialPolynomialConstBallData O (aevalIdentity_8 p l) (S.indicator primeInProof_36) (S.indicator primeInProof_37) u) (i : ℕ) :
    radius (zModSubmoduleZMod O (basisVec 0) (basisVec 1)) ^ 2 ≤ conePairing (O.embed (submoduleZModMatrix j (aevalIdentity_4 η l) u i)) (zModSubmoduleZMod O (basisVec 0) (basisVec 1)) := by
  have hψ := unfoldFunProp (p := p) η l
  have g₀ := generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := indepIff.1 g₀.valuationIdentity_2
  have comapBoundZeroLeOneLe := succCondition_3 O h hG (zModNeZero_2 0) (zModNeZero_2 1)
  set V := O.G' (basisVec 0) ⊞₂ O.G' (basisVec 1) with hV
  set ψ := O.Z.F (windowTent η l) (reduceModP (basisVec 0 : VectorModPow p j)) with hEvalEqZero_2
  set n := submoduleZMod_24 W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * windowMass η)) ≤ conePairing (O.embed n) V := by
    rw [hV, submoduleZModIdentity_2 O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (matrixBound_8 O _ _)
    have f₀ := (leSuccSubmoduleZMod h hG).eqv.aevalEqU u₀
    have f₁ := (leSuccSubmoduleZMod h hG).eqv.aevalEqU u₁
    have par : _ + _ = _ := topInProof_4 (W := W) (subringInProof_29 (subgroupZModSubmoduleZMod i) (submoduleMatrix_18 (leSuccSubmoduleZMod h hG).eqv (leSuccSubmoduleZMod h hG).eqv g₀.valuationIdentity_2))
    rw [subgroupZModEqSubmoduleZMod, (subgroupZModSubmoduleZMod i).top, matrixIdentity, matrixIdentity_74 g₀.valuationIdentity_2 (f₀.mono (submoduleInjective _ _)) (f₁.mono (submoduleInjective_2 _ _)),
      (entropyFiltration_pair_and_orthogonal_of_indep ind).1, matrixIdentity_27 ind (matrixCondition u₀.1) (submoduleMatrix_3 u₀.1) (submoduleMatrix_3 u₁.1) f₁, boxMidIdentityEq,
      matrixIdentity_27 ind.symm (matrixCondition u₁.1) (submoduleMatrix_3 u₁.1) (submoduleMatrix_3 u₀.1) f₀, (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [matrixIdentity]
    linarith
  have n₂ : -∫ μ, (windowTent η l μ : ℝ) ∂logMeasure p ≤ conePairing (O.embed n) ψ := by
    have m₀ := (O.eNNRealLeMetric h hG hψ (subgroupZMod_7 p j i) 0 0).2
    have m₁ := (O.eNNRealLeMetric h hG hψ (subgroupZMod_7 p j i) 1 0).2
    rw [(finrankIdentityEqSubmoduleSubfield i).2.2 0 (by omega) (by omega), O.castGtNeSec h hG] at m₀ m₁
    rw [hn, ← subgroupZModEqSubmoduleZMod, matrixZModTopIdentityEq _ zero_ne_one, LiftingModel.embed,
      (distIdentity_9 h hG O.T (xMembership_3 (finsuppSingle_9 h hG _ 0)) (xMembership_3 (finsuppSingle_9 h hG _ 1))).2.1, matrixIdentity]
    refine le_trans (le_of_eq ?_) (matrixBound _ _ _)
    rw [matrixIdentity, matrixIdentity ψ, m₀, m₁]
    simp
  have c₁ : aevalIdentity_8 p l * (2 * (j * windowMass η)) ≤ conePairing V (O.embed u) := by
    rw [hu.grImpl]
    refine le_trans ?_ ((add_le_add le_rfl (matrixBound _ _ _)).trans (matrixBound _ _ _))
    rw [matrixIdentity_2, matrixEqPow, powEqMul_11 O h hG, (comapBoundZeroLeOneLe.coneAckMembershipNe (hb.hp.indicatorInProof hS)).1 _ (by simp),
      (comapBoundZeroLeOneLe.coneAckMembershipNe (hb.hm.indicatorInProof hS)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (windowTent η l μ * windowTent η l μ : ℝ) ∂logMeasure p + aevalIdentity_4 η l * ∫ μ, (windowTent η l μ : ℝ) ∂logMeasure p ≤ conePairing ψ (O.embed u) := by
    rw [hu.grImpl]
    refine le_trans ?_ ((add_le_add le_rfl (matrixBound _ _ _)).trans (matrixBound _ _ _))
    have hd : (Finsupp.single 0 1 : FpSpace p) ≠ 0 := by simp
    have hθ : IsBoundedWeight p fun _ => aevalIdentity_4 η l := IsBoundedWeight.const _
    have add := matrixBound (O.Z.F (windowTent η l) (Finsupp.single 0 1)) (O.Z.F (windowTent η l) (Finsupp.single 0 1))
      (O.Z.F (fun _ => aevalIdentity_4 η l) (Finsupp.single 0 1))
    rw [← O.Z.addIdentity_13 hψ hθ hd, O.Z.matrixEqIntegral hψ hψ hd, O.Z.matrixEqIntegral hψ hθ hd, O.Z.matrixEqIntegral hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [matrixIdentity_2, matrixIdentity, hEvalEqZero_2, (comapBoundZeroLeOneLe.coneAckMembershipNe hψ).1 _ (zModNeZero_2 0), zModEqFinsupp,
      O.Z.matrixEqIntegral hψ (hb.hp.indicatorInProof hS) hd, O.Z.matrixEqZero_7 hψ (hb.hm.indicatorInProof hS) (linearIndependentZMod_2 zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.castGtNeSec h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.icoEqZero] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.indicatorEqAdd h hA hμ]
  rw [submoduleZModMatrix, LiftingModel.embed, (distIdentity_9 h hG O.T (xMembership_3 (finsuppSingle_5 h hG (finsuppSingleEq i).symm hu.finsuppSingle_2))
    (xMembership_3 ((finsuppSingle_10 h hG i).smul h hG (aevalIdentity_4 η l)))).2.1, O.T.huMatrixEq, powEqMeasure_2 O h hG, matrixIdentity]
  refine le_trans ?_ (matrixBound _ _ _)
  have b₁ := matrixBound (O.embed u) (hiEndNNReal η l • V) ψ
  have b₂ := matrixBound (O.embed n) (hiEndNNReal η l • V) ψ
  rw [matrixIdentity_2] at b₁ b₂
  rw [matrixIdentity_2, zModSubmoduleZMod, ← hV, ← hEvalEqZero_2, matrixIdentity _ (O.embed u), matrixIdentity _ (O.embed n)]
  rw [matrixIdentity] at c₁ c₂
  rw [vojtaConjectureEqArithmetic h, NNReal.coe_add] at c₁
  have r := (hiEndNNReal η l).coe_nonneg
  have t := (aevalIdentity_4 η l).coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t, mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure subfieldInProof_3 (O : LiftingModel D η l G) (u Φ : W.M.F) : Prop where
  isUnitComap : Φ ∈ prodMapInProof G 1 {0, 1} (hiEndNNReal η l)
  grImpl : O.embed Φ = zModSubmoduleZMod O (basisVec 0) (basisVec 1)
  on : RenamingDisjointCondition (flatInProof p j 0 1) Φ
  isOpenMemTarget : IsAsymptotic (matrixSubmoduleZMod_2 W j) Φ (submoduleZMod_27 D η l j)
  cut : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) Φ → aevalEqRange W (aevalIdentity_4 η l) u = Φ

theorem existsLimSig (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (hS : MeasurableSet S) (hA : window η l ⊆ S)
    (hu : MvPolynomialPolynomialConstBallData O (aevalIdentity_8 p l) (S.indicator primeInProof_36) (S.indicator primeInProof_37) u) : ∃ Φ, subfieldInProof_3 O u Φ := by
  have hp : 3 ≤ p := by linarith [h.seven_le]
  have coneAckMembershipNe := fun {a} (ha : IsBoundedWeight p a) => exactsConst (η := η) (l := l) (j := j) (ϱ := aevalIdentity_8 p l) ha
  obtain ⟨C, up⟩ := logHeightLeFinrank_3 D hp (coneAckMembershipNe (hb.hp.indicatorInProof hS)) (coneAckMembershipNe (hb.hm.indicatorInProof hS)) (aevalIdentity_4 η l) hu.fix hu.isOpenMemTarget
    (ξ := submoduleZMod_27 D η l j) (by
      rw [submoduleZMod_27, liftDigitFiltration, liftDigitFiltration]
      congr 1
      · exact spanIdentityMemRangeEq D (exactsConst (unfoldFunProp η l))
          (fun i => (coneAckMembershipNe (hb.hp.indicatorInProof hS) i).intermediateFieldGt measurable_const)
          (fun i hi μ hμ => (hb.aIdentity h hA hi hμ).1.symm) (generalPositionSubmoduleZMod_2 0).valuationIdentity_2
      · exact spanIdentityMemRangeEq D (exactsConst (IsBoundedWeight.const 0))
          (fun i => (coneAckMembershipNe (hb.hm.indicatorInProof hS) i).intermediateFieldGt measurable_const)
          (fun i hi μ hμ => (hb.aIdentity h hA hi hμ).2.symm) (generalPositionSubmoduleZMod_2 1).valuationIdentity_2)
  set finiteIndexInProof := zModSubmoduleZMod O (basisVec 0) (basisVec 1)
  set β : ℕ → ℕ → W.M.F := fun m N => grpOver (fun i => submoduleZModMatrix j (aevalIdentity_4 η l) u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have finsuppSingle_2 : ∀ m N, AtTopMatrixCondition G 1 (finsuppSingle_6 {0, 1} (hiEndNNReal η l)) (β m N) := fun m N =>
    AtTopMatrixCondition.mvPolynomialNeIsHomogeneous h hG (fun i => finsuppSingleAevalIdentity h hG hu.finsuppSingle_2 (m + i)) N
  have low : ∀ m N, radius finiteIndexInProof ^ 2 ≤ conePairing (O.embed (β m N)) finiteIndexInProof := fun m N => by
    rw [hβ, LiftingModel.embed, grpOverIdentity_4 h hG O.T fun i => xMembership_3 (finsuppSingleAevalIdentity h hG hu.finsuppSingle_2 (m + i))]
    exact cLeMatrix (fun i => finitePlaceLeInfinitePlace h hG hb hS hA hu (m + i)) N
  have evalMemMul : ∀ m N, dist (O.embed (β m N)) finiteIndexInProof ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [submoduleZModEqMeasure h, ← powEqMeasure_2 O h hG] at this
    rw [integrableOnEqIoi, matrixIdentityEq_2]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have hTendstoEqTendstoIffDistTendstoZero : ∀ m, Tendsto (fun N => O.embed (β m N)) atTop (𝓝 finiteIndexInProof) := fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [evalMemMul m N])) ε)
  have iso : ∀ {x y}, x ∈ subInProof_15 G 1 → y ∈ subInProof_15 G 1 → dist (O.embed x) (O.embed y) = dist x y := fun hx hy =>
    (distIdentity_9 h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (hTendstoEqTendstoIffDistTendstoZero 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (xMembership_3 (finsuppSingle_2 0 _)) (xMembership_3 (finsuppSingle_2 0 _))] using this
  have isUnitComap : Φ ∈ prodMapInProof G 1 {0, 1} (hiEndNNReal η l) := mem_closure_of_tendsto lim (Eventually.of_forall (finsuppSingle_2 0))
  have grImpl : O.embed Φ = finiteIndexInProof := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (hTendstoEqTendstoIffDistTendstoZero 0)
    simpa only [iso (xMembership_3 (finsuppSingle_2 0 _)) (prodMapInProof.uMembership isUnitComap)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← grImpl, iso (xMembership_3 (finsuppSingle_2 m _)) (prodMapInProof.uMembership isUnitComap)] using tendsto_iff_dist_tendsto_zero.1 (hTendstoEqTendstoIffDistTendstoZero m))
  have on : RenamingDisjointCondition (flatInProof p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := atTopIdentity (p := p) (j := j) I
    refine (isClosedIdentity_2 {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (grpOverMembership _ N).2.2.2 _ ((isClosedIdentity_2 {γ}).1.projIdentitySmul (isClosedIdentity_2 {γ}).2) fun i _ _ e => ?_
    exact e ▸ boxZeroNeOne hu.fix _ (m + i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, isUnitComap, grImpl, on, le_antisymm ?_ (distMeasureNonneg _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [evalMemMul 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, aevalEqRange W (aevalIdentity_4 η l) u = projFixedByStabilizer (submoduleZMod_9 p j 0 1) (submoduleZModMatrix j (aevalIdentity_4 η l) u i) := fun i => by
      rw [iocIdentity (subgroupZModSubmoduleZMod i) hu.fix, subgroupZModEqSubmoduleZMod, submoduleZModMatrix]
    have cone := submoduleMatrixIsClosed (X := W.M.F) (submoduleZMod_9 p j 0 1)
    have h₁ : radius (aevalEqRange W (aevalIdentity_4 η l) u) ^ 2 ≤ conePairing Φ (aevalEqRange W (aevalIdentity_4 η l) u) :=
      cLeMatrix_2 lim fun N => cLeMatrix (fun i => by rw [pr (0 + i)]; exact (projIdentity cone.1 cone.2 _).2.1.ge) N
    have h₂ := (projIdentity cone.1 cone.2 (submoduleZModMatrix j (aevalIdentity_4 η l) u 0)).2.2.2.2 Φ fix
    have h₃ := finitePlaceLeInfinitePlace h hG hb hS hA hu 0
    rw [← projFixedByStabilizer, ← pr 0] at h₂
    rw [show zModSubmoduleZMod O (basisVec 0) (basisVec 1) = O.embed Φ from grImpl.symm, matrixIdentityEq_2,
      (distIdentity_9 h hG O.T (xMembership_3 (finsuppSingleAevalIdentity h hG hu.finsuppSingle_2 0)) (prodMapInProof.uMembership isUnitComap)).2.2] at h₃
    have h₄ := integrableOnEqIoi Φ (aevalEqRange W (aevalIdentity_4 η l) u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end ArithmeticProofFramework.ResidueGeometry.LevelLift
