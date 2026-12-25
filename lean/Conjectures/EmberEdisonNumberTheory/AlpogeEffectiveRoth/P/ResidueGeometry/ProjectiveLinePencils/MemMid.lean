module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ProjectiveLinePencils.ZModOnePoint
import all Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Shift
import all Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ValuationMvPolynomialCondition

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
open RadialMetricAction IsCompleteCAT0 ResidueGeometry OnePointIcoTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j} [W.IsDense]
  {O : LiftingModel D η l G} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : PrimePowerFiltrationRule W (j + 1)}

abbrev eXImpl (p j : ℕ) : MixedSampleSpace → ZMod (p ^ (j + 1)) := evenForm (column (1 : stableGLModPow p j) 0)
abbrev mvPolynomialInProof_12 (p j : ℕ) : MixedSampleSpace → ZMod (p ^ (j + 1)) := evenForm (column (1 : stableGLModPow p j) 1)

theorem zModEqX_3 (X Y : MixedSampleSpace → ZMod (p ^ (j + 1))) : onePointZMod X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  simp [onePointZMod]
theorem zModEqAdd_4 (X Y : MixedSampleSpace → ZMod (p ^ (j + 1))) :
    onePointZMod X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  simp [onePointZMod, ZMod.val_one]
theorem zModIdentity_50 : contDiffAtInProof j ((0 : ZMod p) : OnePoint (ZMod p)) = reduceModP (column (1 : stableGLModPow p j) 0) := by simp [contDiffAtInProof, OnePointIcoTheory.matrixIdentity_10, onePointZMod_9]

include h hG
theorem mvPolynomialMid (hq : O.Lift c γ q) {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ onePointZMod_3 p ∨ ∃ t, onePointEmbedding p t = s) :
    let z := onePointZMod_8 (q (eXImpl p j)) (q (fun ω => eXImpl p j ω + mvPolynomialInProof_12 p j ω) ⊞₂ c • G.up (j + 1) (mvPolynomialInProof_12 p j)) (q (mvPolynomialInProof_12 p j))
    frobeniusLimit p (onePointZMod_3 p) z s ∈ subInProof_15 G 1 ∧ O.embed (frobeniusLimit p (onePointZMod_3 p) z s) = zModOnePoint_2 O γ s ⊞₂ (c + c) • V' O 1 := by
  have mid := addGt_18 h hG hq (g := 1) rfl (1 : ZMod p)
  rw [onePointZMod_11, lab, zModEqAdd_4] at mid
  exact aevalEqAlgebraMap h hG hq.isBoundedWeight rfl (zModIdentity_50 (p := p) ▸ zModFinrankIdentity h hG hq 1) mid (zModFinrankIdentity_2 h hG hq 1) (add_zero _)
    (by rw [zero_add]) hs

theorem mvPolynomialSubgroupZMod (hq : O.Lift c γ q) {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ onePointZMod_3 p ∨ ∃ t, onePointEmbedding p t = s) :
    let z := onePointZMod_8 (q (eXImpl p j) ⊞₂ c • G.up (j + 1) (mvPolynomialInProof_12 p j)) (q fun ω => eXImpl p j ω + mvPolynomialInProof_12 p j ω) (q (mvPolynomialInProof_12 p j))
    frobeniusLimit p (onePointZMod_3 p) z s ∈ subInProof_15 G 1 ∧ O.embed (frobeniusLimit p (onePointZMod_3 p) z s) = zModOnePoint_2 O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, f⟩ := fieldIdentityEqCoord (1 : stableGLModPow p j) (1 : ZMod p)
  have mid := addGt_18 h hG hq (g := g) f.span (0 : ZMod p)
  have fst := zModFinrankIdentity h hG hq g
  have snd := zModFinrankIdentity_2 h hG hq g
  rw [onePointZMod_11, lab, zModEqX_3] at mid
  rw [f.line, f.hZModIdentity_5, zModEqAdd_4] at fst
  rw [f.hSubmoduleZModIdentity, f.hZModIdentity_4] at snd
  exact aevalEqAlgebraMap h hG hq.isBoundedWeight f.span mid fst snd (add_zero _) (by rw [add_zero]) hs

theorem mvPolynomialOnePoint (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (eXImpl p j) ⊞₂ q (mvPolynomialInProof_12 p j)) ⊞₂ onePointZMod_11 q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ subInProof_15 G 1 ∧
      O.embed u = O.Z.F (γ + γ) (contDiffAtInProof j s) ⊞₂ O.Z.F γ (contDiffAtInProof j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  have flat : onePointZMod_11 q q 1 (s : OnePoint (ZMod p)) = q (eXImpl p j) ⊞₂ q (mvPolynomialInProof_12 p j) := by
    simpa only [nsmul_eq_mul, onePointZMod_11, lab, onePointZMod, onePointZMod_2] using
      (hq.mono h hG hq le_rfl fun _ _ => le_rfl).valuationLeSize hq.isCenteredEquivariant.eqv hq.isCenteredEquivariant.eqv s.val (submoduleZModFinrankIdentity_4 1)
  obtain ⟨mem, grImpl⟩ := finsuppSingleEqMatrixIdentity h hG hq hq 1 (s : OnePoint (ZMod p))
  obtain ⟨mem', hClsIdentity⟩ := finsuppSingleEqMatrixIdentity_2 h hG hq 1 (s : OnePoint (ZMod p))
  have ind := linearIndependentZMod_4 (linearIndependentZMod (1 : stableGLModPow p j)) (s : OnePoint (ZMod p))
  have d₀ := ind.ne_zero 0
  have d₁ := ind.ne_zero 1
  have F₀ := O.subgroupZModEvalIff h hG 1 hq.isBoundedWeight d₀
  have outPrime := (distIdentity_39 (constMeasureSmulEq O.Z d₀) (constMeasureSmulEq O.Z d₁)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact O.Z.matrixEqZero_7 ha hb ind)
    ⟨γ, hq.isBoundedWeight, rfl⟩ ⟨γ, hq.isBoundedWeight, rfl⟩ ⟨γ, hq.isBoundedWeight, rfl⟩ (constMeasureSmulEq O.Z d₁).zero).2.2
  have prod := (O.finrankIdentityMatrix h hG ((O.evalIffSmul_7 h hG 1).box _ F₀ _ (O.subgroupZModEvalIff h hG 1 hq.isBoundedWeight d₁)) F₀ c c c c).2
  rw [boxEqTop, boxEqTop, ← O.Z.addIdentity_13 hq.isBoundedWeight hq.isBoundedWeight d₀] at outPrime
  rw [← boxIdentity, addIdentity_5] at prod
  rw [← flat]
  refine ⟨AtTopMatrixCondition.uMembership (mem.box h hG mem'), ?_⟩
  rw [O.huMatrixEq_2 h hG (AtTopMatrixCondition.uMembership mem) (AtTopMatrixCondition.uMembership mem'), grImpl, hClsIdentity, boxMidIdentityEq _ (c • V' O 1), boxMidIdentityEq _ (c • V' O 1)]
  exact prod.trans ((boxMidIdentityEq _ _).trans (congrArg (· ⊞₂ _) outPrime))

theorem distLeCard_10 (s : ZMod p) :
    let γ := (lo η l).toNNReal • windowIndicator η l
    dist (aevalIdentity_3 O γ 1 (onePointZMod_26 p) s) (O.Z.F (γ + γ) (contDiffAtInProof j s) ⊞₂ O.Z.F γ (contDiffAtInProof j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * windowMass η := by
  intro γ
  have hγ : IsBoundedWeight p γ := (indicatorBase_2 η l).smul _
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * windowIndicator η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (valuePos_9 h).le]
  have three : 2 * Real.exp (windowMass η) ≤ (onePointZMod_26 p).card * ((1 : ℝ≥0) : ℝ) := by
    rw [cardIdentity_21]
    push_cast
    linarith [h.expBound_2.2.2, h.eta_lt]
  have coneAckMembershipNe := mulIdentity_113 h le_rfl three eγ
  have ind := linearIndependentZMod_4 (linearIndependentZMod (1 : stableGLModPow p j)) (s : OnePoint (ZMod p))
  have on := smulMeasurableRealToNNReal hγ (onePointZMod_26 p).card
  have off := indicatorMeasurableSetSingleton hγ
  have size : 0 ≤ η * l := mul_nonneg h.eta_pos.le (by linarith [h.two_le_l])
  have finsuppStrictBound : 0 ≤ windowMass η := by linarith [h.expBound_2.1, h.eta_pos]
  have isOpenMemTarget : ∀ μ, |(μ - lo η l) * windowIndicator η l μ| ≤ η * l * windowIndicator η l μ := fun μ => by
    by_cases hw : μ ∈ window η l
    · rw [indicatorBaseEqOne hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (sub_nonneg.2 hw.1.le)]
      have := hw.2
      rw [hiEnd] at this
      rw [lo]
      linarith
    · simp [indicatorBaseEqZero hw]
  have b₀ := distLeReal O.Z (O.castGtNeSec h hG) h (ind.ne_zero 0) on (hγ.add hγ) size fun μ _ => by
    refine (isOpenMemTarget μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    rw [(coneAckMembershipNe μ).2.1, Pi.add_apply, NNReal.coe_add, eγ, cardIdentity_21]
    push_cast
    ring
  have b₁ := distLeReal O.Z (O.castGtNeSec h hG) h (ind.ne_zero 1) off hγ size fun μ _ => by
    refine (isOpenMemTarget μ).trans_eq' (congrArg _ ?_)
    rw [(coneAckMembershipNe μ).2.2, eγ]
    push_cast
    ring
  rw [aevalIdentityEqCard hγ 1 _ (fun μ _ => (coneAckMembershipNe μ).1)]
  refine (distIdentity_33 O.Z ind on off (hγ.add hγ) hγ).trans_le
    ((add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt finsuppStrictBound]
  ring

theorem toNNRealDist_2 (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowIndicator η l) q) (s : ZMod p) :
    let y : PrimePowerFiltrationRule W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (q (eXImpl p j)) (q (fun ω => eXImpl p j ω + mvPolynomialInProof_12 p j ω) ⊞₂ y (mvPolynomialInProof_12 p j)) (q (mvPolynomialInProof_12 p j)))
      (onePointEmbedding p s)) ((q (eXImpl p j) ⊞₂ q (mvPolynomialInProof_12 p j)) ⊞₂ onePointZMod_11 q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * windowMass η := by
  obtain ⟨mem, grImpl⟩ := mvPolynomialMid h hG hq (.inr ⟨(s : OnePoint (ZMod p)), rfl⟩)
  obtain ⟨mem', hClsIdentity⟩ := mvPolynomialOnePoint h hG hq s
  have T := starIdentity O h hG 1
  intro y
  rw [← O.distIdentity_38 h hG mem mem', grImpl, hClsIdentity, aevalIdentityIdentity_23, T.distBound (aevalIdentity_75 h hG hq.isBoundedWeight 1 _ _)
    (T.boxOnePoint (memInProof O h hG 1 (hq.isBoundedWeight.add hq.isBoundedWeight) (matrixIdentityNeZero _ _)) (memInProof O h hG 1 hq.isBoundedWeight (matrixIdentityNeZero _ _)))]
  exact distLeCard_10 h hG s

end ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
