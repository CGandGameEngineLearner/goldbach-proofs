module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.CovIs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ} {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j}

theorem algebraicNumbersEqConj {Γ : Type} [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') : ∃ g : mixedRenamingGroup, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem leAntisymmSmulComm (g : mixedRenamingGroup) {Ξ x y : W.M.F} (h : IsAsymptotic Ξ x y) : IsAsymptotic (g • Ξ) (g • x) (g • y) :=
  le_antisymm ((distMeasureBound_2 fun t => by rw [← smul_comm, ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq, _root_.dist_smul]).trans_eq h)
    (distMeasureNonneg _ _ _)

variable [W.IsDense] {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {u Φ : W.M.F}
include h hG
theorem subfieldInProof_3.inlBound_2 (hΦ : subfieldInProof_3 O u Φ) : Φ ⊞₂ hiEndNNReal η l • G.up (j + 1) (submoduleZMod_6 p j 2) =
    stableGLToRenaming _ evenEmbedding (finsuppDomLCongr p j 1 2) • Φ ⊞₂ hiEndNNReal η l • G.up (j + 1) (submoduleZMod_6 p j 1) := by
  have s₀ : column (finsuppDomLCongr p j 1 2) 0 = basisVec 0 := equivIdentity 1 2 0
  have s₁ : column (finsuppDomLCongr p j 1 2) 1 = basisVec 2 := equivIdentity 1 2 1
  obtain ⟨m, grImpl, -⟩ := hΦ.move h hG (finsuppDomLCongr p j 1 2)
  have m' := prodMapInProof.uMembership (prodMapInProof.aevalIdentity_2 h hG (coePairImagePairEq (g' := 1) s₀ s₁) m)
  have cone := (isClosedInProof_3 h hG (1 : stableGLModPow p j)).1
  have mG := fun a => cone.smul (hiEndNNReal η l) _ (submoduleZModMembership h hG O 1 a)
  have coverInProof_2 := fun a => O.Z.succCondition.cone.smul (hiEndNNReal η l) _ (O.succCondition_2 h hG (zModNeZero_2 a))
  have kV := fun a b => O.Z.succCondition.cone.smul (hiEndNNReal η l) _ (succCondition_3 O h hG (zModNeZero_2 a) (zModNeZero_2 b))
  have V : ∀ a b c, (O.G' (basisVec a) ⊞₂ O.G' (basisVec b)) ⊞₂ O.G' (basisVec c) =
      O.embed ((G.up (j + 1) (submoduleZMod_6 p j a) ⊞₂ G.up (j + 1) (submoduleZMod_6 p j b)) ⊞₂ G.up (j + 1) (submoduleZMod_6 p j c)) := fun a b c => by
    have mem := submoduleZModMembership h hG O 1
    exact ((distIdentity_9 h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (distIdentity_9 h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀, u₁₂, ind⟩ := indepIff.1 (submoduleZMod_19.comp (uniqueApplySymmApply (Equiv.prodAssoc _ _ _)) :
    IsUniformLocal (pairVariables (submoduleZMod_6 p j 0) (submoduleZMod_9 p j 1 2)))
  have assoc := fun {y y'} => fun hy hy' =>
    (distIdentity_3 ind (y := y) (y' := y') ((leSuccSubmoduleZMod h hG).isCentered _ u₀) ((leSuccSubmoduleZMod h hG).eqv.aevalEqU u₀) hy hy').2
  have f₁ := ((leSuccSubmoduleZMod h hG).eqv.aevalEqU (generalPositionSubmoduleZMod_2 1).valuationIdentity_2).mono (submoduleInjective _ (submoduleZMod_6 p j 2))
  have f₂ := ((leSuccSubmoduleZMod h hG).eqv.aevalEqU (generalPositionSubmoduleZMod_2 2).valuationIdentity_2).mono (submoduleInjective_2 (submoduleZMod_6 p j 1) _)
  refine dist_eq_zero.1 ((distIdentity_9 h hG O.T (cone.box _ (prodMapInProof.uMembership hΦ.isUnitComap) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(distIdentity_9 h hG O.T (prodMapInProof.uMembership hΦ.isUnitComap) (mG 2)).2.1, (distIdentity_9 h hG O.T m' (mG 1)).2.1, O.T.huMatrixEq, O.T.huMatrixEq,
    dist_eq_zero]
  change O.embed _ ⊞₂ _ • O.G' (basisVec 2) = O.embed _ ⊞₂ _ • O.G' (basisVec 1)
  rw [hΦ.grImpl, grImpl, s₀, s₁, zModSubmoduleZMod, zModSubmoduleZMod, dFunLikeNeIffEq (unfoldFunProp η l) (kV 0 1) (coverInProof_2 2) (zModNeZero_2 0),
    dFunLikeNeIffEq (unfoldFunProp η l) (kV 0 2) (coverInProof_2 1) (zModNeZero_2 0), ← boxIdentity, ← boxIdentity, V, V, ← assoc f₁ f₂,
    ← assoc f₂ f₁, boxMidIdentityEq (G.up _ (submoduleZMod_6 p j 1))]

theorem subfieldInProof_3.split (hΦ : subfieldInProof_3 O u Φ) : Φ = hiEndNNReal η l • G.up (j + 1) (submoduleZMod_6 p j 1) ⊞₂ projFixedByStabilizer (submoduleZMod_6 p j 0) Φ := by
  have fix := hΦ.aevalEqU h hG
  have realInProof_41 := eqvSmulGt (leSuccSubmoduleZMod h hG) (hiEndNNReal η l)
  have t₀ : moveVar (stableGLToRenaming _ evenEmbedding (finsuppDomLCongr p j 1 2)) (submoduleZMod_6 p j 0) = submoduleZMod_6 p j 0 := (locEqSubmoduleZMod _ _).trans (congrArg evenForm (equivIdentity 1 2 0))
  have t₁ : moveVar (stableGLToRenaming _ evenEmbedding (finsuppDomLCongr p j 1 2)) (submoduleZMod_6 p j 1) = submoduleZMod_6 p j 2 := (locEqSubmoduleZMod _ _).trans (congrArg evenForm (equivIdentity 1 2 1))
  have fix' : IsFixedByStabilizer (submoduleZMod_9 p j 0 2) (stableGLToRenaming _ evenEmbedding (finsuppDomLCongr p j 1 2) • Φ) := by
    rw [submoduleZMod_9, ← t₀, ← t₁]
    exact fix.smul _
  have e := congrArg (projFixedByStabilizer (submoduleZMod_9 p j 0 1)) (hΦ.inlBound_2 h hG)
  have cone := submoduleMatrixIsClosed (X := W.M.F) (submoduleZMod_9 p j 0 1)
  rw [boxMidIdentityEq, boxMidIdentityEq (_ • Φ), projectionToBaseCongrMatrixEq (indepIff.1 submoduleZMod_19).2.2.symm (fun _ _ e => e)
      (realInProof_41.isCentered _ (generalPositionSubmoduleZMod_2 2).valuationIdentity_2) (realInProof_41.eqv.aevalEqU (generalPositionSubmoduleZMod_2 2).valuationIdentity_2) fix, projFixedByStabilizer, projEqX (cone.1.projIdentitySmul cone.2) fix,
    projMonoEq (Z := submoduleZMod_9 p j 0 1) (Z' := submoduleZMod_9 p j 1 0) (dependsOnGt _ Prod.swap) (dependsOnGt _ Prod.swap),
    distBoundUIdentityEq (indepIff.1 (bijectiveIffHasInverse submoduleZMod_19)).2.2 (submoduleInjective _ _) (realInProof_41.isCentered _ (generalPositionSubmoduleZMod_2 1).valuationIdentity_2)
      (realInProof_41.eqv.aevalEqU (generalPositionSubmoduleZMod_2 1).valuationIdentity_2) fix'] at e
  have keep := locIdentity_3 (stableGLToRenaming _ evenEmbedding (finsuppDomLCongr p j 1 2)) (submoduleZMod_6 p j 0) Φ
  have f₀ : IsFixedByStabilizer (submoduleZMod_6 p j 0) (projFixedByStabilizer (submoduleZMod_6 p j 0) Φ) := (projIdentity (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 Φ).1
  rw [t₀, f₀ _ t₀] at keep
  rwa [← keep] at e

theorem subfieldInProof_3.lift (hΦ : subfieldInProof_3 O u Φ) {a a' : ℝ → ℝ≥0} (hu : MvPolynomialPolynomialConstBallData O (aevalIdentity_8 p l) a a' u) :
    O.Lift (hiEndNNReal η l) (windowTent η l) (locInProof_3 (submoduleZMod_6 p j 0) (projFixedByStabilizer (submoduleZMod_6 p j 0) Φ)) := by
  have split := hΦ.split h hG
  set q₀ := projFixedByStabilizer (submoduleZMod_6 p j 0) Φ
  have hψ := unfoldFunProp (p := p) η l
  have g₀ := generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := indepIff.1 g₀.valuationIdentity_2
  have f₀ : IsFixedByStabilizer (submoduleZMod_6 p j 0) q₀ := (projIdentity (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 Φ).1
  obtain ⟨eqv, hEqv_8⟩ := eqvEqY u₀ f₀
  set q := locInProof_3 (submoduleZMod_6 p j 0) q₀
  have realInProof_41 := eqvSmulGt (leSuccSubmoduleZMod h hG) (hiEndNNReal η l)
  have n₀ : IsPolarToInvariants q₀ := by
    rw [matrixConditionIffPolynomialIff, ← (polynomialIffMatrixCondition ind.symm (realInProof_41.isCentered _ u₁) (realInProof_41.eqv.aevalEqU u₁) f₀).1, ← split, ← matrixConditionIffPolynomialIff]
    exact hΦ.topInProof_2
  have eqvRefl : IsCenteredEquivariant q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := algebraicNumbersEqConj u₀ hL
    rw [← eqv g _ u₀, hEqv_8]
    exact n₀.g g⟩
  have comapBoundZeroLeOneLe := O.succCondition_2 h hG (zModNeZero_2 (p := p) (j := j) 0)
  have hMatrixEqMul_2 : ∀ L, IsUniformLocal L → conePairing (q L) (G.up (j + 1) L) = hiEndNNReal η l * (j * windowMass η) := fun L hL => by
    obtain ⟨g, rfl⟩ := algebraicNumbersEqConj u₀ hL
    rw [← eqv g _ u₀, ← (leSuccSubmoduleZMod h hG).eqv g _ u₀, matrixIdentity_11, hEqv_8,
      ← matrixIdentity_27 ind.symm (realInProof_41.isCentered _ u₁) (realInProof_41.eqv.aevalEqU u₁) f₀ ((leSuccSubmoduleZMod h hG).eqv.aevalEqU u₀), ← split]
    refine (distIdentity_9 h hG O.T (prodMapInProof.uMembership hΦ.isUnitComap) (submoduleZModMembership h hG O 1 0)).2.2.symm.trans ?_
    have topInProof := O.Z.topInProof hψ (finsuppLapply_2 0) (d := reduceModP (basisVec 0 : VectorModPow p j)) (by simp [zModEqFinsupp])
    change conePairing (O.embed Φ) (O.G' (basisVec 0)) = _
    rw [hΦ.grImpl, zModSubmoduleZMod, matrixIdentity, RadialMetricAction.IdealIndRenameBindData.matrixBound topInProof
        (finsuppLapply_4 hψ (O.Z.succCondition.cone.smul _ _ (succCondition_3 O h hG (zModNeZero_2 0) (zModNeZero_2 1)))
          (by simp [zModEqFinsupp])) (finsuppLapply_4 hψ comapBoundZeroLeOneLe (by simp [zModEqFinsupp])), (comapBoundZeroLeOneLe.coneAckMembershipNe hψ).1 _ (zModNeZero_2 0),
      matrixIdentity_2, boxMidIdentityEq, matrixIdentity_31, matrixIdentityEq_2, powEqMul_5 h hG u₀,
      show conePairing (O.G' (basisVec 0)) (O.G' (basisVec 1)) = _ from (distIdentity_9 h hG O.T (submoduleZModMembership h hG O 1 0) (submoduleZModMembership h hG O 1 1)).2.2]
    simp [show conePairing (G.up (j + 1) (evenForm (column 1 0))) (G.up (j + 1) (evenForm (column 1 1))) = 0 from matrixEqZero_17 h hG g₀.valuationIdentity_2]
  have le : Le q fun E => hiEndNNReal η l • entropyFiltration W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, lamSubmodule, i₂⟩ := indepIff.1 (submoduleZMod_19 (p := p) (j := j))
    have plus : SubmoduleMatrixSubmoduleSize (aevalIdentity_8 p l • entropyFiltration W (submoduleZMod_6 p j 2) ⊞₂ u) := IsFixedByStabilizer.impMono (Z := pairVariables (submoduleZMod_9 p j 0 1) (submoduleZMod_6 p j 2))
      ((submoduleMatrixIsClosed _).1.box _ (((submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 lamSubmodule.1)).mono (submoduleInjective_2 _ _)) _
        (hu.fix.mono (submoduleInjective _ _))) submoduleZMod_19.1
    have e := monoSubsetUnionRightEq τ plus (aevalIdentity_4 η l)
    rw [fixed, lamSubmoduleIdentity lamSubmodule i₂.symm hu.fix (vojtaConjectureEqArithmetic h ▸ le_add_self), vojtaConjectureEqArithmetic h, add_tsub_cancel_right,
      hΦ.cut (hΦ.aevalEqU h hG), split, ← hEqv_8, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, smul_comm, smul_comm τ, locIdentity τ lamSubmodule.1, eqv τ _ u₀,
      (leSuccSubmoduleZMod h hG).eqv τ _ u₁, t₀, t₁, t₂, boxMidIdentityEq, boxMidIdentityEq (_ • entropyFiltration W _)] at e
    have u₃ : IsUniformLocal (pairVariables (pairVariables (submoduleZMod_6 p j 1) fun ω => submoduleZMod_6 p j 0 ω + submoduleZMod_6 p j 2 ω) (submoduleZMod_6 p j 2)) :=
      equivOfBijective submoduleZMod_19 (f := fun x => ((x.1.2, x.1.1 + x.2), x.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have submoduleEqM := (indepIff.1 (indepIff.1 u₃).1).2.1
    have sh := addIdentity_36 realInProof_41.eqv ((hG.matrixGtIndicatorBase h j.le_succ).2.2.1.smul (hiEndNNReal η l)) u₃ (eqvRefl.isCentered _ submoduleEqM) (eqv.aevalEqU submoduleEqM)
    obtain ⟨-, hIndepIffSubmoduleZMod, i₁⟩ := indepIff.1 (bijectiveIffHasInverse (submoduleZMod_19 (p := p) (j := j)))
    have submoduleZMod_2 : IsFixedByStabilizer (submoduleZMod_9 p j 0 2) (hiEndNNReal η l • entropyFiltration W (submoduleZMod_6 p j 2)) :=
      ((submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 lamSubmodule.1)).mono (submoduleInjective_2 _ _)
    have algebraMapIdentity_5 : IsFixedByStabilizer (submoduleZMod_9 p j 0 2) (q (submoduleZMod_6 p j 0)) := (eqv.aevalEqU u₀).mono (submoduleInjective _ _)
    have hEqvIdentity : IsFixedByStabilizer (submoduleZMod_9 p j 0 2) (q fun ω => submoduleZMod_6 p j 0 ω + submoduleZMod_6 p j 2 ω) :=
      (eqv.aevalEqU submoduleEqM).mono (dependsOnGt (submoduleZMod_9 p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' => distIdentity_3 i₁ (y := y) (y' := y') (realInProof_41.isCentered _ u₁) (realInProof_41.eqv.aevalEqU u₁) hy hy'
    have base : (q fun ω => submoduleZMod_6 p j 0 ω + submoduleZMod_6 p j 2 ω) ⊞₂ hiEndNNReal η l • entropyFiltration W (submoduleZMod_6 p j 2) =
        q (submoduleZMod_6 p j 0) ⊞₂ hiEndNNReal η l • entropyFiltration W (submoduleZMod_6 p j 2) := by
      rw [← dist_eq_zero, ← (cancel ((submoduleMatrixIsClosed _).1.box _ hEqvIdentity _ submoduleZMod_2) ((submoduleMatrixIsClosed _).1.box _ algebraMapIdentity_5 _ submoduleZMod_2)).1,
        (cancel hEqvIdentity submoduleZMod_2).2, (cancel algebraMapIdentity_5 submoduleZMod_2).2, ← e, dist_eq_zero, boxMidIdentityEq _ (q _), boxMidIdentityEq _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := algebraicNumbersEqConj hIndepIffSubmoduleZMod hE
    obtain rfl : moveVar g (submoduleZMod_6 p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : moveVar g (submoduleZMod_6 p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [isometrySmulLipschitzWithEq] at this
    rwa [eqv g _ submoduleEqM, eqv g _ u₀, smul_comm, locIdentity g lamSubmodule.1] at this
  refine ⟨hψ, eqvRefl, le, hMatrixEqMul_2, ?_, fun L hL => ?_⟩
  · have mvPolynomialInProof_5 : q₀ ∈ subInProof_15 G 1 := hEqv_8 ▸ xMembership_3 (finsuppSingle_4 h hG 1 0 eqv le hMatrixEqMul_2)
    have mG := (isClosedInProof_3 h hG (1 : stableGLModPow p j)).1.smul (hiEndNNReal η l) _ (submoduleZModMembership h hG O 1 1)
    have e : O.embed Φ = hiEndNNReal η l • O.G' (basisVec 1) ⊞₂ O.embed q₀ := by
      rw [← O.T.huMatrixEq, split]
      exact (distIdentity_9 h hG O.T mG mvPolynomialInProof_5).2.1
    obtain ⟨topInProof, comapBound⟩ := O.finrankIdentityEqZero h hG 1 1
    have off : ∀ {y : W.M.F}, IsFixedByStabilizer (submoduleZMod_6 p j 0) y → (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) 1).subalgebraMvPolynomial W y := fun hy => by
      rw [matrixZModSubgroupZMod, map_one]
      exact iffInvOneOneSmul.2 (((generalPositionSubmoduleZMod_2 0).renamingZIdentity hy).existsMvPolynomialAeval (by simp [iffInjectivePrime]))
    have par := fun {y} hy => (evalIffSmul_2 (x := y) topInProof hy).stepCondition (hiEndNNReal η l)
    have k₀ := (evalIffSmul topInProof).smul (hiEndNNReal η l) _ (comapBound _ (off ((leSuccSubmoduleZMod h hG).eqv.aevalEqU u₀))).1
    have k₁ := (O.finrankIdentityEqZero_2 h hG hψ 1 1 (zModNeZero_2 (j := j) 0)).1
    have coverInProof_2 := fun a => O.Z.succCondition.cone.smul (hiEndNNReal η l) _ (O.succCondition_2 h hG (zModNeZero_2 a))
    rw [hΦ.grImpl, zModSubmoduleZMod, boxIdentity, ← dFunLikeNeIffEq hψ (coverInProof_2 0) (coverInProof_2 1) (zModNeZero_2 0), boxMidIdentityEq _ (O.embed q₀)] at e
    rw [hEqv_8, ← zModEqFinsupp (j := j), ← dist_eq_zero, ← RadialMetricAction.IdealIndRenameBindData.distBound (valueEqZero_12 topInProof (hiEndNNReal η l))
      (par (comapBound _ (off f₀)).1) (par ((evalIffSmul topInProof).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := algebraicNumbersEqConj u₀ hL
    have p₁ := spanRange_5 (D := D) (j := j + 1) (exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) hψ)
    have p₂ := exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) (IsBoundedWeight.const (p := p) 0)
    rw [← eqv g _ u₀, ← eqvMatrix _ g _ u₀, liftDigitFiltration, ← p₁.eqv g _ u₀, hEqv_8]
    refine leAntisymmSmulComm g (le_antisymm (le_trans (distMeasureBound_2 fun t => ?_) hΦ.isOpenMemTarget.le) (distMeasureNonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.seven_le]
    have x₀ := (submoduleMatrixIsClosed _).1.smul t _ (matrixConditionMatrix (W := W) u₀).2
    have x₁ := (submoduleMatrixIsClosed _).1.smul t _ (matrixConditionMatrix (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, IsPolarToInvariants x → IsFixedByStabilizer (submoduleZMod_6 p j 1) x → IsPolarToInvariants (x ⊞₂ t • truncEntropySum W (j + 1) (submoduleZMod_6 p j 1)) → IsFixedByStabilizer (submoduleZMod_6 p j 0) y →
        projFixedByStabilizer (submoduleZMod_6 p j 0) ((x ⊞₂ y) ⊞₂ t • matrixSubmoduleZMod_2 W j) = y ⊞₂ t • truncEntropySum W (j + 1) (submoduleZMod_6 p j 0) := fun casesZero fx hPowIdentity_28 xEqZero => by
      have closeInProof := (submoduleMatrixIsClosed _).1.box _ xEqZero _ x₀
      rw [matrixSubmoduleZMod_2, boxMidIdentityEq (truncEntropySum W _ _), boxIdentity,
        (distIdentity_2 ind.symm casesZero ((matrixConditionMatrix u₁).1.smul t) hPowIdentity_28 fx x₁ xEqZero x₀).2.2,
        projectionToBaseCongrMatrixEq ind.symm (fun _ _ e => e) hPowIdentity_28 ((submoduleMatrixIsClosed _).1.box _ fx _ x₁) closeInProof, projFixedByStabilizer,
        projEqX ((submoduleMatrixIsClosed _).1.projIdentitySmul (submoduleMatrixIsClosed _).2) closeInProof]
    have hPowLeG := ((O.liftInProof_2 h hG).smul h hG (hiEndNNReal η l)).isAsymptotic_digitFiltration _ u₁
    rw [← pr (realInProof_41.isCentered _ u₁) (realInProof_41.eqv.aevalEqU u₁) ((hPowLeG.zMod_3 u₁ hp (exactsConst ((IsBoundedWeight.const 0).smul _))).1 t) f₀,
      ← pr ((spanRange_5 p₂).isCentered _ u₁) ((spanRange_5 (D := D) p₂).eqv.aevalEqU u₁)
        (((leAntisymmTransEq _ _).zMod_3 u₁ hp p₂).1 t) (p₁.eqv.aevalEqU u₀), ← split, boxMidIdentityEq (digitFiltration D _ _ (submoduleZMod_6 p j 1))]
    exact ((lipschitzWithProj ((submoduleMatrixIsClosed (submoduleZMod_6 p j 0)).1.projIdentitySmul (submoduleMatrixIsClosed _).2)).dist_le_mul _ _).trans_eq (one_mul _)

end ArithmeticProofFramework.ResidueGeometry.LevelLift
