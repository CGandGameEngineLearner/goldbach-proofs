module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Subfield

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ} {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j}

section WeightedProjectiveModel
variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {B : WeightedProjectiveModel p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : FpSpace p}
theorem finsuppLapply_2 (i : ℕ) : IsNonzeroFinitelySupported p (Finsupp.lapply i) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
    (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
theorem finsuppLapply_4 (hγ : IsBoundedWeight p γ) (hy : B.SuccCondition y) {i : ℕ} (hd : d i ≠ 0) :
    RadialMetricAction.IdealIndRenameBindData (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  evalIffSmul_2 (B.topInProof hγ (finsuppLapply_2 i) hd) ((hy.coneAckMembershipNe hγ).2.2 d _ (finsuppLapply_2 i) hd)
theorem dFunLikeNeIffEq (hγ : IsBoundedWeight p γ) (hy : B.SuccCondition y) (hy' : B.SuccCondition y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hd
  rw [boxMidIdentityEq _ y', boxMidIdentityEq y y', RadialMetricAction.IdealIndRenameBindData.elimInProof (B.topInProof hγ (finsuppLapply_2 i) hi) (finsuppLapply_4 hγ hy' hi)
    (finsuppLapply_4 hγ hy hi)]
theorem indNeZeroEq (hγ : IsBoundedWeight p γ) (hy : B.SuccCondition y) (hy' : B.SuccCondition y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have ne : d' ≠ 0 := ind.ne_zero 1
  have topInProof := B.topInProof hγ (finsuppLapply_2 i) hd
  have par : RadialMetricAction.IdealIndRenameBindData (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [RadialMetricAction.IdealIndRenameBindData, matrixIdentity, B.matrixEqZero_7 hγ hγ ind, B.matrixEqZero_13 hγ hγ (finsuppLapply_2 i) ne hd', add_zero]
  rw [boxMidIdentityEq, ← RadialMetricAction.IdealIndRenameBindData.elimInProof topInProof (RadialMetricAction.IdealIndRenameBindData.box topInProof (finsuppLapply_4 hγ hy' hd) par) (finsuppLapply_4 hγ hy hd),
    dFunLikeNeIffEq hγ hy' hy ne, boxMidIdentityEq y' y, boxMidIdentityEq (B.F γ d),
    RadialMetricAction.IdealIndRenameBindData.elimInProof topInProof (finsuppLapply_4 hγ (B.succCondition.cone.box _ hy _ hy') hd) par]
end WeightedProjectiveModel

omit [Fact p.Prime] in
theorem disjointRight {γ : mixedRenamingGroup} {I J : Finset MixedAlphabetIndex} (hγ : Renaming γ.1 I) (hd : Disjoint J I) {a b : MixedSampleSpace}
    (h : outsidePartition J a b) : outsidePartition J (γ.1 a) (γ.1 b) := funext fun n => by
  by_cases hn : n.1 ∈ I
  · exact congrFun (hγ.2 a b (funext fun m => congrFun h ⟨m.1, Finset.disjoint_right.1 hd m.2⟩)) ⟨n.1, hn⟩
  · exact (congrFun (hγ.1 a) ⟨n.1, hn⟩).trans ((congrFun h n).trans (congrFun (hγ.1 b) ⟨n.1, hn⟩).symm)

variable [W.IsDense] {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {u Φ : W.M.F}
omit h hG in
theorem subfieldInProof_3.topInProof_2 (hΦ : subfieldInProof_3 O u Φ) : IsPolarToInvariants Φ := by
  obtain ⟨Ξ, hyInProof_2, R⟩ := existsSubmoduleZModSubgroupZMod W j 2
  have p₁ := exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) (unfoldFunProp (p := p) η l)
  have p₂ := exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) (IsBoundedWeight.const (p := p) 0)
  have g₀ := generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one
  have isOpenMemTarget : IsAsymptotic Ξ Φ (submoduleZMod_27 D η l j) := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.renamingZIdentity (submoduleMatrix_18 (spanRange_5 p₁).eqv (spanRange_5 p₂).eqv g₀.valuationIdentity_2))).trans hΦ.isOpenMemTarget
  simpa using isOpenMemTarget.topInProof_2 R.topInProof ((evalIffSmul R.topInProof).box _ (R.submoduleZMod_35 D p₁ two_pos) _ (R.submoduleZMod_35 D p₂ one_lt_two))
    (matrixCondition_12 (spanRange_5 p₁) (spanRange_5 p₂) g₀.valuationIdentity_2) R.inv 0

include h hG
theorem eqvSubfieldEq (g : stableGLModPow p j) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : O.T.b.smul g (O.G' a) = O.G' (g.1 a) := by
  rw [O.T.stepEq, subgroupZModEqMatrixZMod, (leSuccSubmoduleZMod h hG).eqv _ _ (submoduleZMod_15 ha), locEqSubmoduleZMod]
theorem subfieldInProof_3.move (hΦ : subfieldInProof_3 O u Φ) (g : stableGLModPow p j) : stableGLToRenaming _ evenEmbedding g • Φ ∈ prodMapInProof G g {0, 1} (hiEndNNReal η l) ∧
    O.embed (stableGLToRenaming _ evenEmbedding g • Φ) = zModSubmoduleZMod O (column g 0) (column g 1) ∧ (matrixZModSubgroupZMod_2 g 0 1).subringInProof_3 (stableGLToRenaming _ evenEmbedding g • Φ) := by
  refine ⟨by simpa using prodMapInProof.move h hG hΦ.isUnitComap g, ?_, by simpa [FamElimInrDepNilData.subringInProof_3, matrixZModSubgroupZMod_2] using hΦ.on⟩
  rw [LiftingModel.embed, ← subgroupZModEqMatrixZMod, ← O.T.stepEq, ← LiftingModel.embed, hΦ.grImpl, zModSubmoduleZMod, zModSubmoduleZMod, ← eqvSubfieldEq h hG g (zModNeZero_2 0),
    ← eqvSubfieldEq h hG g (zModNeZero_2 1), ← O.actEqMove h hG (unfoldFunProp η l) g (zModNeZero_2 0)]
  simp only [Action.smul, FiniteMassSubmoduleSystem.coneIdentity, FiniteMassSubmoduleSystem.coneIdentity_2]

theorem submoduleZModMembership (O : LiftingModel D η l G) (g : stableGLModPow p j) (a : ℕ) : G.up (j + 1) (evenForm (column g a)) ∈ subInProof_15 G g :=
  xMembership_3 ((O.liftInProof_2 h hG).finsuppSingle_2 h hG g a)
theorem finrankIdentityEqSubmoduleZMod (g : stableGLModPow p j) (a b c d : ℕ) : (O.G' (column g a) ⊞₂ O.G' (column g b)) ⊞₂ (O.G' (column g c) ⊞₂ O.G' (column g d)) =
    O.embed ((G.up (j + 1) (evenForm (column g a)) ⊞₂ G.up (j + 1) (evenForm (column g b))) ⊞₂
      (G.up (j + 1) (evenForm (column g c)) ⊞₂ G.up (j + 1) (evenForm (column g d)))) := by
  have mem := submoduleZModMembership h hG O g
  have cone := (isClosedInProof_3 h hG g).1
  rw [LiftingModel.embed, (distIdentity_9 h hG O.T (cone.box _ (mem a) _ (mem b)) (cone.box _ (mem c) _ (mem d))).2.1,
    (distIdentity_9 h hG O.T (mem a) (mem b)).2.1, (distIdentity_9 h hG O.T (mem c) (mem d)).2.1]

theorem addIdentity_83 (i : ℕ) :
    zModSubmoduleZMod O (basisVec 0 + basisVec (2 * i + 2)) (basisVec 1 + basisVec (2 * i + 3)) ⊞₂ zModSubmoduleZMod O (basisVec (2 * i + 2)) (basisVec (2 * i + 3)) =
      zModSubmoduleZMod O (basisVec 0) (basisVec 1) ⊞₂ zModSubmoduleZMod O (basisVec (2 * i + 2)) (basisVec (2 * i + 3)) := by
  have hψ := unfoldFunProp (p := p) η l
  obtain ⟨b₀, b₁, b₂⟩ := finrankIdentityEqSubmoduleSubfield_3 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have comapBoundZeroLeOneLe : ∀ {a b : VectorModPow p j}, reduceModP a ≠ 0 → reduceModP b ≠ 0 → O.Z.SuccCondition (hiEndNNReal η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.succCondition.cone.smul _ _ (succCondition_3 O h hG ha hb)
  have ind := linearIndependentZMod (subgroupZMod_12 p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have algebraicIndependentNeZero : LinearIndependent (ZMod p) ![reduceModP (basisVec 0 : VectorModPow p j), reduceModP (basisVec (2 * i + 2) : VectorModPow p j)] :=
    linearIndependentZMod 1 (by omega)
  have V := finrankIdentityEqSubmoduleZMod (O := O) h hG (subgroupZMod_12 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := finrankIdentityEqSubmoduleZMod (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.matrixGtIndicatorBase h j.le_succ).2.1
  have e := singleIdentity_21 (leSuccSubmoduleZMod h hG) (leSuccSubmoduleZMod h hG) (leSuccSubmoduleZMod h hG).eqv (leSuccSubmoduleZMod h hG).eqv flat flat _ _
    ((generalPositionSubmoduleZMod zero_ne_one).evalEqZero (generalPositionSubmoduleZMod (a := 2 * i + 2) (b := 2 * i + 3) (by omega)) (disjointInProof_3 (by omega))).valuationIdentity_2
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, evenForm, evenForm, formEqSym, formEqSym] at V
  rw [zModSubmoduleZMod, zModSubmoduleZMod, zModSubmoduleZMod, indNeZeroEq hψ (comapBoundZeroLeOneLe (b₀ ▸ zModNeZero _ 0) (b₁ ▸ zModNeZero _ 1))
      (comapBoundZeroLeOneLe (zModNeZero_2 _) (zModNeZero_2 _)) ind (i := 0) (by simp [zModIdentity_4, zModEqFinsupp]) (by simp [zModEqFinsupp]),
    indNeZeroEq hψ (comapBoundZeroLeOneLe (zModNeZero_2 _) (zModNeZero_2 _)) (comapBoundZeroLeOneLe (zModNeZero_2 _) (zModNeZero_2 _)) algebraicIndependentNeZero (i := 0)
      (by simp [zModEqFinsupp]) (by simp [zModEqFinsupp]), zModIdentity_4, O.Z.addIdentity_9 hψ algebraicIndependentNeZero, ← boxIdentity, ← boxIdentity, V]
  exact congrArg₂ (fun x y => hiEndNNReal η l • x ⊞₂ y) ((congrArg O.embed e).trans V'.symm) rfl

theorem subfieldInProof_3.flat (hΦ : subfieldInProof_3 O u Φ) (i : ℕ) : stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j i * subgroupZMod_13 p j i) • Φ ⊞₂ stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j i) • Φ =
    Φ ⊞₂ stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := finrankIdentityEqSubmoduleSubfield (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := finrankIdentityEqSubmoduleSubfield_3 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := finrankIdentityEqSubmoduleSubfield_2 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : column (subgroupZMod_7 p j i * subgroupZMod_13 p j i) 0 = basisVec 0 + basisVec (2 * i + 2) := by rw [finrankIdentityIdentity, c₀, ← a₀]
  have e₁ : column (subgroupZMod_7 p j i * subgroupZMod_13 p j i) 1 = basisVec 1 + basisVec (2 * i + 3) := by rw [finrankIdentityIdentity, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (subgroupZMod_7 p j i * subgroupZMod_13 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (subgroupZMod_13 p j i)
  have disjointSpan : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := prodMapInProof.aevalIdentity_2 h hG (coePairImagePairEq (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := prodMapInProof.aevalIdentity_2 h hG (coePairImagePairEq (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have hMaxEqLeTrans := prodMapInProof.aevalIdentity_2 h hG (coePairImagePairEq (g' := 1) c₀ c₁) m₂
  have sp : submoduleAddSubmonoid (subgroupZMod_12 p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) = submoduleAddSubmonoid 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => aevalIdentityIffValuationBound (1 : stableGLModPow p j) hl
    have canonicalHeights_5 := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => aevalIdentityIffValuationBound (subgroupZMod_12 p j i) hl
    refine rangeEqAeval ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one canonicalHeights_5 ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at canonicalHeights_5
      exact ⟨⟨(Submodule.add_mem_iff_left _ canonicalHeights_5.2.1).1 canonicalHeights_5.1.1,
        (Submodule.add_mem_iff_left _ canonicalHeights_5.2.2).1 canonicalHeights_5.1.2⟩, canonicalHeights_5.2⟩
  rw [← dist_eq_zero, ← (distIdentity_9 h hG O.T (prodMapInProof.uMembership (prodMapInProof.aevalIdentity_2 h hG sp (prodMapInProof.box h hG disjointSpan m₃ m₄)))
      (prodMapInProof.uMembership (prodMapInProof.box h hG disjointSpan hΦ.isUnitComap hMaxEqLeTrans))).1, (distIdentity_9 h hG O.T (prodMapInProof.uMembership m₃) (prodMapInProof.uMembership m₄)).2.1,
    (distIdentity_9 h hG O.T (prodMapInProof.uMembership hΦ.isUnitComap) (prodMapInProof.uMembership hMaxEqLeTrans)).2.1, dist_eq_zero]
  change O.embed _ ⊞₂ O.embed _ = O.embed _ ⊞₂ O.embed _
  rw [g₁, g₂, hΦ.grImpl, e₀, e₁, c₀, c₁, addIdentity_83 h hG]

theorem subfieldInProof_3.aevalEqU (hΦ : subfieldInProof_3 O u Φ) : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, signIdentity⟩ := atTopIdentity (p := p) (j := j) I
  replace signIdentity := signIdentity i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := finrankIdentityEqSubmoduleSubfield (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := finrankIdentityEqSubmoduleSubfield_2 (p := p) (j := j) i
  have minSqrt := generalPositionSubmoduleZMod (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : MixedSampleSpace → Γ}, moveVar γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.zIdentity_2 hI signIdentity.symm minSqrt.mvPolynomialEqZero)
  have evalEqFderiv := subgroupPowBoundEq (g := subgroupZMod_13 p j i) (by omega) c₂ c₃ c₄
  have cov' := subgroupPowBoundEq (g := subgroupZMod_7 p j i * subgroupZMod_13 p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [finrankIdentityIdentity, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [finrankIdentityIdentity, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [finrankIdentityIdentity, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := submoduleZModFinrankIdentity_5 (subgroupZMod_13 p j i) zero_ne_one
  have is' := submoduleZModFinrankIdentity_5 (subgroupZMod_7 p j i * subgroupZMod_13 p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [finrankIdentityIdentity, finrankIdentityIdentity, c₀, c₁, ← column, ← column, a₀, a₁, evenForm, evenForm, formEqSym, formEqSym] at is'
  have on : RenamingDisjointCondition (flatInProof p j (2 * i + 2) (2 * i + 3)) (stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j i) • Φ) :=
    subringIff.1 ((FamElimInrDepNilData.subringIff_2 (is.symm.trans minSqrt.is) evalEqFderiv _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j i * subgroupZMod_13 p j i) • Φ = stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j i * subgroupZMod_13 p j i) • Φ :=
    yIdentity_8 (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ disjointRight hI signIdentity (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [isometrySmulLipschitzWithEq] at e
  rw [fixed, on γ I hI signIdentity, hΦ.flat h hG i] at e
  have off := hΦ.on.existsMvPolynomialAeval (W := W) (disjointInProof_3 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (distIdentity_21 (hΦ.topInProof_2.g _) (subringIff.2 on) (iffInvOneOneSmul.2 (off.g hI signIdentity)) (iffInvOneOneSmul.2 off)).1,
    boxMidIdentityEq, ← e, boxMidIdentityEq, dist_self]

end ArithmeticProofFramework.ResidueGeometry.LevelLift
