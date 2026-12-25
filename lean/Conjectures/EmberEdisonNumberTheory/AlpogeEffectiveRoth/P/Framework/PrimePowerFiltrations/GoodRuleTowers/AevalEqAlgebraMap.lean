module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ConeEqv2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.EqvConeTheory
open RadialMetricAction IsCompleteCAT0 ResidueGeometry ResidueGeometry.LevelLift
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l η' l' : ℝ} {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j}
variable {primeInProof_36 primeInProof_37 : ℝ → ℝ≥0} {S : Set ℝ}

theorem aevalIdentityIdentity_17 (hb : PrimeIcoLinearIndependentIndicator p η' l' primeInProof_36 primeInProof_37) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (hA : window η' l' ⊆ S) (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    liftDigitWeight η l j (aevalIdentity_8 p l') (S.indicator primeInProof_36) i μ - aevalIdentity_4 η' l' = liftDigitWeight η l j (hiEndNNReal η' l') (windowTent η' l') i μ ∧
      liftDigitWeight η l j (aevalIdentity_8 p l') (S.indicator primeInProof_37) i μ - aevalIdentity_4 η' l' = liftDigitWeight η l j (hiEndNNReal η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : S.indicator primeInProof_36 μ - aevalIdentity_4 η' l' = windowTent η' l' μ := by
    by_cases hS : μ ∈ S
    · rwa [Set.indicator_of_mem hS]
    · have z : windowTent η' l' μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hS (hA ((h'.memLowLe μ).2.1 e)))
      simp [hS, z]
  have minus : S.indicator primeInProof_37 μ - aevalIdentity_4 η' l' = 0 := by
    by_cases hS : μ ∈ S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [vojtaConjectureEqArithmetic h']
  by_cases hw : μ ∈ window η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [liftDigitWeight, windowIndicator, ite_apply, hw, lt, lt.ne]
    · simp [liftDigitWeight, windowIndicator, ite_apply, hw, plus, minus]
    · simp [liftDigitWeight, windowIndicator, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [liftDigitWeight, windowIndicator, ite_apply, hw, i₀, plus, minus]

variable [W.IsDense]
variable (D) in
theorem indicatorIdentity_11 (hb : PrimeIcoLinearIndependentIndicator p η' l' primeInProof_36 primeInProof_37) (h : ResidueGeometry.IsAdmissibleWindow p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables X Y)) :
    c • onePointZMod_13 D η l j X Y ⊞₂ indicatorIdentityZMod D η l j (S.indicator fun _ => l'.toNNReal) (onePointZMod_5 p) X Y (6 : ZMod p) =
      liftDigitFiltration D η l j c (S.indicator primeInProof_36) (natDegreeNeEval_2 1 6 X Y) ⊞₂ liftDigitFiltration D η l j c (S.indicator primeInProof_37) (natDegreeNeEval_2 1 2 X Y) := by
  have hw : MeasurableSet (window η l) := measurableSet_Ioo
  have powMemMem := zModInjectiveIffBijective one_ne_zero 6 hE
  have e : natDegreeNeEval_2 (-4) 1 Y (natDegreeNeEval_2 1 6 X Y) = natDegreeNeEval_2 1 2 X Y := funext fun ω => by
    simp only [natDegreeNeEval_2, Equiv.apply_symm_apply]
    congr 1
    module
  have hNegNeZeroIdentity := zModInjectiveIffBijective (neg_ne_zero.2 (zModNeZero_6 h)) 1 (submoduleHA powMemMem)
  rw [e] at hNegNeZeroIdentity
  have hComapEqHB := submoduleHA hNegNeZeroIdentity
  obtain ⟨u, u', -⟩ := indepIff.1 hComapEqHB
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
  have hω : ∀ i, IsBoundedWeight p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [indicatorBase_2 η l, IsBoundedWeight.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, IsBoundedWeight p a → ∀ i, IsBoundedWeight p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, IsBoundedWeight.const 0]
  have coneAckMembershipNe : ∀ a : ℝ → ℝ≥0, liftDigitWeight η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - windowIndicator η l) else 0) + fun i => if i = j then a * windowIndicator η l else 0) := fun a => by
    funext i
    rw [liftDigitWeight, add_assoc]
    simp [ω]
  have V : onePointZMod_13 D η l j X Y = digitFiltration D (j + 1) ω (natDegreeNeEval_2 1 6 X Y) ⊞₂ digitFiltration D (j + 1) ω (natDegreeNeEval_2 1 2 X Y) := by
    rw [onePointZMod_13, windowDigitFiltration, spanRangeIdentity_5 j.le_succ (fun _ => indicatorBase_2 η l) (indepIff.1 hE).1,
      spanRangeIdentity_5 j.le_succ (fun _ => indicatorBase_2 η l) (indepIff.1 hE).2.1,
      ← spanIdentityMemRangeEq_2 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, boxMidIdentityEq, boxMidIdentityEq (digitFiltration D _ ω (natDegreeNeEval_2 1 6 X Y)),
      ← e, spanIdentityMemRangeEq_2 D hω hω (fun _ _ _ => le_rfl) (submoduleHA powMemMem) (neg_ne_zero.2 (zModNeZero_6 h)) 1]
  have p₁ := hb.hp.indicatorInProof (hS.diff hw)
  have p₂ := hb.hm.indicatorInProof (hS.diff hw)
  have p₃ := hb.hp.indicatorInProof (hS.inter hw)
  have p₄ := hb.hm.indicatorInProof (hS.inter hw)
  have hc : ∀ i, IsBoundedWeight p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (γ i)) → (∀ i, IsBoundedWeight p (δ i)) → ∀ i, IsBoundedWeight p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [liftDigitFiltration, liftDigitFiltration, coneAckMembershipNe, coneAckMembershipNe]
  simp only [indicatorIdentity_5]
  rw [(addEqMatrix D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) hComapEqHB).1,
    (addEqMatrix D (one p₁) (one p₂) (one p₃) (one p₄) hComapEqHB).1,
    (spanRangeIdentity hω hω c u).2.1, (spanRangeIdentity hω hω c u').2.1, ← boxIdentity, ← V,
    indicatorIdentityIdentity_2 D j.succ_pos _ u, indicatorIdentityIdentity_2 D j.succ_pos _ u', indicatorIdentityIdentity_2 D j.lt_succ_self _ u,
    indicatorIdentityIdentity_2 D j.lt_succ_self _ u', indicatorIdentityZMod, (indicatorIdentity_5 _ _).1, (indicatorIdentity_5 _ _).2,
    hb.indicatorIdentity D (hS.diff hw) (zMod_17 hE j.succ_pos), hb.indicatorIdentity D (hS.inter hw) (zMod_17 hE j.lt_succ_self),
    zModIdentity_14 _ _ _ _ j.succ_pos, zModIdentity_14 _ _ _ _ j.succ_pos, zModIdentity_14 _ _ _ _ j.lt_succ_self, zModIdentity_14 _ _ _ _ j.lt_succ_self]
  rfl

variable {O : LiftingModel D η l G} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG
theorem aevalEqAlgebraMap (hb : PrimeIcoLinearIndependentIndicator p η' l' primeInProof_36 primeInProof_37) (hS : MeasurableSet S) {x : PrimePowerFiltrationRule W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : stableGLModPow p j} (hg : Base g) :
    MvPolynomialPolynomialConstBallData O (aevalIdentity_8 p l') (S.indicator primeInProof_36) (S.indicator primeInProof_37) (fibZMod p (onePointZMod_5 p)
      (lab x (fun E => l'.toNNReal • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1))) (6 : ZMod p)) := by
  have hE := submoduleZModFinrankIdentity g zero_ne_one
  have ny := eqvSmulGt (O.liftInProof_2 h hG).isCenteredEquivariant l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), IsFixedByStabilizer (pairVariables (evenForm (column g 0)) (evenForm (column g 1)))
      (lab x (fun E => l'.toNNReal • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1)) v) := fun v =>
    (submoduleMatrix_18 hx.isCenteredEquivariant.eqv ny.eqv (zModInfty hE v).1).mono (zModInfty hE v).2.1
  refine ⟨((submoduleMatrix_36 _).fib _ _ _ fun v _ => fix v).mono hg.rootSharpMordellConjecture, finsuppSingle_5 h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := AtTopMatrixCondition.ringHomBound h hG (onePointZMod_5 p) (fun v _ => (hx.finsuppEqZMod h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [finsuppSingleEqFinsupp zero_ne_one, aevalIdentity_8, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.labEqCard h hG, hb.aevalEqAlgebraMap _ _ _ _ (linearIndependentZMod g zero_ne_one) S hS, hg.zModEqFinsupp_4, hg.zModEqFinsupp_2,
      finrankIdentityIdentity_2 O h hG g zero_ne_one, leSuccSubgroupZModEq h hG g 1 _ _ hg.sp, ← finrankIdentityIdentity_2 O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.spanUnivGeMatrixCondition h hG hE (onePointZMod_5 p) (cardIdentity_4 h).ge (zModNotMem h)).1
    have n₂ := isUnitEqDomain D (by linarith [h.seven_le]) hE (isUnitMatrixZMod h)
      (exactsConst (η := η) (l := l) (j := j) (ϱ := aevalIdentity_8 p l') (hb.hp.indicatorInProof hS))
      (exactsConst (η := η) (l := l) (j := j) (ϱ := aevalIdentity_8 p l') (hb.hm.indicatorInProof hS))
    have e := (spanUnivIdentity (W := W) (finTwoArrowEquivFinCasesGt_2 hE) _ (isUnitMatrixZMod h)).1
    rw [spanUniv_4, spanUniv_4, spanIdentity_6, spanIdentity_6, hg.lEqZero, hg.singleIdentity_11] at e
    rw [indicatorIdentity_11 D hb h hS _ hE, spanUniv_4, spanIdentity_6] at n₁
    rw [hg.lEqZero, hg.singleIdentity_11] at n₂
    simp only [matrixZMod_13, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zModEqOne_2, zModEqC] at n₂
    rw [matrixSubmoduleZMod_2, e]
    exact valuationStrictBound_3 n₁ (leAntisymmTransEq_3 n₂)
  · obtain ⟨-, powMemMem, iA⟩ := indepIff.1 (submoduleZMod_19 (p := p) (j := j))
    have i := iA.mono hg.rootSharpMordellConjecture fun _ _ e => e
    have u₃ := indepIff.2 ⟨hE, powMemMem, i⟩
    obtain ⟨eqvInProof_51, -, iX⟩ := indepIff.1 (u₃.comp (uniqueApplySymmApply (Equiv.prodAssoc _ _ _)) :
      IsUniformLocal (pairVariables (evenForm (column g 0)) (pairVariables (evenForm (column g 1)) (submoduleZMod_6 p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := locIdentity_5 eqvInProof_51 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, evenForm (column g 0) (τ.1.symm ω) = evenForm (column g 0) ω + submoduleZMod_6 p j 2 ω := congrFun t₁
    have algebraMapTrace : ∀ ω, evenForm (column g 1) (τ.1.symm ω) = evenForm (column g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have tA : moveVar τ (submoduleZMod_6 p j 2) = submoduleZMod_6 p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, tA, ?_⟩
    · rw [hg.submoduleZModIdentity_4]; funext ω; simp only [Function.comp_apply, tX, algebraMapTrace]; ring
    · rw [hg.submoduleZModIdentity_5]; funext ω; simp only [Function.comp_apply, tX, algebraMapTrace]; ring
    rw [boxMidIdentityEq, aevalIdentity_8, ← cardIdentity_24 powMemMem i.symm _ _ fun v _ => fix v]
    refine (submoduleSubmoduleMatrixMem {τ}).fib _ _ _ (fun v hvImpl _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hvImpl
    obtain ⟨affineInProof, fL, -⟩ := zModInfty hE (s : OnePoint (ZMod p))
    obtain ⟨hIndepIff_7, hIndepIff_10, -⟩ := indepIff.1 affineInProof
    have hEvalEqBy : moveVar τ (onePointZMod (evenForm (column g 0)) (evenForm (column g 1)) (s : OnePoint (ZMod p))) =
        fun ω => onePointZMod (evenForm (column g 0)) (evenForm (column g 1)) (s : OnePoint (ZMod p)) ω + submoduleZMod_6 p j 2 ω := by
      funext ω; simp only [onePointZMod, Function.comp_apply, tX, algebraMapTrace]; ring
    rw [e, Function.Embedding.coeFn_mk, lab, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, hx.isCenteredEquivariant.eqv τ _ hIndepIff_7, ny.eqv τ _ hIndepIff_10, smul_comm, locIdentity τ powMemMem.1,
      tA, hEvalEqBy, show moveVar τ (onePointZMod_2 (evenForm (column g 0)) (evenForm (column g 1)) (s : OnePoint (ZMod p))) = _ from funext algebraMapTrace,
      boxMidIdentityEq (x _), boxMidIdentityEq (x _)]
    exact addIdentity_36 hx.isCenteredEquivariant.eqv hx.le (indepIff.2 ⟨affineInProof, powMemMem, i.mono fL fun _ _ e => e⟩) (ny.isCentered _ hIndepIff_10)
      (ny.eqv.aevalEqU hIndepIff_10)

end ArithmeticProofFramework.PrimePowerModules.EqvConeTheory
