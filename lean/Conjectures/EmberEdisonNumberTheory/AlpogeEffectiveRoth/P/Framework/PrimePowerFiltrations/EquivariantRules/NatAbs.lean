module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixEqMul

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} [Fintype ι]

section Normal
variable {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem measureEqAdd_3 (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariateGaussianTail p q r a b) :
    L2Filtration.jointRankMeasure x y = γ₂.map fun z => (p * z.1, q * z.1 + r * z.2) :=
  L2Filtration.measureIdentity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl

private theorem matrixEqMul_88 (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariateGaussianTail p q r a b) : conePairing x y = p * q := by
  have l2Impl : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := l2Impl.integrable one_le_two
  have sq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + r * z.2) = p * q * (z.1 ^ 2 * 1) + p * r * (z.1 * z.2) :=
    fun z => by ring
  rw [L2Filtration.lowIdentity, measureEqAdd_3 h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((l2Impl.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t), sq]
  simp

theorem stepIdentity_79 (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariateGaussianTail p q r a b) (h0 : conePairing x y = 0)
    (a b : ℝ) : val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  have hx : val (x.step a) = γ₂.real {z | a ≤ p * z.1} := by
    rw [← L2Filtration.measureEqStep_2 x y, measureEqAdd_3 h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy : val (y.step b) = γ₂.real {z | b ≤ q * z.1 + r * z.2} := by
    rw [← L2Filtration.measureEqStep_3 x y, measureEqAdd_3 h,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy, bivariateGaussianTail]
  rcases mul_eq_zero.1 ((matrixEqMul_88 h).symm.trans h0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [ha]
  · have e₁ : {z : ℝ × ℝ | a ≤ p * z.1 ∧ b ≤ 0 * z.1 + r * z.2} = {t | a ≤ p * t} ×ˢ {t | b ≤ r * t} := by
      ext; simp
    have e₂ : {z : ℝ × ℝ | a ≤ p * z.1} = {t | a ≤ p * t} ×ˢ Set.univ := by ext; simp
    have e₃ : {z : ℝ × ℝ | b ≤ 0 * z.1 + r * z.2} = Set.univ ×ˢ {t | b ≤ r * t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
end Normal

theorem stepIdentity_84 {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') (a b : ℝ) :
    rank ((W.F x).step a ⊓ (W.F x').step b) = rank ((W.F x).step a) * rank ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact stepIdentity_79 hn (W.matrixEqZero_14 h h' hd) a b

theorem pairwiseGtDisjoint_3 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) :
    ∃ (g : ℕ → mixedRenamingGroup) (J : ℕ → Finset MixedAlphabetIndex), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).IsFiltrationOn (J i) := by
  choose g _ _ hg using fun c => moveIdentity_5 c I
  refine ⟨g, fun c => I.image (MixedAlphabetIndex.supIdentity c), fun i j hij => Finset.disjoint_left.2 fun n hi hj => ?_,
    fun c => hg c x h ▸ h.mvPolynomialIffAeval_2 c⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hj
  exact hij (MixedAlphabetIndex.supIdentityIff e).1.symm

theorem disjointRange {J : ℕ → Finset MixedAlphabetIndex} (h : Pairwise fun i j => Disjoint (J i) (J j)) (N : ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne

theorem matrixCondition_32 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : IsPolarToInvariants (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, hJImpl, on⟩ := pairwiseGtDisjoint_3 hI
  have e : ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => W.moveIdentity (g i) ⟨I, hI⟩
  have sum : ∀ N, ∃ y : PartitionPath MixedAlphabetIndex, y.IsFiltrationOn ((Finset.range N).biUnion J) ∧
      succBoxMem (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero => exact ⟨.zero, PartitionPath.aevalIff_6, W.valueEqZero_25.symm⟩
    | succ N ih =>
      obtain ⟨y, hy, eyImpl⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (on N) (disjointRange hJImpl N)
      · rw [succBoxMem, eyImpl, e, W.add _ _ _ _ hy (on N) (disjointRange hJImpl N)]
  refine rNonposRoot g fun N => ?_
  obtain ⟨y, hy, eyImpl⟩ := sum N
  rw [eyImpl, e, W.matrixEqZero_14 hy (on N) (disjointRange hJImpl N)]

theorem matrixEqZero_87 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) {y : W.M.F} (hy : StepIntegrableCondition W I y) :
    conePairing (W.F x) y = 0 := by
  refine matrixEqZero_31 (matrixCondition_32 ⟨I, h⟩) (moveIdentity_13 h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [matrixEqMul_18 (stepIdentity_84 h' h hd.symm b), (W.normIdentity ⟨I, h⟩).1, mul_zero]

def natAbsInProof_14 (U : W.M.Sub Unit) : W.M.F := (L2Filtration.ofLatticeElement U).shift (-rank U)

theorem natAbsIdentity_24 (g : mixedRenamingGroup) (U : W.M.Sub Unit) : g • natAbsInProof_14 U = natAbsInProof_14 ((W.act.hom g).app Unit U) := by
  rw [natAbsInProof_14, natAbsInProof_14, W.rank_act, W.arithmeticActionLeftMulMatrix, W.natAbsIdentity_3]
  exact congrArg (L2Filtration.shift · _)
    (L2Filtration.stepIdentityApplyIteEq _ (W.rank_act g Unit) ((W.act.hom g).app Unit).map_top' U)

theorem natAbsIdentity_29 (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    stepSub (natAbsInProof_14 U) S = rank (M := W.M) (S ⊓ U.pow ι) - rank S * rank U := by
  rw [natAbsInProof_14, natAbsIdentity_19]; ring

theorem matrixIdentity_691 (U : W.M.Sub Unit) (y : W.M.F) : conePairing (natAbsInProof_14 U) y = conePairing (L2Filtration.ofLatticeElement U) y - rank U * y.firstMoment := by
  rw [natAbsInProof_14, L2Filtration.matrixIdentity_33]; ring

theorem matrixEqZero_119 {U V : W.M.Sub Unit} (h : rank (U ⊓ V) = rank U * rank V) : conePairing (natAbsInProof_14 U) (natAbsInProof_14 V) = 0 := by
  have m : totalRank (W.M.Sub Unit) = 1 := W.mass
  rw [matrixIdentity_691, natAbsInProof_14, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentity_29, L2Filtration.natAbsEqAdd, L2Filtration.matrixIdentityEq, L2Filtration.matrixIdentityEq, m]
  simp only [subCardEq, h]
  ring

theorem natAbsStep {I : Finset MixedAlphabetIndex} {y : W.M.F} (h : RenamingDisjointCondition I y) (a : ℝ) : RenamingDisjointCondition I (natAbsInProof_14 (y.step a)) :=
  fun g J hg hd => by rw [natAbsIdentity_24, ← W.stepEqAct, ← W.arithmeticActionLeftMulMatrix, h g J hg hd]

theorem matrixIdentity_660 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (a : ℝ) {y z : W.M.F}
    (hy : StepIntegrableCondition W I y) (hz : StepIntegrableCondition W I z) :
    conePairing (natAbsInProof_14 ((W.F x).step a)) (y ⊞₂ z) = conePairing (natAbsInProof_14 ((W.F x).step a)) y + conePairing (natAbsInProof_14 ((W.F x).step a)) z := by
  have add : conePairing (W.F x) (y ⊞₂ z) = conePairing (W.F x) y + conePairing (W.F x) z := by
    rw [matrixEqZero_87 h hy, matrixEqZero_87 h hz, matrixEqZero_87 h ((isClosedInProof_5 I).1.box y hy z hz), add_zero]
  simp only [matrixIdentity_691, L2Filtration.matrixIdentity_373 add, L2Filtration.addIdentity]
  ring

variable [W.IsDense]

theorem matrixConditionNatAbs {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) (a : ℝ) : IsPolarToInvariants (natAbsInProof_14 ((W.F x).step a)) := by
  obtain ⟨g, J, hJImpl, on⟩ := pairwiseGtDisjoint_3 h
  have e : ∀ i, g i • natAbsInProof_14 ((W.F x).step a) = natAbsInProof_14 ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [natAbsIdentity_24, W.act_step_eq_step_move _ _ _ ⟨I, h⟩]
  refine rNonposRoot g fun N => ?_
  simp only [e]
  have off : ∀ i < N, StepIntegrableCondition W (J N) (natAbsInProof_14 ((W.F (x.move (g i).1)).step a)) := fun i hi =>
    (natAbsStep (moveIdentity_13 (on i)) a).existsMvPolynomialAeval (hJImpl hi.ne')
  have part : ∀ n ≤ N, conePairing (natAbsInProof_14 ((W.F (x.move (g N).1)).step a))
      (succBoxMem (fun i => natAbsInProof_14 ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact matrixEqZero _
    | succ n ih =>
      rw [succBoxMem, matrixIdentity_660 (on N) a ((isClosedInProof_5 _).1.succBoxMem fun i hi => off i (by omega)) (off n hn),
        ih (by omega), matrixEqZero_119 (stepIdentity_84 (on N) (on n) (hJImpl (by omega)) a a), add_zero]
  rw [matrixIdentity, part N le_rfl]

theorem stepWord {I : Finset MixedAlphabetIndex} {U : W.M.Sub Unit} (hU : U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I)
    {S : W.M.Sub ι} (hS : StepIntegrableCondition_2 W I S) : rank (M := W.M) (S ⊓ U.pow ι) = rank S * rank U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  set U := (W.F x).step a with hU
  have word : ∀ T : W.M.Sub ι, SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι T → rank (M := W.M) (T ⊓ U.pow ι) = rank T * rank U := by
    intro T hT
    rw [← sub_eq_zero, ← natAbsIdentity_29]
    refine valueEqZero_304 (matrixConditionNatAbs h a) (natAbsStep (moveIdentity_13 h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← matrixIdentity_250, natAbsIdentity_29, SubmoduleSystem.Sub.nIdentity, stepIdentity_84 h' h hd.symm, sub_self]
  have le : rank U ≤ 1 := (powLePowLeftSuccLeSuccLe le_top).trans_eq W.mass
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, isOpenMemTarget⟩ := hS (ε / 2) (half_pos hε)
  have h₁ := RealValuedLattice.subBound_30 (L := W.M.Sub ι) (U.pow ι) S T
  have h₂ := RealValuedLattice.subBound_33 S T
  simp only [subCardEq, inf_comm (U.pow ι), word T hT] at h₁ h₂
  have h₃ : |rank T * rank U - rank S * rank U| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (valueNonneg_5 U)]
    nlinarith [abs_nonneg (rank S - rank T)]
  linarith [abs_sub_le (rank (M := W.M) (S ⊓ U.pow ι)) (rank T * rank U) (rank S * rank U)]

theorem matrixEqZero_36 {I : Finset MixedAlphabetIndex} {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) (hy : StepIntegrableCondition W I y) :
    conePairing x y = 0 := by
  refine matrixEqZero_31 hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [matrixEqMul_18 fun a => ?_, valueEqZero_92 hN, mul_zero]
  have := stepWord hU (hx.existsMvPolynomialAeval hd.symm a)
  rwa [SubmoduleSystem.Sub.nIdentity, inf_comm, mul_comm] at this

end ArithmeticProofFramework.ResidueGeometry
