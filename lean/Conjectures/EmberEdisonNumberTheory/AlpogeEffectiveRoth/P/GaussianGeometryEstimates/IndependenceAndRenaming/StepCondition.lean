module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.SupIdentityBoxEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MulLeLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.Ultralimits.InfLeSupIsModularLatticeTheory
open RadialMetricAction

section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}

private theorem iocBound_15 (hY : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Y) (hZImpl : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumberFieldFinrankCondition_10.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => hZImpl.anti h) fun h => hZImpl.anti h
  have main := NumberFieldFinrankCondition_10.iocBound hY hZImpl (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]

private theorem iocIdentity_20 (hY : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Y) (hZImpl : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumberFieldFinrankCondition_10.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (iocBound_15 hY hZImpl h0 hc χ h₀)
  have neg := iocBound_15 hY hZImpl h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order

section OnePointZModCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y y' : M.F} {ρ ρ' : ℕ}

private theorem iocIdentity_21 (h : BinaryForms.IsIntegerStepWithin y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring

theorem iocIdentity_11 (h : BinaryForms.IsIntegerStepWithin y ρ) (h' : BinaryForms.IsIntegerStepWithin y' ρ') (hc : StepCondition_4 y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := supportMonomialIff.2 (h.mono (Nat.le_add_right ρ ρ'))
  have hMeasurableIdentity := supportMonomialIff.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.stepEqTop_3 one_pos floor.le
  obtain ⟨hZImpl, top'⟩ := hMeasurableIdentity.stepEqTop_3 one_pos floor.le
  have merge := iocIdentity_20 hY hZImpl (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.stepEqIcc one_pos hMeasurableIdentity i
  simp only [floor] at conv
  simp only [NumberFieldFinrankCondition_10.conv, ← conv] at merge
  have wide := iocIdentity_21 h φ ρ'
  have hIocIdentityIdentity_4 := iocIdentity_21 h' φ ρ
  have hIocIdentityIdentity_3 := iocIdentity_21 (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at hIocIdentityIdentity_4
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at hIocIdentityIdentity_3
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, hIocIdentityIdentity_4, hIocIdentityIdentity_3] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith

theorem ceilNonposCastOne (U : M.Sub Unit) : BinaryForms.IsIntegerStepWithin (L2Filtration.ofLatticeElement U : M.F) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop U (by simp), L2Filtration.stepEqBot_3 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [L2Filtration.stepEqBot_2, low, high]
end OnePointZModCondition

section BoundCondition
variable {L : Type*} [CompleteRankLattice L] {y y' w w' : L2Filtration L}

def StepCondition_5 (w y : L2Filtration L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b

theorem StepCondition_5.stepCondition_7 (h : StepCondition_5 w y) (h' : StepCondition_5 w' y') (hc : StepCondition_4 y y') : StepCondition_4 w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'

theorem StepCondition_5.natAbsInProof (h : StepCondition_5 w y) (c : ℝ) : StepCondition_5 (w.shift c) y := fun a => h (a - c)

theorem stepCondition_21 (y : L2Filtration L) (a : ℝ≥0) : StepCondition_5 (y.truncate a) y := fun b => by
  rw [L2Filtration.stepIdentity]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]

theorem stepCondition_11 (y : L2Filtration L) (t : ℝ≥0) : StepCondition_5 (t • y) y := fun b => by
  rw [L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.zModEqCone, L2Filtration.constEqBot]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]

theorem stepCondition_14 {U U' : L} (h : U' ≤ U) : StepCondition_4 (L2Filtration.ofLatticeElement U) (L2Filtration.ofLatticeElement U') := fun a b => by
  rw [L2Filtration.stepEqBot_2, L2Filtration.stepEqBot_2]
  split_ifs <;> simp [h]
end BoundCondition

section HyperbolicUniformPointsCondition
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y y' : A.M.F} {ρ ρ' : ℕ}

private theorem iocIdentity_5 (xEqZero : A.IsFiniteStepGenerated y) (h : BinaryForms.IsIntegerStepWithin y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.trivIdentity, d.trivEqDeg] using d.iocIdentity_2 (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv A) xEqZero h

theorem addBound_47 (xEqZero : A.IsFiniteStepGenerated y) (closeInProof : A.IsFiniteStepGenerated y') (h : BinaryForms.IsIntegerStepWithin y ρ) (h' : BinaryForms.IsIntegerStepWithin y' ρ') (hc : StepCondition_4 y y') :
    d.D (y ⊞₂ y') = d.D y + d.D y' := by
  rw [iocIdentity_5 d (xEqZero.box closeInProof) (h.box h'), iocIdentity_5 d xEqZero h, iocIdentity_5 d closeInProof h', iocIdentity_11 h h' hc, neg_add]

theorem logBoundIdentity_4 (h : BinaryForms.IsIntegerStepWithin y ρ) (h' : BinaryForms.IsIntegerStepWithin y' ρ') (hc : StepCondition_4 y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.logBound_16 (y ⊞₂ y') z (ρ + ρ') r t = d.logBound_16 y z ρ r t + d.logBound_16 y' z ρ' r t :=
  iocIdentity_11 h h' hc fun U =>
    d.supportGtLog (ArithmeticGaussianGeometry.subInProof_37 z r) (matrixInProof_110 t r) U - FiniteMassSubmoduleSystem.rank U * (z.firstMoment * Real.log |(t : ℝ)|)

theorem scalarColumnImageIdentity_10 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.scalarColumnImage ℓ (L2Filtration.ofLatticeElement U) (L2Filtration.ofLatticeElement U') = A.localJoinDefect ℓ U U' := by
  have m := supportMonomialIff.2 (ceilNonposCastOne U)
  have m' := supportMonomialIff.2 (ceilNonposCastOne U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have hIccIdentity_5 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [ArithmeticGaussianGeometry.scalarColumnImageEqIoc ℓ one_pos m m']
  simp only [m.stepEqIcc one_pos m', div_one, Nat.floor_natCast, levels, hIccIdentity_5]
  norm_num [L2Filtration.stepEqBot_2, ArithmeticGaussianGeometry.subEqBot, ArithmeticGaussianGeometry.localJoinDefect]
  rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, (A.pl ℓ).T.rel_eq_zero_of_le (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, sup_comm U', sup_comm (A.realize ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]

theorem primesLogEqDeg {U U' : A.M.Sub Unit} (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') (t : ℝ≥0) (c c' : ℝ) :
    d.primesLog ((t • L2Filtration.ofLatticeElement U).shift c) ((t • L2Filtration.ofLatticeElement U').shift c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U') := by
  have box : (t • L2Filtration.ofLatticeElement U).shift c ⊞₂ (t • L2Filtration.ofLatticeElement U').shift c' =
      (t • (L2Filtration.ofLatticeElement (U ⊔ U') ⊞₂ L2Filtration.ofLatticeElement (U ⊓ U'))).shift (c' + c) := by
    rw [L2Filtration.natAbsIdentity_2, boxMidIdentityEq, L2Filtration.natAbsIdentity_2, boxMidIdentityEq, L2Filtration.natAbsIdentity, ← boxIdentity, L2Filtration.iInfMonoEq]
  have chain := addBound_47 d (ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop (h.sup h')) (ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop (h.inf h')) (ceilNonposCastOne _) (ceilNonposCastOne _)
    (stepCondition_14 inf_le_sup)
  simp only [ArakelovDegree.primesLog, box, d.natAbsEqMul_2, chain, d.degIdentity, ArithmeticGaussianGeometry.scalarColumnImageIdentity_6, ArithmeticGaussianGeometry.scalarColumnImageIdentity_5, scalarColumnImageIdentity_10,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring

theorem distBound_29 (xEqZero : A.IsFiniteStepGenerated y) (hy : BinaryForms.IsIntegerStepWithin y ρ) (a : ℝ≥0) : ∃ w, A.IsFiniteStepGenerated w ∧ d.D w ≤ d.D y ∧
    dist w (y.truncate a).shiftByNegFirstMoment ≤ 2 ∧ BinaryForms.IsIntegerStepWithin w (2 * ⌈(a : ℝ)⌉₊) ∧ StepCondition_5 w y := by
  have hm := TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.truncate n).firstMoment
  have mean : |m| ≤ n := TransIsBigOCeilLtAddOneTheory.subZeroLattice hm (L2Filtration.lowIteEqLeft y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.truncate n).shift (⌈-m⌉ : ℤ), (xEqZero.inlConditionLeDist n).natAbsInProof _, (TransIsBigOCeilLtAddOneTheory.natAbsIdentity_5 d _ _).trans_le (d.negLeNegIntegralMonoLe xEqZero n),
    ?_, ((TransIsBigOCeilLtAddOneTheory.lowCeilLe hy n).natAbsInProof _).mono (by omega), (stepCondition_21 y n).natAbsInProof _⟩
  have shift : dist ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).shiftByNegFirstMoment ≤ 1 := by
    have e : (y.truncate n).shift (⌈-m⌉ : ℤ) = (y.truncate n).shiftByNegFirstMoment.shift (⌈-m⌉ + m) := by
      rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity]
      congr 1
      ring
    rw [e, L2Filtration.distIdentity_14 hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.truncate n).shiftByNegFirstMoment (y.truncate a).shiftByNegFirstMoment ≤ 1 := by
    refine (L2Filtration.distBound_2 hm _ _).trans ((TransIsBigOCeilLtAddOneTheory.distLeSub hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).shiftByNegFirstMoment (y.truncate a).shiftByNegFirstMoment]
end HyperbolicUniformPointsCondition

end ArithmeticProofFramework.Ultralimits.InfLeSupIsModularLatticeTheory
