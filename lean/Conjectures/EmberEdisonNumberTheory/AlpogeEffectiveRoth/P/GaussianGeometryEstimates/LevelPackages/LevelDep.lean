import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.StepLevelLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.UnivEqInl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelConditionIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelHZ
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem addBound_39 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊔ a') (b ⊔ b') ≤ RealValuedLattice.rankDistance a b + RealValuedLattice.rankDistance a' b' := by
  have right := RealValuedLattice.relIdentityAddLeAddLe_2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [RealValuedLattice.relBound_4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), RealValuedLattice.relIdentityAddLeAddLe_2 a b a']

private theorem addBound_31 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊓ a') (b ⊓ b') ≤ RealValuedLattice.rankDistance a b + RealValuedLattice.rankDistance a' b' := by
  have right := RealValuedLattice.relIdentityAddLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [RealValuedLattice.relBound_4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), RealValuedLattice.relIdentityAddLeAddLe a b a']

private theorem powBoundInProof_309 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}
    (h : K.AddBoundPowBoundLevelLamLevelData) {c c' : ℕ} (hc : c + c' ≤ K.Q ^ 9) :
    2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  have hPowBoundIdentity_14 := h.powBoundInProof_37 (i := 9) (j := 20) (by norm_num)
  have hQ := h.powStrictBound_3 60
  have hη : K.level.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 h.valueNonneg_10
  have hμ : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ :=
    (le_div_iff₀ hQ).1 (h.lamBinEntropy_2.2.2.trans hη)
  have h2 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    nlinarith [h.valuePos_12, h.powStrictBound_3 9]
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 hQ.le).trans hμ

namespace DepPrimesMatrixDepData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

theorem HasFDerivAtFderivCondition.mono (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) {T : A.M.Sub Unit}
    {U : primesSubmodule A n (matrixInProof_2 dep)} {ϱ realInProof_38 : ℝ} {c c' : ℕ} (hT : a.HasFDerivAtFderivCondition T U ϱ c)
    (hLamBound_3 : ϱ ≤ realInProof_38) (hc : c ≤ c') : a.HasFDerivAtFderivCondition T U realInProof_38 c' := by
  obtain ⟨-, -, -, -, -, -, -, hmono, -⟩ := maxConditionCardCondition
  obtain ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq, addMembership⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq.trans (mul_le_mul_of_nonneg_right hc' h.valuePos_12.le),
    hmono K.level _ _ _ _ addMembership (mul_le_mul_of_nonneg_right hc' h.valueNonneg_10)
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hLamBound_3⟩⟩

private theorem HasFDerivAtFderivCondition.valuationPrimesEqZero (h : K.AddBoundPowBoundLevelLamLevelData) {T T' : A.M.Sub Unit}
    {U U' : primesSubmodule A n (matrixInProof_2 dep)} {ϱ realInProof_38 : ℝ} {c c' : ℕ} (hT : a.HasFDerivAtFderivCondition T U ϱ c)
    (hT' : a.HasFDerivAtFderivCondition T' U' realInProof_38 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.HasFDerivAtFderivCondition (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
      a.HasFDerivAtFderivCondition (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, -, hsum, -⟩ := maxConditionCardCondition
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := AtomToRealNonnegTheory.atomExpExpNonpos
  obtain ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq, addMembership⟩ := hT
  obtain ⟨hHTInProof_2, hHTInProof_3, hHTInProof⟩ := hT'
  obtain ⟨-, hi, hLevel_5, hMatrixDistinct_5⟩ := hI A d T T' hTMembership_2 hHTInProof_2
  have hD := h.valuePos_12
  have hdefImpl : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.localJoinDefect P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.localJoinDefect P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.localJoinDefect P T T' :=
      (ArithmeticProofFramework.AddNeTopToRealLeAddTheory.summableGtLog_3 d hTMembership_2 hHTInProof_2).sum_le_tsum s
        fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold AtomToRealNonnegTheory.primesLog_4 at hi
    simp only [mul_comm (A.localJoinDefect _ T T')]
    linarith
  have idealMvPowerSeries_4 := hsum K.level (fun P => A.localJoinDefect P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := h.powStrictBound_3 60; positivity) hdefImpl
  have hBothIdentity := hand K.level _ _ _ _ (hand K.level _ _ _ _ addMembership hHTInProof) idealMvPowerSeries_4
  have hcountImpl : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [powBoundInProof_309 h hc]
  refine ⟨⟨ArithmeticGaussianGeometry.submoduleSystemSup hTMembership_2 hHTInProof_2, ?_, hmono K.level _ _ _ _ hBothIdentity hcountImpl
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨ArithmeticGaussianGeometry.submoduleSystemInf hTMembership_2 hHTInProof_2, ?_, hmono K.level _ _ _ _ hBothIdentity hcountImpl
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(hR A d P T T' hTMembership_2 hHTInProof_2).1, addBound_39 (A.red P T) (A.red P T') (U P E) (U' P E),
      RealValuedLattice.relBound_4 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(hR A d P T T' hTMembership_2 hHTInProof_2).2, addBound_31 (A.red P T) (A.red P T') (U P E) (U' P E),
      RealValuedLattice.relBound_4 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

theorem HasFDerivAtFderivCondition.submoduleEqTop (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) {T T' : A.M.Sub Unit}
    {U U' : primesSubmodule A n (matrixInProof_2 dep)} {ϱ realInProof_38 : ℝ} {c c' : ℕ} (hT : a.HasFDerivAtFderivCondition T U ϱ c)
    (hT' : a.HasFDerivAtFderivCondition T' U' realInProof_38 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.HasFDerivAtFderivCondition (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.valuationPrimesEqZero h hT' hc).1

theorem HasFDerivAtFderivCondition.degreeOfLeN (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) {T T' : A.M.Sub Unit}
    {U U' : primesSubmodule A n (matrixInProof_2 dep)} {ϱ realInProof_38 : ℝ} {c c' : ℕ} (hT : a.HasFDerivAtFderivCondition T U ϱ c)
    (hT' : a.HasFDerivAtFderivCondition T' U' realInProof_38 c') (hc : c + c' ≤ K.Q ^ 9) :
    a.HasFDerivAtFderivCondition (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) :=
  (hT.valuationPrimesEqZero h hT' hc).2

private theorem HasFDerivAtFderivCondition.evalGt_39 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → primesSubmodule A n (matrixInProof_2 dep)) (ϱ : ℝ) (c : ℕ) (x : submoduleInProof_6 α)
    (hx : x.ForAllDataInProof fun i => a.HasFDerivAtFderivCondition (f i) (U i) ϱ c) (hw : subalgebraMvPolynomial_2 x * (c + 1) ≤ K.Q ^ 9) :
    a.HasFDerivAtFderivCondition (x.eval f) (fun P E => x.eval fun i => U i P E)
      (subalgebraMvPolynomial_2 x * ϱ + ((subalgebraMvPolynomial_2 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (subalgebraMvPolynomial_2 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact HasFDerivAtFderivCondition.mono h hs hx (by simp [subalgebraMvPolynomial_2]) (by simp [subalgebraMvPolynomial_2])
  | sup x y ihx ihy | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (PrimePowerModules.WittCellGeometry.oneBound_17 x)
    have hwy := Nat.mul_le_mul_right (c + 1) (PrimePowerModules.WittCellGeometry.oneBound_17 y)
    change (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := (ihx hx.1 (by omega)).valuationPrimesEqZero h (ihy hx.2 (by omega)) (by omega)
    first
    | refine hXY.1.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    | refine hXY.2.mono h hs (le_of_eq ?_) (le_of_eq ?_)
    · simp only [subalgebraMvPolynomial_2]; push_cast; ring
    · simp only [subalgebraMvPolynomial_2]; rw [add_mul]; omega

theorem HasFDerivAtFderivCondition.eval (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → primesSubmodule A n (matrixInProof_2 dep)) (ϱ : ℝ) (c : ℕ) (x : submoduleInProof_6 α)
    (hx : x.ForAllDataInProof fun i => a.HasFDerivAtFderivCondition (f i) (U i) ϱ c) (hw : subalgebraMvPolynomial_2 x * (c + 1) ≤ K.Q ^ 9) :
    a.HasFDerivAtFderivCondition (x.eval f) (fun P E => x.eval fun i => U i P E)
      (subalgebraMvPolynomial_2 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (subalgebraMvPolynomial_2 x * (c + 1)) := by
  refine (HasFDerivAtFderivCondition.evalGt_39 h hs f U ϱ c x hx hw).mono h hs ?_ (Nat.sub_le _ _)
  have : (1 : ℝ) ≤ subalgebraMvPolynomial_2 x := by exact_mod_cast PrimePowerModules.WittCellGeometry.oneBound_17 x
  have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  nlinarith

theorem HasFDerivAtFderivCondition.powBoundInProof_464 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    {T T' : A.M.Sub Unit} {U : primesSubmodule A n (matrixInProof_2 dep)} {ϱ realInProof_38 : ℝ} {c c' : ℕ}
    (hT : a.HasFDerivAtFderivCondition T U ϱ c) (hT' : a.HasFDerivAtFderivCondition T' U realInProof_38 c') (hc : c + c' ≤ K.Q ^ 9) :
    RealValuedLattice.rankDistance T T' ≤ 2 * (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨⟨-, -, B₁, hB₁, h₁⟩, ⟨-, -, B₂, hB₂, h₂⟩⟩ := hT.valuationPrimesEqZero h hT' hc
  obtain ⟨B₃, hEncardLePow, h₃⟩ := (LevelLevelData.levelInProof_3 (Z' := a.frame) h 1 a.hElimGt (fun α => (a.size α).2)
    (cardBound_13 h hs).2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ :=
    submoduleConditionLocMeasure
  have h2 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have := h.powBoundInProof_56 (i := 9) (j := 60) (by norm_num)
    have := h.oneLePow_3 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPW, logHeightInProof_8⟩ : ∃ P ∈ K.level.idealNeZero, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra! hNeInProof
    have hcard : (K.level.idealNeZero.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      have := (Finset.card_le_card fun P hP => hNeInProof P hP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast this
    linarith [h.logBound, mul_le_mul_of_nonneg_right h2 h.valueNonneg_10]
  obtain ⟨E, hE⟩ := h₃ P hPW fun hB => logHeightInProof_8 (by simp [hB])
  have hEImpl := hmono ((P : ℕ) ^ n) a.frame E (10 * K.π) (90 * K.π) hE (by linarith [h.arithmeticOrder.1])
  have hd₁ := (h₁ P hPW fun hB => logHeightInProof_8 (by simp [hB])).2 E hEImpl
  have hd₂ := (h₂ P hPW fun hB => logHeightInProof_8 (by simp [hB])).2 E hEImpl
  simp only [sup_idem, inf_idem] at hd₁ hd₂
  have v₁ := RealValuedLattice.subBound (A.red P (T ⊔ T')) (U P E)
  have v₂ := RealValuedLattice.subBound (A.red P (T ⊓ T')) (U P E)
  rw [show RealValuedLattice.val (A.red P (T ⊔ T')) = RealValuedLattice.val (T ⊔ T') from A.rank_red P _, abs_le] at v₁
  rw [show RealValuedLattice.val (A.red P (T ⊓ T')) = RealValuedLattice.val (T ⊓ T') from A.rank_red P _, abs_le] at v₂
  change RealValuedLattice.val (T ⊔ T') - RealValuedLattice.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

private theorem IterateClass.levelConditionGeDep (h : K.AddBoundPowBoundLevelLamLevelData) (V : a.IterateClass) {g : subgroupEquiv} {z : ι → ℤ}
    {s t : FamElimInrDepNilData dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : ExplicitBoundsCondition (submoduleInProof_91 g a.frame) (G.finrankIdentity dep z a.frame) K.π) :
    K.LevelCondition (G.finrankIdentity dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.logFinrank_3 52) 90 1 := by
  have := (((V.rep_spec s t hst).2.1.smul h g a.hElimGt.1).valEMembership (i := 99) h hoff).mono h
    (h.logFinrankBound_2 (by norm_num : 52 ≤ 60)) (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

private theorem IterateClass.repStep_2 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (V : a.IterateClass) {g : subgroupEquiv} {z : ι → ℤ} {s t : FamElimInrDepNilData dep → ℝ≥0} (l : ℤ) (hw : DepCondition_13 s t)
    (hy : K.LevelCondition (G.finrankIdentity dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * K.logFinrank_3 52) 90 1) :
    a.HasFDerivAtFderivCondition (PrimesStepTheory.subInProof_99 A g ((V.rep s t).step l)) (a.primesSubmoduleMatrix z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 :=
  (a.stepLevelLam h hs 1 1 z s t (g • V.rep s t) l l 0 one_pos hw hy (by simp)).mono h hs
    (by simp) le_rfl

theorem IterateClass.repStep (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (V : a.IterateClass)
    (g : subgroupEquiv) (z : ι → ℤ) (s t : FamElimInrDepNilData dep → ℝ≥0) (l : ℤ) (hw : DepCondition_13 s t)
    (hoff : ExplicitBoundsCondition (submoduleInProof_91 g a.frame) (G.finrankIdentity dep z a.frame) K.π) :
    a.HasFDerivAtFderivCondition (PrimesStepTheory.subInProof_99 A g ((V.rep s t).step l)) (a.primesSubmoduleMatrix z s t l) (1 / (K.Q : ℝ)
        ^ 32) 3 ∧
      (s ≤ t → a.HasFDerivAtFderivCondition (PrimesStepTheory.subInProof_99 A g ((V.rep s t).step l)) (a.primesSubmoduleMatrix 0 s t l)
        (1 / (K.Q : ℝ) ^ 32) 3) := by
  have hy := V.levelConditionGeDep h hw.1 hoff
  refine ⟨V.repStep_2 h hs l hw hy, fun hle => V.repStep_2 h hs l hw ?_⟩
  exact (LevelLevelData.levelConditionIff _ 0 s t _ _ _ _ _ fun β => Or.inr rfl).2
    ((LevelLevelData.levelConditionIff _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy)

theorem IterateClass.levelInProof_8 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (V : a.IterateClass)
    (x : G.DepTightData dep (ι → ℤ)) (hx : a.DepConditionCondition_24 x) :
    a.HasFDerivAtFderivCondition (V.subInProof_29 x) (V.primesSubmoduleMatrix_2 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      a.HasFDerivAtFderivCondition (V.subInProof_29 x) (a.primesSubmoduleMatrix x.y x.s x.t (x.β * K.levelInProof_5)) (5 / (K.Q : ℝ) ^ 4)
        3 := by
  have hoff := a.imageIdentity_2 x.y hx.1
  refine ⟨(V.repStep h hs _ x.y x.s x.t _ hx.2 hoff).1, ?_⟩
  have hIcoInclusion := V.hLevelBound x.s x.t x.β
  have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.levelInProof_5| ≤
      2 * K.logFinrank_3 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hIcoInclusion.1, hIcoInclusion.2]
  have hT := a.stepLevelLam h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (V.levelConditionGeDep h hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e : 2 * (2 * K.logFinrank_3 4) / K.levelLam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [LevelLevelData.logFinrankEqLevelLam]
    field_simp [h.levelLamPos.ne', (h.powStrictBound_3 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.powStrictBound_3 4) (h.powBoundInProof_81 (by norm_num))
  rw [e]
  linarith [show 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 by ring]

end DepPrimesMatrixDepData

end ExplicitBounds.PrimeLevels
