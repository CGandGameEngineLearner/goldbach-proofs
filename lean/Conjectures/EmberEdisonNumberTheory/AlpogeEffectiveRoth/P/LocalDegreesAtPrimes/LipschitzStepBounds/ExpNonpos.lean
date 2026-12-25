import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.SqrtConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.LatticeSystem

namespace ExplicitBounds.AtomToRealNonnegTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules RadialMetricAction RealValuedLattice

theorem hUDegBound : SubPrimesLogCondition := by
  intro A d U U' hU hU'
  have h := d.degBoundInProof hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at h
  have hs := d.nonpos _ (ArithmeticGaussianGeometry.submoduleSystemSup hU hU')
  have hi := d.nonpos _ (ArithmeticGaussianGeometry.submoduleSystemInf hU hU')
  have h0 : 0 ≤ primesLog_4 A U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  unfold primesLog_4 at h0 ⊢
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem atomExp : SubSubmoduleCondition_2 := by
  intro A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨expInProof_15, ha⟩ := hx
    refine ⟨expInProof_15, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨wyImpl, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hUDegBound A d _ _ wyImpl wz
    refine ⟨ArithmeticGaussianGeometry.submoduleSystemSup wyImpl wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((submoduleInProof_468 y + submoduleInProof_468 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨wyImpl, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hUDegBound A d _ _ wyImpl wz
    refine ⟨ArithmeticGaussianGeometry.submoduleSystemInf wyImpl wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((submoduleInProof_468 y + submoduleInProof_468 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem logBound_65 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (mod_cast P.2.two_le)

private theorem logBound_195 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) : η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (logBound_65 P) h.le hη.le (Real.log_natCast_nonneg _)

theorem filterFilterSubset : PrimesLogCondition_9 := by
  classical
  intro s f X η hf hX hη
  refine ⟨s.filter (η < f ·), Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ (mul_pos hη (Real.log_pos one_lt_two)), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun P hP => logBound_195 hη P (Finset.mem_filter.1 hP).2).trans
      (le_trans ?_ hX)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (hf P hP)
  · exact not_lt.1 fun h => hP (Finset.mem_filter.2 ⟨hPs, h⟩)

theorem logMulPos_4 : PrimesSummableCondition := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc))).subset
      fun P hP => not_lt.2 (logBound_195 hη P hP)
  obtain ⟨B, -, hB, hP⟩ := filterFilterSubset hfin.toFinset f X η (fun P _ => hf P)
    ((hs.sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (hf P)).trans hX) hη
  exact ⟨B, hB, fun P logHeightInProof_8 => not_lt.1 fun h => not_lt.2 (hP P (hfin.mem_toFinset.2 h) logHeightInProof_8) h⟩

private theorem submoduleForAllData {α : Type} {q : α → Prop} : ∀ {x : submoduleInProof_6 α}, x.ForAllDataInProof q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => submoduleForAllData (x := x) h.1
  | .inf x _, h => submoduleForAllData (x := x) h.1

private theorem evalLeAdd_6 (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) {α : Type} (f : α → A.M.Sub Unit)
    (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (y z : submoduleInProof_6 α)
    (hy : y.ForAllDataInProof (fun a => A.IsStepGenerated (f a) ∧ -D ≤ d.deg (f a)))
    (hz : z.ForAllDataInProof (fun a => A.IsStepGenerated (f a) ∧ -D ≤ d.deg (f a)))
    (hN : ((submoduleInProof_468 y + submoduleInProof_468 z : ℕ) : ℝ) ≤ N)
    (ihy : (submoduleInProof_468 y : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((submoduleInProof_468 y : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → submoduleInProof_298 A P f y ≤ ((submoduleInProof_468 y : ℝ) - 1) * η)
    (ihz : (submoduleInProof_468 z : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((submoduleInProof_468 z : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → submoduleInProof_298 A P f z ≤ ((submoduleInProof_468 z : ℝ) - 1) * η) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        (((submoduleInProof_468 y + submoduleInProof_468 z : ℕ) : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → submoduleInProof_298 A P f y + submoduleInProof_298 A P f z +
        A.localJoinDefect P (y.eval f) (z.eval f) ≤ (((submoduleInProof_468 y + submoduleInProof_468 z : ℕ) : ℝ) - 1) * η := by
  push_cast at hN ⊢
  have ny : (0 : ℝ) ≤ submoduleInProof_468 y := Nat.cast_nonneg _
  have nz : (0 : ℝ) ≤ submoduleInProof_468 z := Nat.cast_nonneg _
  obtain ⟨hIh, hBy, hy'⟩ := ihy (by linarith)
  obtain ⟨BoundedDegreeCondition_3, hunitInProof_5, hz'⟩ := ihz (by linarith)
  obtain ⟨wyImpl, valueEqZero_14⟩ := atomExp A d α f D y hy
  obtain ⟨wz, totalDegreeEqElim⟩ := atomExp A d α f D z hz
  obtain ⟨-, hi, -, -⟩ := hUDegBound A d _ _ wyImpl wz
  have transcendentalZMod := mul_le_mul_of_nonneg_right hN hD
  obtain ⟨EffectiveFormInjectiveCondition, isOpenInProof_33, ho⟩ := logMulPos_4 (fun P => A.localJoinDefect P (y.eval f) (z.eval f))
    (4 + N * (D + 4)) η (fun P => ENNReal.toReal_nonneg) (AddNeTopToRealLeAddTheory.summableGtLog_3 d wyImpl wz)
    (by unfold primesLog_4 at hi; linarith) hη
  refine ⟨hIh ∪ BoundedDegreeCondition_3 ∪ EffectiveFormInjectiveCondition, ?_, fun P hP => ?_⟩
  · have hc : ((hIh ∪ BoundedDegreeCondition_3 ∪ EffectiveFormInjectiveCondition).card : ℝ) ≤ hIh.card + BoundedDegreeCondition_3.card + EffectiveFormInjectiveCondition.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · simp only [Finset.mem_union, not_or] at hP
    linarith [hy' P hP.1.1, hz' P hP.1.2, ho P hP.2]

private theorem mulBoundInProof_389 (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : submoduleInProof_6 α)
    (hx : x.ForAllDataInProof (fun a => A.IsStepGenerated (f a) ∧ -D ≤ d.deg (f a))) (hN : (submoduleInProof_468 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((submoduleInProof_468 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → submoduleInProof_298 A P f x ≤ ((submoduleInProof_468 x : ℝ) - 1) * η := by
  induction x with
  | atom a => exact ⟨∅, by simp [submoduleInProof_468], fun P _ => by simp [submoduleInProof_468, submoduleInProof_298]⟩
  | sup y z ih ih' =>
    exact evalLeAdd_6 A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)
  | inf y z ih ih' =>
    exact evalLeAdd_6 A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)

theorem expNonpos : SubSubmoduleCondition_5 := by
  intro A d α f D η x hx hη
  obtain ⟨a, expInProof_15, ha⟩ := submoduleForAllData hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ expInProof_15]
  obtain ⟨B, hB, hP⟩ :=
    mulBoundInProof_389 A d f D η _ hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ submoduleInProof_468 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (submoduleInProof_468 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (by positivity) (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end ExplicitBounds.AtomToRealNonnegTheory
