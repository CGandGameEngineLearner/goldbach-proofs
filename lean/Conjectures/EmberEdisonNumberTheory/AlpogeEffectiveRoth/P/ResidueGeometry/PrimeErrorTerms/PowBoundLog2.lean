import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PrimesConditionCondition

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeFloorIffPrimesTheory.PairMemDomUpperData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

private theorem powBoundInProof_480 {J : ℝ} (hJImpl : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ ExplicitBounds.primesInProof_5 J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem powBoundLog : SubringMembershipSubmoduleCondition := by
  intro A d n W P hP
  have hJImpl : (0 : ℝ) ≤ W.J := by linarith [W.containsSpecialLinearLog.hJBound]
  obtain ⟨h, h'⟩ := powBoundInProof_480 hJImpl hP
  obtain ⟨𝒥, measurableSetInProof_35, -⟩ := W.logInProof_11.matrixNeZero
  have eq := (measurableSetInProof_35 P h h').2
  have B := W.comapSubmodule_3 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact sumMembership_5 (𝒥 P h h') (leCeilPrimes W.b W.t) (valueNonneg_19 W.logInProof_11.largeImpl) fun x hx =>
      ⟨(W.logInProof_11.mem x hx).1, (W.logInProof_11.mem x hx).2.trans (by exact_mod_cast logBound_17)⟩
  · refine (B.isOpenMemTarget E a hE).trans (le_of_eq ?_)
    simp only [PairMemDomUpperData.subringMembershipCard_3]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end Arithmetic.E.LeFloorIffPrimesTheory.PairMemDomUpperData
