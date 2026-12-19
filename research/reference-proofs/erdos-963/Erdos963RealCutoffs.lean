import Erdos963EightOddTransfer

/-! The three finite inputs in the accompanying proofs give ordinary
dissociated sets of five, six and seven elements in real sets. -/

namespace Erdos963RealCutoffs

open Erdos963SixtyFour Erdos963ParityLift Erdos963OrdinarySmall

theorem bounds (eight : EightCertificate)
    (seventeen : ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ ¬ (2 : ℤ) ∣ x) →
      16 < O.card → HasSubset O 6)
    (oddSeven : ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ ¬ (2 : ℤ) ∣ x) →
      33 < O.card → HasSubset O 7) (A : Finset ℝ) :
    (28 ≤ A.card → HasSubset A 5) ∧ (60 ≤ A.card → HasSubset A 6) ∧
      (126 ≤ A.card → HasSubset A 7) := by
  have h5 := fourteen_positive_of_certificate eight
  have h6 := positive_bound h5 seventeen
  exact ⟨fun h => real_of_positive h5 A (by omega),
    fun h => real_of_positive h6 A (by omega),
    fun h => real_bound h6 oddSeven A (by omega)⟩

#print axioms bounds

end Erdos963RealCutoffs
