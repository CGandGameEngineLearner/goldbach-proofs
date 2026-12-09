import Erdos963AffineGrowth
import Erdos963AffineResidue

namespace Erdos963.OrderedAffine

/-- In a single unit residue, a modulus larger than the desired cardinality
turns the dyadic affine extraction into ordinary dissociation. -/
theorem unit_class_ordinary_growth (t : ℕ) {N : ℕ} {r : ZMod N} {S : Finset ℤ}
    (hr : IsUnit r) (hc : ∀ x ∈ S, (x : ZMod N) = r) (hN : 6+t < N)
    (hS : 13 * 2^t < S.card) : ∃ D ⊆ S, D.card = 6+t ∧ AddDissociated (D : Set ℤ) := by
  obtain ⟨D,hD,hcard,ha⟩ := actual_set_of_tuple (integer_affine_growth t S hS)
  exact ⟨D,hD,hcard,ordinary_of_affine_unit_class hr (fun x hx => hc x (hD hx))
    (hcard.trans_lt hN) ha⟩

/-- A unit class modulo eight with no ordinary seven-subset has at most 26 elements. -/
theorem mod_eight_class_card_le_twenty_six {r : ZMod 8} {S : Finset ℤ}
    (hr : IsUnit r) (hc : ∀ x ∈ S, (x : ZMod 8) = r)
    (hno : ∀ D ⊆ S, D.card = 7 → ¬ AddDissociated (D : Set ℤ)) : S.card ≤ 26 := by
  by_contra! large
  obtain ⟨D,hD,hcard,hd⟩ := unit_class_ordinary_growth 1 hr hc (by decide) large
  exact hno D hD hcard hd

#print axioms unit_class_ordinary_growth
#print axioms mod_eight_class_card_le_twenty_six

end Erdos963.OrderedAffine
