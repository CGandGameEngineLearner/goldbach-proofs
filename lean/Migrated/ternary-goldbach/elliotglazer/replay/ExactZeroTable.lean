import LookupOperation

namespace GoldbachEnergy

def exactZeroTable (t : Nat → LookupEntry) (i : Nat) :=
  if (t i).x=0 then LookupEntry.zero else t i

theorem exactZeroTable_correct {t : Nat → LookupEntry} (h : ∀ i,(t i).Correct) (i : Nat) :
    (exactZeroTable t i).Correct := by
  unfold exactZeroTable
  split
  · exact LookupEntry.zero_correct
  · exact h i

#print axioms exactZeroTable_correct
end GoldbachEnergy
