import Conjectures.TriangleLogSaving.Ow03.Fast
import Conjectures.TriangleLogSaving.Ow03.Lists
import Conjectures.TriangleLogSaving.Ow03.Pack
import Conjectures.TriangleLogSaving.Ow03.Probes

namespace OW03
open PairErasure Finset OW02

/- Four indices suffice to cover the exceptional responders. They are
   partitioned into two forbidden pairs, so every good triple contains
   an index outside this set. -/
def ordinary (b : ℕ) : Bool := b != 1 && b != 19 && b != 26 && b != 27

def solid (t : Trio) (W : Vec) : Bool :=
  mask4 u p q W t.1 t.2.1 t.2.2 == tags t.1 t.2.1 t.2.2

def highOK (t : Trio) : Bool :=
  solid t s || (List.range 42).all fun b => !ordinary b || solid t (fastR b)

lemma ordinary_covered {b c d : ℕ} (bc : b < c) (cd : c < d)
    (goodBCD : good b c d = true) :
    ordinary b = true ∨ ordinary c = true ∨ ordinary d = true := by
  have h := (Bool.and_eq_true_iff.mp goodBCD).1
  simp only [eligible, Bool.and_eq_true_iff] at h
  by_contra! gap
  simp [ordinary] at gap
  have H : (b = 1 ∧ c = 19 ∧ d = 26) ∨ (b = 1 ∧ c = 19 ∧ d = 27) ∨
      (b = 1 ∧ c = 26 ∧ d = 27) ∨ (b = 19 ∧ c = 26 ∧ d = 27) := by omega
  rcases H with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact (by decide : survives 1 26 ≠ true) h.1.2
  · exact (by decide : survives 19 27 ≠ true) h.2
  · exact (by decide : survives 1 26 ≠ true) h.1.1.2
  · exact (by decide : survives 19 27 ≠ true) h.1.2

end OW03
