import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSix.Engine

/-! First-level case split for the largest search records. -/

namespace Sts19Six

def afterTriple (s : Nat × Nat) (i j k : Nat) : Nat × Nat :=
  (s.1 ||| link i j k, s.2 ||| mark i j k)

theorem byPair {s : Nat × Nat} (i j : Nat) (hi : Out i) (hj : Out j)
    (hc : Clear s.2 i j) (hb : s.2 &&& border = border)
    (hh : ∀ k, Out k → Clear s.2 i k → Clear s.2 j k →
      (∃ w, block s.1 i j k w = true) ∨ Dead (afterTriple s i j k)) :
    Dead s := by
  intro G ht hm
  obtain ⟨hne,hx,hy⟩ := hm hi.pt hj.pt hc
  have hp := (G.pair hi.pt hj.pt hne).1
  have hq : Tri G i j (G.f i j) := ⟨hi.pt,hj.pt,hp,hne,rfl⟩
  rcases hh _ (full_of_border hb hi hp hx) hx hy with ⟨w,h⟩ | h
  · rw [hq.no_block ht w] at h
    contradiction
  · exact h G (ht.add hq.fits) (hm.add hq)

end Sts19Six
