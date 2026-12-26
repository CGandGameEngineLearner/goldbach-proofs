import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Close
import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Cubic
import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Even
import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Far
import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Odd
import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Trails

namespace BAM

theorem lower
    (pairs : ∀ {V : Type} [Fintype V] [DecidableEq V] (π : Equiv.Perm V),
      (∀ v, π v ≠ v) → 3 ≤ Fintype.card V → Core.Flat π)
    {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E]
    [Nonempty X] [Nonempty Y] [Nonempty E] {s t : ℕ}
    (B : Board X Y E s t) (hs : 2 ≤ s) (ht : s < t) : B.Solved := by
  by_cases h2 : s = 2
  · subst s
    by_cases h3 : t = 3
    · subst t
      exact B.cubic
    rcases Nat.even_or_odd t with h|h
    · exact Board.even_core_of pairs B (by omega) h
    · have h5 : 5 ≤ t := by obtain ⟨k,hk⟩ := h; omega
      exact B.odd_high h5 h
  rcases Nat.even_or_odd s with h|h
  · have h4 : 4 ≤ s := by obtain ⟨k,hk⟩ := h; omega
    by_cases h1 : t = s+1
    · subst t
      exact B.close_case h4 h
    · exact B.far_case h4 h (by omega)
  · exact B.odd_case (by omega) h ht

end BAM
