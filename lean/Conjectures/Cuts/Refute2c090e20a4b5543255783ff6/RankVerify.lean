import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankBalance
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankGrid
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankPoly

namespace OA09Rank

lemma independent_of {a : ℕ} {g : Pack} (h : checkRank a g = true) :
    Independent (row a) := by
  simp only [checkRank,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨u,v⟩,w⟩,left⟩,right⟩ := h
  have ok := tail_complete left
  refine byMinors (coeff g) (valid_ok (batch_complete u)) (valid_ok (batch_complete v))
    (valid_ok (batch_complete w)) ?_ ?_
  · intro i hi j hj hij ij
    exact minor_ok (sieve right hi (forward_of ok hi hj hij ij)).1
  intro i hi j hj k hk hij hjk ij ik jk
  have link := sieve right hi (forward_of ok hi hj hij ij)
  have step := pair_mem (forward_of ok hi hk (hij.trans hjk) ik)
    (forward_of ok hj hk hjk jk)
  rcases link.2 k step with h₁ | h₂
  · exact vol_ok h₁
  simp only [clear,Bool.or_eq_true] at h₂
  rcases h₂ with (e|e)|e
  · exact False.elim (edge_blocks a hi hj ij e)
  · exact False.elim (edge_blocks a hj hk jk e)
  · exact False.elim (edge_blocks a hi hk ik e)

lemma verify (k : ℕ) (g : Pack) (h : checkRank (selector (tableCode k)) g = true) :
    ¬ Bad (decode (family k)) := by
  rw [decode_family]
  have he : tailOK (selector (tableCode k)) = true := by
    simp only [checkRank,Bool.and_eq_true] at h
    exact h.1.2
  exact impossible (fun _ hi => (slot_ok _ hi).2.2.1)
    (fun _ hi => (slot_ok _ hi).2.1) (bounded (tail_complete he)) (independent_of h)

end OA09Rank
