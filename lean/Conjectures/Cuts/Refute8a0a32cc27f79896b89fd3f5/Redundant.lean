import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Semantics
import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Rank
import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Necessity
import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Pairs

namespace OT03
open Finset
open scoped Classical

abbrev Family := Finset (Finset ℕ)

def redundant (H : Family) (j : ℕ) :=
  ∃ C ∈ H, block (mark C) = j ∧ ∀ u : Fin 4 → ℝ,
    (∀ F ∈ H, block (mark F) = j → F ≠ C → lin F (loc u) = 0) →
      lin C (loc u) = 0

variable {H : Family} {j : ℕ}

lemma live_of_minimal (v : valid H) (h : ¬redundant H j)
    {C : Finset ℕ} (hc : C ∈ H) (b : block (mark C) = j) : total C ≠ 0 := by
  intro e
  exact h ⟨C,hc,b,fun u _ => blank (v C hc).1.1 e u⟩

lemma distinct_dir (v : valid H) (h : ¬redundant H j)
    {C F : Finset ℕ} (hc : C ∈ H) (hf : F ∈ H)
    (bc : block (mark C) = j) (bf : block (mark F) = j) (hne : F ≠ C)
    {k : ℕ} (hk : k < 32) (a : color C k) (b : color F k) : False := by
  apply h
  refine ⟨C,hc,bc,?_⟩
  intro u hz
  exact same (v C hc).1.1 (v F hf).1.1 hk a b u (hz F hf bf hne)

lemma first_six (v : valid H) (s : sep (B ∪ H)) (r : ∀ C ∈ H, regular C)
    (hj : j < 6) : redundant H j := by
  obtain ⟨C,hc,hit⟩ := need s j (by omega)
  have b := assign (r C hc) (by omega : j < 14) hit
  rw [part,ite_eq_left hj] at b
  exact ⟨C,hc,b,fun u _ => blank (v C hc).1.1 (initial_zero (r C hc) (b.trans_lt hj)) u⟩

lemma middle (v : valid H) (s : sep (B ∪ H)) (r : ∀ C ∈ H, regular C)
    (hj : j = 6 ∨ j = 7) : redundant H j := by
  by_contra h
  obtain ⟨C,hc,hc'⟩ := need s (2*j-6) (by omega)
  obtain ⟨F,hf,hf'⟩ := need s (2*j-5) (by omega)
  have bc := assign (r C hc) (by omega : 2*j-6 < 14) hc'
  have bf := assign (r F hf) (by omega : 2*j-5 < 14) hf'
  rw [show part (2*j-6) = j by rcases hj with rfl|rfl <;> decide] at bc
  rw [show part (2*j-5) = j by rcases hj with rfl|rfl <;> decide] at bf
  obtain ⟨a,d⟩ := pair_shape (r C hc) bc hj (live_of_minimal v h hc bc)
  obtain ⟨b,_⟩ := pair_shape (r F hf) bf hj (live_of_minimal v h hf bf)
  have ne : F ≠ C := fun e => d ⟨hc',e ▸ hf'⟩
  exact distinct_dir v h hc hf bc bf ne (by split <;> decide) a b

end OT03
