import Conjectures.TriangleLogSaving.Os01.Coordinates
import Conjectures.TriangleLogSaving.Os01.Parity
import Conjectures.TriangleLogSaving.Os01.Separate

namespace OS01
open Finset OL.Law
open scoped Classical

def accepts (F : Finset (Finset ℕ)) (M : Finset (Finset ℕ)) :=
  basic M ∧ both M ∧ ∀ C ∈ M, ∀ W ∈ F, Even (C ∩ W).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
private lemma allows : ∀ n ∈ budgets, ∀ j ∈ range 16,
    (n = 6 → dot (OL.R 30) (stripe j) = false) →
    (n = 9 → (stripe j).testBit 12 = false) →
    ∀ i ∈ ix n, dot (mark (cand i)) (stripe j) = false := by
  decide +kernel

theorem upper {F : Finset (Finset ℕ)} (sub : F ⊆ laws)
    {n : ℕ} (hn : n ∈ budgets)
    (lo : n = 6 → ¬mid F) (me : n = 9 → ∀ W ∈ F, 12 ∉ W) :
    ∃ M, accepts F M ∧ M.card = n := by
  refine ⟨H n,⟨basicH hn, ⟨Lower.safe hn, separated hn⟩, ?_⟩,?_⟩
  · intro C hc W hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    obtain ⟨j,hj,eq⟩ := Coord.classify (sub hw)
    apply (dot_even (sub hw) _).mp
    rw [eq]
    apply allows n hn j hj _ _ i hi
    · intro h
      rw [← eq]
      exact Bool.eq_false_iff.mpr fun he => lo h ⟨W,hw,(odd_test (sub hw)).mpr he⟩
    · intro h
      rw [← eq,Bool.eq_false_iff]
      exact fun a => me h W hw ((mem_mark _ _).mp a)
  · rw [H,card_image_of_injOn (hinj hn)]
    exact (by decide +kernel : ∀ m ∈ budgets, (ix m).card = m) n hn

end OS01
