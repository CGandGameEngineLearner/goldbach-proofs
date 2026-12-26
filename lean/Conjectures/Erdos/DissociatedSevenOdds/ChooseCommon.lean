import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.ChooseLarge

/-! A common triple sum forces a repeated complementary pair sum. -/

namespace SevenOdd
open Finset

namespace Choose

variable {S L P Q : ZS} {a b x y t : ℤ}

/-- A pair with a unique sum extends to a balanced-free four.
The three remaining points cannot all have the same positive gap. -/
private lemma extendPair (hc : S.card = 5) (hp : P ⊆ S) (np : P.card = 2)
    (hu : ∀ R ⊆ S, R.card = 2 → R.sum id = P.sum id → R = P) :
    ∃ Q ⊆ S, Q.card = 4 ∧ BF Q ∧ P ⊆ Q := by
  obtain ⟨a,b,ab,rfl⟩ := card_two_ordered np
  have nr : (S \ {a,b}).card = 3 := by rw [card_sdiff_of_subset hp,hc,np]
  obtain ⟨x,hx,y,hy,z,hz,xy,yz⟩ := three nr.ge
  have choosePair : ∃ i ∈ S \ {a,b}, ∃ j ∈ S \ {a,b}, i < j ∧ b-a ≠ j-i := by
    by_cases hg : b-a = y-x
    · exact ⟨x,hx,z,hz,xy.trans yz,by omega⟩
    · exact ⟨x,hx,y,hy,xy,hg⟩
  obtain ⟨i,hi,j,hj,ij,gap⟩ := choosePair
  obtain ⟨hi',hi''⟩ := mem_sdiff.mp hi
  obtain ⟨hj',hj''⟩ := mem_sdiff.mp hj
  have ne : a+b ≠ i+j := by
    intro h
    have eq := hu {i,j} (insert_subset hi' (singleton_subset_iff.mpr hj')) (card_pair ij.ne)
      (by rw [sum_pair ij.ne,sum_pair ab.ne]; exact h.symm)
    exact hi'' (eq ▸ mem_insert_self i _)
  have abS : a ∈ S := hp (by simp)
  have bbS : b ∈ S := hp (by simp)
  simp only [mem_insert,mem_singleton,not_or] at hi'' hj''
  have nc : ({a,b,i,j} : ZS).card = 4 :=
    card_eq_four.mpr ⟨a,b,i,j,ab.ne,by omega,by omega,by omega,by omega,ij.ne,rfl⟩
  refine ⟨{a,b,i,j}, four_subset abS bbS hi' hj', nc, ?_,
    insert_subset (by simp) (singleton_subset_iff.mpr (by simp))⟩
  apply (bf_iff_pairs (nc.le.trans (by decide))).mpr
  intro r hr s hs rs u hu v hv uv he
  simp only [mem_insert,mem_singleton] at hr hs hu hv
  omega

/-- If a four contains a given triple, the complementary pair has
at least one element outside the four. -/
private lemma complementary (hc : S.card = 5) (hq : Q ⊆ S) (nq : Q.card = 4)
    (ht : t ∈ sums 3 Q) :
    ∃ P ∈ S.powersetCard 2, P.sum id = S.sum id - t ∧ ¬ P ⊆ Q := by
  obtain ⟨R,hR,nR,rfl⟩ := mem_sums.mp ht
  have hr := hR.trans hq
  refine ⟨S \ R, mem_powersetCard.mpr ⟨sdiff_subset,by
    rw [card_sdiff_of_subset hr,hc,nR]⟩, ?_, ?_⟩
  · exact eq_sub_of_add_eq (sum_sdiff (f := id) hr)
  · intro h
    have hs : S ⊆ Q := by
      intro x hx
      by_cases hm : x ∈ R
      · exact hR hm
      · exact h (mem_sdiff.mpr ⟨hx,hm⟩)
    have := card_le_card hs
    omega

private lemma doublePair (hc : S.card = 5) (ht : Common 4 (sums 3) S L) (hm : t ∈ L) :
    2 ≤ ((S.powersetCard 2).filter (fun P => P.sum id = S.sum id - t)).card := by
  obtain ⟨Q,hQ,nQ,bQ,_⟩ := selectFour S hc.ge 0
  obtain ⟨P,hP,hp,_⟩ := complementary hc hQ nQ (ht Q hQ nQ bQ hm)
  by_contra! small
  have one := card_le_one.mp (show
      ((S.powersetCard 2).filter (fun P => P.sum id = S.sum id - t)).card ≤ 1 by omega)
  have hu : ∀ R ⊆ S, R.card = 2 → R.sum id = P.sum id → R = P := by
    intro R hs hn he
    exact one R (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,hn⟩, he.trans hp⟩)
      P (mem_filter.mpr ⟨hP,hp⟩)
  obtain ⟨hPs,nP⟩ := mem_powersetCard.mp hP
  obtain ⟨Q',hQ',nQ',bQ',sub⟩ := extendPair hc hPs nP hu
  obtain ⟨P',hP',hp',no⟩ := complementary hc hQ' nQ' (ht Q' hQ' nQ' bQ' hm)
  have eq := one P' (mem_filter.mpr ⟨hP',hp'⟩) P (mem_filter.mpr ⟨hP,hp⟩)
  exact no (eq.symm ▸ sub)

end Choose

/-- A five-point set has at most three triple sums common to all
balanced-free fours. Each uses one extra representation of a pair sum. -/
theorem commonTripleFive {S L : ZS} (hc : S.card = 5) (ht : Common 4 (sums 3) S L) :
    L.card + (sums 2 S).card ≤ 10 ∧ L.card ≤ 3 := by
  refine ⟨?_,commonTripleBound hc.ge ht⟩
  let M := L.image (fun t => S.sum id - t)
  let A := S.powersetCard 2
  let f : ZS → ℤ := fun P => P.sum id
  have doubled (y : ℤ) (hy : y ∈ M) : 2 ≤ (A.filter (fun P => f P = y)).card := by
    obtain ⟨t,hm,rfl⟩ := mem_image.mp hy
    exact Choose.doublePair hc ht hm
  have hs : M ⊆ sums 2 S := by
    intro y hy
    obtain ⟨P,hP⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (doubled y hy))
    exact mem_image.mpr ⟨P,(mem_filter.mp hP).1,(mem_filter.mp hP).2⟩
  have maps : Set.MapsTo f ↑A ↑(sums 2 S) := fun _ h => mem_image_of_mem f h
  have nm : M.card = L.card := card_image_of_injective L sub_right_injective
  calc
    L.card + (sums 2 S).card =
        ∑ y ∈ sums 2 S, ((if y ∈ M then 1 else 0) + 1 : ℕ) := by
      rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hs, nm]
      simp
    _ ≤ ∑ y ∈ sums 2 S, (A.filter (fun P => f P = y)).card := by
      apply sum_le_sum
      intro y hy
      by_cases hm : y ∈ M
      · rw [ite_eq_left hm]
        exact doubled y hm
      · rw [ite_eq_right hm]
        obtain ⟨P,hP,he⟩ := mem_image.mp hy
        exact card_pos.mpr ⟨P,mem_filter.mpr ⟨hP,he⟩⟩
    _ = A.card := (card_eq_sum_card_fiberwise maps).symm
    _ = 10 := by rw [show A = S.powersetCard 2 from rfl,card_powersetCard,hc]; decide

end SevenOdd
