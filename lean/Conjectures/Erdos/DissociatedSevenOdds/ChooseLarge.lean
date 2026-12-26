import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.ChooseA
import Conjectures.Erdos.DissociatedSevenOdds.ChooseB
import Conjectures.Erdos.DissociatedSevenOdds.CoreTransport

/-! Avoiding prescribed four- and five-sums and extending balanced-free sets. -/

namespace SevenOdd
open Finset

variable {S L U E Q : ZS} {p x : ℤ} {n : ℕ}

/-- Four distinct common triple sums would determine every selected four. -/
theorem commonTripleBound (hn : 5 ≤ S.card) (ht : Common 4 (sums 3) S L) :
    L.card ≤ 3 := by
  by_contra! hl
  have same (Q : ZS) (hQ : Q ⊆ S) (nc : Q.card = 4) (hb : BF Q) : L = sums 3 Q := by
    apply eq_of_subset_of_card_le (ht Q hQ nc hb)
    rw [card_sums_pred (k := 3) nc, nc]
    exact hl
  obtain ⟨Q,hQ,cQ,bQ,_⟩ := selectFour S hn 0
  obtain ⟨R,hR,cR,bR,hr⟩ := selectFour S hn (Q.sum id)
  have eq := eq_of_sums_pred_eq (k := 3) (by decide) cR cQ
    ((same R hR cR bR).symm.trans (same Q hQ cQ bQ))
  exact hr (congrArg (fun A : ZS => A.sum id) eq)

namespace Choose

private lemma extend (hp : residue U p 2) (hq : residue E (p+1) 2)
    (hQ : Q ⊆ U) (hc : Q.card = n) (hb : BF Q) (hx : x ∈ E) :
    insert x Q ⊆ U ∪ E ∧ (insert x Q).card = n+1 ∧ BF (insert x Q) := by
  have xp := hq x hx
  have hm := (hp.mono hQ).notMem (show ¬ 2 ∣ x-p by omega)
  exact ⟨insert_subset (mem_union_right _ hx) (hQ.trans subset_union_left),
    by rw [card_insert_of_notMem hm,hc], BF_insert hb (hp.mono hQ) xp⟩

private lemma normalV (hp : residue U p 2) (hq : residue E (p+1) 2)
    (hl : E.card ≤ U.card) (he : 0 < E.card) (hn : 9 ≤ U.card + E.card) (v : ℤ) :
    ∃ P ⊆ U ∪ E, P.card = 5 ∧ BF P ∧ v ∉ V P := by
  by_contra! bad
  have hu : 5 ≤ U.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp he
  by_cases hv : 2 ∣ v
  · obtain ⟨Q,hQ,hc,hb,hne⟩ := selectFour U hu v
    obtain ⟨hs,n,b⟩ := extend hp hq hQ hc hb hx
    have hm := (mem_V_insert_even (hp.mono hQ) (hq x hx) hv).mp (bad _ hs n b)
    exact hne ((mem_sums_of_card hc).mp hm)
  have hcommon : Common 4 (sums 3) U (E.image (fun z => v-z)) := by
    intro Q hQ hc hb t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,n,b⟩ := extend hp hq hQ hc hb hz
    exact (mem_V_insert_odd (hp.mono hQ) (hq z hz) hv).mp (bad _ hs n b)
  have he' := commonTripleBound hu hcommon
  rw [card_image_of_injective E sub_right_injective] at he'
  obtain ⟨Q,hQ,hc,hb,hne,_⟩ := selectA U (by omega) (v-x) 0
  exact hne (hcommon Q hQ hc hb (mem_image_of_mem _ hx))

end Choose

/-- A balanced-free five avoiding a prescribed four-sum. -/
theorem selectV (S : ZS) (hn : 9 ≤ S.card) (v : ℤ) :
    ∃ P ⊆ S, P.card = 5 ∧ BF P ∧ v ∉ V P := by
  obtain ⟨s,_⟩ := split_exists S (by omega)
  obtain ⟨P,hP,hc,hb,hv⟩ := Choose.normalV s.left s.right s.large s.small
    (s.card ▸ hn) ((v-4*s.a)/s.m)
  refine ⟨affine s.a s.m P, (affine_mono hP).trans s.eq.symm.subset,
    (card_affine s.pos.ne').trans hc, (affine_BF s.pos.ne').mpr hb, ?_⟩
  rw [affine_V s.pos.ne']
  exact fun hm => hv (div_mem_of_mem_affine s.pos.ne' hm)

namespace Choose

private lemma normalFive (hp : residue U p 2) (hq : residue E (p+1) 2)
    (hl : E.card ≤ U.card) (he : 0 < E.card) (hn : 15 ≤ U.card + E.card) (v : ℤ) :
    ∃ P ⊆ U ∪ E, P.card = 6 ∧ BF P ∧ v ∉ sums 5 P := by
  by_contra! bad
  have key (Q : ZS) (hQ : Q ⊆ U) (hc : Q.card = 5) (hb : BF Q) (z : ℤ) (hz : z ∈ E) :
      Q.sum id = v ∨ v-z ∈ V Q := by
    obtain ⟨hs,n,b⟩ := extend hp hq hQ hc hb hz
    have pz := hq z hz
    have hm := (hp.mono hQ).notMem (show ¬ 2 ∣ z-p by omega)
    have ht := (mem_sums_insert hm 4).mp (bad _ hs n b)
    rwa [mem_sums_of_card hc] at ht
  obtain ⟨Q,hQ,hc,hb,hne⟩ := selectB U (by omega) v
  have hall : ∀ z ∈ E, v-z ∈ V Q :=
    fun z hz => (key Q hQ hc hb z hz).resolve_left hne
  have hs : E.image (fun z => v-z) ⊆ V Q := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact hall z hz
  have hsmall := card_le_card hs
  rw [card_image_of_injective E sub_right_injective,card_V_five hc] at hsmall
  obtain ⟨x,hx⟩ := card_pos.mp he
  obtain ⟨R,hR,cR,bR,no⟩ := selectV U (by omega) (v-x)
  have heq := (key R hR cR bR x hx).resolve_right no
  have h₁ := (hp.mono hQ).V _ (hall x hx)
  have h₂ := (hp.mono hR).sum
  rw [cR,heq] at h₂
  have px := hq x hx
  omega

end Choose

/-- A balanced-free six avoiding a prescribed five-sum. -/
theorem selectFiveSum (S : ZS) (hn : 15 ≤ S.card) (v : ℤ) :
    ∃ P ⊆ S, P.card = 6 ∧ BF P ∧ v ∉ sums 5 P := by
  obtain ⟨s,_⟩ := split_exists S (by omega)
  obtain ⟨P,hP,hc,hb,hv⟩ := Choose.normalFive s.left s.right s.large s.small
    (s.card ▸ hn) ((v-(5 : ℕ)*s.a)/s.m)
  refine ⟨affine s.a s.m P, (affine_mono hP).trans s.eq.symm.subset,
    (card_affine s.pos.ne').trans hc, (affine_BF s.pos.ne').mpr hb, ?_⟩
  rw [affine_sums s.pos.ne']
  exact fun hm => hv (div_mem_of_mem_affine s.pos.ne' hm)

theorem selectSix (S : ZS) (hn : 15 ≤ S.card) :
    ∃ P ⊆ S, P.card = 6 ∧ BF P := by
  obtain ⟨P,hP,hc,hb,_⟩ := selectFiveSum S hn 0
  exact ⟨P,hP,hc,hb⟩

theorem selectSeven (S : ZS) (hn : 29 ≤ S.card) :
    ∃ P ⊆ S, P.card = 7 ∧ BF P := by
  obtain ⟨s,_⟩ := split_exists S (by omega)
  have h₁ := s.card
  have h₂ := s.large
  obtain ⟨Q,hQ,hc,hb⟩ := selectSix s.U (by omega)
  obtain ⟨x,hx⟩ := s.E_nonempty
  obtain ⟨hs,n,b⟩ := Choose.extend s.left s.right hQ hc hb hx
  exact ⟨_, (affine_mono hs).trans s.eq.symm.subset, (card_affine s.pos.ne').trans n,
    (affine_BF s.pos.ne').mpr b⟩

end SevenOdd
