import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CorePure
import Conjectures.Erdos.DissociatedSevenOdds.ChooseLarge
import Conjectures.Erdos.DissociatedSevenOdds.ChooseTwo

/-! All weak fives either attain the T-target or contain a prescribed set of
four-sums. The parity of the T-target is then strongly restricted. -/

namespace SevenOdd

open Finset
open scoped Pointwise

variable {S U E P Q H L : ZS} {p t x y : ℤ} {k : ℕ}

namespace Mixed

private theorem extend (hp : residue U p 2) (he : residue E (p+1) 2)
    (hq : Q ⊆ U) (hc : Q.card = 4) (hb : BF Q) (hx : x ∈ E) :
    insert x Q ⊆ U ∪ E ∧ (insert x Q).card = 5 ∧ BF (insert x Q) := by
  have hx' := he _ hx
  have hr := hp.mono hq
  exact ⟨insert_subset (mem_union_right _ hx) (hq.trans subset_union_left),
    by rw [card_insert_of_notMem (hr.notMem (by omega : ¬ 2 ∣ x-p)), hc],
    BF_insert hb hr hx'⟩

private theorem force_V (h : Mixed (U ∪ E) t H)
    (hp : residue U p 2) (he : residue E (p+1) 2) (ht : 2 ∣ t-p)
    (hq : Q ⊆ U) (hc : Q.card = 4) (hb : BF Q) (hmiss : t ∉ sums 3 Q)
    (hx : x ∈ E) : H ⊆ V (insert x Q) := by
  obtain ⟨hsub, hn, hf⟩ := extend hp he hq hc hb hx
  have hi := h _ hsub hn hf
  rw [mem_T_insert_same (hp.mono hq) (he _ hx) ht, T_four hc] at hi
  exact hi.resolve_left hmiss

/-- Five prescribed four-sums determine the exceptional five uniquely. -/
theorem unique_five (hn : 5 ≤ H.card) (hp : P.card = 5) (hq : Q.card = 5)
    (hP : H ⊆ V P) (hQ : H ⊆ V Q) : P = Q := by
  have heP := eq_of_subset_of_card_le hP (by rw [card_V_five hp]; exact hn)
  have heQ := eq_of_subset_of_card_le hQ (by rw [card_V_five hq]; exact hn)
  exact eq_of_V_five hp hq (heP.symm.trans heQ)

private theorem outsiders_eq (hp : residue U p 2) (he : residue E (p+1) 2)
    (hx : x ∈ E) {R : ZS} (hr : R ⊆ U)
    (hee : insert x Q = insert y R) : x = y := by
  have hx' := he _ hx
  exact (mem_insert.mp (hee ▸ mem_insert_self x Q)).resolve_right
    ((hp.mono hr).notMem (by omega))

/-- When five or more four-sums are prescribed and there are two outsiders,
a same-parity target must be a common triple on the old fours. -/
theorem common_triple (h : Mixed (U ∪ E) t H)
    (hp : residue U p 2) (he : residue E (p+1) 2)
    (ht : 2 ∣ t-p) (hn : 5 ≤ H.card) (hne : 2 ≤ E.card) :
    ∀ Q ⊆ U, Q.card = 4 → BF Q → t ∈ sums 3 Q := by
  intro Q hq hc hb
  by_contra hmiss
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hne
  have force {z : ℤ} (hz : z ∈ E) := h.force_V hp he ht hq hc hb hmiss hz
  have eq := unique_five hn (extend hp he hq hc hb hx).2.1
    (extend hp he hq hc hb hy).2.1 (force hx) (force hy)
  exact hxy (outsiders_eq hp he hx hq eq)

private theorem exceptional (h : Mixed (U ∪ E) t H)
    (hp : residue U p 2) (he : residue E (p+1) 2) (ht : 2 ∣ t-(p+1))
    (hx : x ∈ E) (hbad : ¬ Bad U (t-x) (t+x)) :
    ∃ Q ⊆ U, (insert x Q).card = 5 ∧ H ⊆ V (insert x Q) := by
  unfold Bad at hbad
  push Not at hbad
  obtain ⟨Q, hq, hc, hb, hw, hs⟩ := hbad
  obtain ⟨hsub, hn, hf⟩ := extend hp he hq hc hb hx
  have hi := h _ hsub hn hf
  rw [mem_T_insert_other (hp.mono hq) (he _ hx) ht, V_four hc, mem_singleton] at hi
  exact ⟨Q, hq, hn, hi.resolve_left (not_or.mpr ⟨hw, Ne.symm hs⟩)⟩

/-- For the opposite parity at most one outsider need be discarded. -/
theorem many_bad (h : Mixed (U ∪ E) t H)
    (hp : residue U p 2) (he : residue E (p+1) 2) (ht : 2 ∣ t-(p+1))
    (hn : 5 ≤ H.card) :
    ∃ A ⊆ E, E.card ≤ A.card + 1 ∧ ∀ x ∈ A, Bad U (t-x) (t+x) := by
  classical
  let good := fun x => Bad U (t-x) (t+x)
  have hle : (E.filter (fun x => ¬ good x)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    obtain ⟨Q, _, hc, hh⟩ := h.exceptional hp he ht hx hx'
    obtain ⟨R, hr, hc', hh'⟩ := h.exceptional hp he ht hy hy'
    exact outsiders_eq hp he hx hr (unique_five hn hc hc' hh hh')
  have hsum := card_filter_add_card_filter_not (s := E) good
  exact ⟨E.filter good, filter_subset _ _, by omega, fun _ hx => (mem_filter.mp hx).2⟩

/-- If U contains a weak five, all prescribed four-sums are even. Two
distinct such sums cannot occur on a four with an outsider. -/
theorem all_bad (h : Mixed (U ∪ E) t H)
    (hp : residue U p 2) (he : residue E (p+1) 2) (ht : 2 ∣ t-(p+1))
    (hu : 8 ≤ U.card) (hn : 2 ≤ H.card) :
    ∀ x ∈ E, Bad U (t-x) (t+x) := by
  obtain ⟨P, hp', hc, hb, _⟩ := selectB U hu 0
  have hsub := (h _ (hp'.trans subset_union_left) hc hb).resolve_left
    ((hp.mono hp').T.notMem (by omega))
  intro x hx
  by_contra hbad
  obtain ⟨Q, hq, hQ, hh⟩ := h.exceptional hp he ht hx hbad
  have hx' := he _ hx
  have hnQ : x ∉ Q := (hp.mono hq).notMem (by omega)
  rw [card_insert_of_notMem hnQ] at hQ
  have hsingle : H ⊆ {Q.sum id} := by
    intro z hz
    have hd := (hp.mono hp').V _ (hsub hz)
    have hi := (mem_V_insert_even (hp.mono hq) hx' (by omega : 2 ∣ z)).mp (hh hz)
    rwa [V_four (by omega : Q.card = 4)] at hi
  have hle := card_le_card hsingle
  rw [card_singleton] at hle
  omega

/-- Same-parity targets are ruled out first by a triple and a total, then
by simultaneous avoidance of two triples if the larger side is unusually large. -/
theorem not_same (h : Mixed (U ∪ E) t H)
    (hp : residue U p 2) (he : residue E (p+1) 2) (hu : 6 ≤ U.card)
    (hE : E.Nonempty) (hH : H.Nonempty) (hsize : 14 ≤ U.card + E.card + H.card) :
    ¬ 2 ∣ t-p := by
  intro ht
  obtain ⟨x, hx⟩ := hE
  have hodd (v : ℤ) (hv : v ∈ H) : ¬2 ∣ v := by
    intro heven
    obtain ⟨Q, hq, hc, hb, ht', hv'⟩ := selectA U hu t v
    have hi := h.force_V hp he ht hq hc hb ht' hx hv
    rw [mem_V_insert_even (hp.mono hq) (he _ hx) heven, V_four hc, mem_singleton] at hi
    exact hv' hi.symm
  obtain ⟨Q, hq, hc, hb, hmiss, _⟩ := selectA U hu t 0
  have hsub : H-E ⊆ sums 3 Q := by
    intro z hz
    obtain ⟨v, hv, y, hy, rfl⟩ := mem_sub.mp hz
    exact (mem_V_insert_odd (hp.mono hq) (he _ hy) (hodd v hv)).mp
      (h.force_V hp he ht hq hc hb hmiss hy hv)
  have hle := card_le_card hsub
  rw [card_sums_pred (k := 3) hc, hc] at hle
  have hlow := card_sub_lower hH (show E.Nonempty from ⟨x, hx⟩)
  obtain ⟨v, hv⟩ := hH
  obtain ⟨R, hr, hc', hb', hm, hn⟩ := selectTwoTriples U (by omega) t (v-x)
  exact hn ((mem_V_insert_odd (hp.mono hr) (he _ hx) (hodd v hv)).mp
    (h.force_V hp he ht hr hc' hb' hm hx hv))

theorem parity (h : Mixed (U ∪ E) t H)
    (hp : residue U p 2) (he : residue E (p+1) 2) (hu : 6 ≤ U.card)
    (hE : E.Nonempty) (hH : H.Nonempty) (hsize : 14 ≤ U.card + E.card + H.card) :
    2 ∣ t-(p+1) ∧ E.card ≤ 5 := by
  have hnot := h.not_same hp he hu hE hH hsize
  have hpar : 2 ∣ t-(p+1) := by omega
  refine ⟨hpar, ?_⟩
  by_contra! hn
  rw [union_comm] at h
  exact h.not_same he hp.add_two hn (card_pos.mp (by omega)) hH (by omega) hpar

/-- In the remaining small splits at least four different bad W-targets
would be forced on a set of size seven or eight. -/
theorem impossible
    (h7 : ∀ {R K : ZS}, 7 ≤ R.card → (∀ w ∈ K, ∃ b : ℤ, Bad R w b) → K.card ≤ 3)
    (h : Mixed S t H) (hs : 12 ≤ S.card) (hn : 1 ≤ H.card)
    (hsize : 17 ≤ S.card + H.card) : False := by
  obtain ⟨s, _⟩ := split_exists S (by omega)
  obtain ⟨u, M, _, hc, hm⟩ := h.normalize s
    (avoid_witness (card_pos.mp hn) (selectV S (by omega)))
  have hsum := s.card
  have hle := s.large
  have hM : M.Nonempty := card_pos.mp (by omega)
  obtain ⟨hpar, hv⟩ := hm.parity s.left s.right (by omega) s.E_nonempty hM (by omega)
  have hu : s.U.card ≤ 8 := by
    by_contra! h9
    obtain ⟨v, hv⟩ := hM
    obtain ⟨P, hp, hP, hb, havoid⟩ := selectV s.U h9 v
    have hi := hm _ (hp.trans subset_union_left) hP hb
    exact havoid ((hi.resolve_left ((s.left.mono hp).T.notMem (by omega))) hv)
  have hforce : ∃ A : ZS, 4 ≤ A.card ∧ ∀ x ∈ A, Bad s.U (u-x) (u+x) := by
    by_cases h8 : 8 ≤ s.U.card
    · exact ⟨s.E, by omega, hm.all_bad s.left s.right hpar h8 (by omega)⟩
    obtain ⟨A, _, hA, hbad⟩ := hm.many_bad s.left s.right hpar (by omega)
    exact ⟨A, by omega, hbad⟩
  obtain ⟨A, hA, hb⟩ := hforce
  have hsmall := h7 (R := s.U) (K := A.image (fun x => u-x)) (by omega) (by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    exact ⟨_, hb x hx⟩)
  rw [card_image_of_injective _ sub_right_injective] at hsmall
  omega

end Mixed

/-- At size ten the only exceptional split is five plus five. At most three
common triple sums on each side give at most six targets altogether. -/
theorem mixed_five_five (hp : residue U p 2) (he : residue E (p+1) 2)
    (hu : 5 ≤ U.card) (hv : 5 ≤ E.card)
    (hl : ∀ t ∈ L, ∃ H : ZS, 5 ≤ H.card ∧ Mixed (U ∪ E) t H) :
    L.card ≤ 6 := by
  obtain ⟨A, ha, B, hb, _, hc, hpa, hpb⟩ := partition_targets L p
  have hu' : Common 4 (sums 3) U A := by
    intro Q hq hn hf t ht
    obtain ⟨H, hH, hm⟩ := hl t (ha ht)
    exact hm.common_triple hp he (hpa _ ht) hH (by omega) _ hq hn hf
  have hv' : Common 4 (sums 3) E B := by
    intro Q hq hn hf t ht
    obtain ⟨H, hH, hm⟩ := hl t (hb ht)
    rw [union_comm] at hm
    exact hm.common_triple he hp.add_two (hpb _ ht) hH (by omega) _ hq hn hf
  have h₁ := commonTripleBound hu hu'
  have h₂ := commonTripleBound hv hv'
  omega

/-- Bound a family of mixed targets under the forward congruence rule.
The target-dependent four-sum list can vary freely, with fixed size k. -/
theorem mixed_family_bound (hs : 10 ≤ S.card) (hk : 1 ≤ k)
    (hsize : 14 ≤ S.card + k) (h10 : S.card = 10 → 5 ≤ k)
    (hl : ∀ t ∈ L, ∃ H : ZS, H.card = k ∧ Mixed S t H)
    (h8 : ∀ R ⊆ L, ∀ m : ℤ, 0 < m → 8 ≤ R.card → OneClass R m → OneClass S m) :
    L.card ≤ 7 := by
  obtain ⟨s, _⟩ := split_exists S (by omega)
  obtain ⟨M, he, hc, hm⟩ := normalize_mixed_targets s hk (selectV S (by omega)) hl
  have hsum := s.card
  have hle := s.large
  by_cases hu : 6 ≤ s.U.card
  · have hr : residue M (s.p+1) 2 := by
      intro t ht
      obtain ⟨H, hH, hh⟩ := hm t ht
      exact (hh.parity s.left s.right hu s.E_nonempty (card_pos.mp (by omega)) (by omega)).1
    exact hc ▸ s.bound_targets he h8 Subset.rfl hr
  have h6 : M.card ≤ 6 := by
    apply mixed_five_five s.left s.right (by omega) (by omega)
    intro t ht
    obtain ⟨H, hH, hh⟩ := hm t ht
    exact ⟨H, by omega, hh⟩
  omega

end SevenOdd
