import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CoreLower

/-! A second parity split bounds the exceptional W-targets of a large set.
This is the pure case of the four residue classes, with the selection and
small-cardinality bounds kept as explicit hypotheses. -/

namespace SevenOdd

open Finset
open scoped Pointwise

variable {S U E L M : ZS} {w h p m : ℤ}

theorem OneClass.neg (hc : OneClass S m) : OneClass (-S) m := by
  intro x hx y hy
  obtain ⟨u, hu, rfl⟩ := mem_neg.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_neg.mp hy
  rw [neg_sub_neg]
  exact hc _ hv _ hu

/-- A large homogeneous part of a target list would double the split modulus. -/
theorem Split.bound_targets (s : Split S) {a p : ℤ}
    (hL : L = affine a s.m M)
    (h8 : ∀ R ⊆ L, ∀ m : ℤ, 0 < m → 8 ≤ R.card → OneClass R m → OneClass S m)
    {R : ZS} (hR : R ⊆ M) (hp : SevenOdd.residue R p 2) : R.card ≤ 7 := by
  by_contra! hn
  have hsub : affine a s.m R ⊆ L := (affine_mono hR).trans hL.symm.subset
  have hl := h8 _ hsub (2*s.m) (mul_pos (by decide) s.pos)
    (by rw [card_affine s.pos.ne']; omega) (hp.oneClass.affine a s.m)
  exact s.not_oneClass hl

/-- The same condition for a list of negated neighboring entries. -/
theorem neg_forward
    (h8 : ∀ R ⊆ L, ∀ m : ℤ, 0 < m → 8 ≤ R.card → OneClass R m → OneClass S m) :
    ∀ R ⊆ -L, ∀ m : ℤ, 0 < m → 8 ≤ R.card → OneClass R m → OneClass S m := by
  intro R hr m hm hn hc
  have hr' : -R ⊆ L := by simpa only [neg_neg] using neg_subset_neg hr
  exact h8 _ hr' m hm (by rwa [card_neg]) hc.neg

section Bounds

variable
  (avoidV : ∀ S : ZS, 9 ≤ S.card → ∀ h : ℤ, ∃ P ⊆ S, P.card = 5 ∧ BF P ∧ h ∉ V P)
  (emptyH : ∀ S : ZS, 9 ≤ S.card → ∀ w h : ℤ, ¬ Bad S w h)
  (boundW : ∀ {S L : ZS}, 13 ≤ S.card → L.Nonempty → Common 5 W S L →
    S.card ≤ 16 ∧ L.card ≤ 10)
  (boundT : ∀ {S L : ZS}, 9 ≤ S.card → L.Nonempty → Common 5 T S L →
    S.card ≤ 11 ∧ S.card + L.card ≤ 16)

include avoidV emptyH in
private theorem WV_parity (hp : residue U p 2) (he : residue E (p+1) 2)
    (hu : 9 ≤ U.card) (hn : E.Nonempty)
    (hw : ∀ P ⊆ U ∪ E, P.card = 5 → BF P → w ∈ W P ∨ h ∈ V P) :
    ¬2 ∣ h ∧ E.card ≤ 4 := by
  obtain ⟨P, hP, hc, hb, hmiss⟩ := avoidV U hu h
  have hhit := (hw P (hP.trans subset_union_left) hc hb).resolve_right hmiss
  have hwe : 2 ∣ w := by
    have := (hp.mono hP).W w hhit
    omega
  have test (Q : ZS) (hq : Q ⊆ U) (hc : Q.card = 4) (hb : BF Q) (x : ℤ) (hx : x ∈ E) :
      w ∈ W Q ∨ h ∈ V (insert x Q) := by
    have hr := hp.mono hq
    have hx' := he x hx
    have hsub : insert x Q ⊆ U ∪ E := insert_subset (mem_union_right _ hx)
      (hq.trans subset_union_left)
    have hi := hw _ hsub
      (by rw [card_insert_of_notMem (hr.notMem (by omega : ¬ 2 ∣ x-p)), hc])
      (BF_insert hb hr hx')
    rwa [mem_W_insert_even hr hx' hwe] at hi
  have ho : ¬ 2 ∣ h := by
    intro h2
    obtain ⟨x, hx⟩ := hn
    apply emptyH U hu w h
    intro Q hq hc hb
    have hi := test Q hq hc hb x hx
    rwa [mem_V_insert_even (hp.mono hq) (he x hx) h2, V_four hc, mem_singleton, eq_comm] at hi
  refine ⟨ho, ?_⟩
  by_contra! hlarge
  apply emptyH U hu w h
  intro Q hq hc hb
  left
  by_contra hno
  have hsub : E ⊆ (sums 3 Q).image (fun z => h-z) := by
    intro x hx
    have hi := (test Q hq hc hb x hx).resolve_left hno
    rw [mem_V_insert_odd (hp.mono hq) (he x hx) ho] at hi
    exact mem_image.mpr ⟨_, hi, sub_sub_cancel _ _⟩
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_sums_pred (k := 3) hc, hc] at hle
  omega

include avoidV emptyH boundW in
theorem WV_bound (hs : 17 ≤ S.card) (hn : L.Nonempty)
    (hl : ∀ w ∈ L, ∃ h : ℤ, ∀ P ⊆ S, P.card = 5 → BF P → w ∈ W P ∨ h ∈ V P) :
    S.card + L.card ≤ 30 := by
  obtain ⟨s, _⟩ := split_exists S (by omega)
  obtain ⟨M, _, hc, hM⟩ := normalize_WV_targets s (avoidV S (by omega)) hl
  have hm : M.Nonempty := card_pos.mp (hc.symm ▸ card_pos.mpr hn)
  have hs' := s.card
  have hu : 9 ≤ s.U.card := by
    have := s.large
    omega
  obtain ⟨w, hw⟩ := hm
  obtain ⟨h, hh⟩ := hM w hw
  have he := (WV_parity avoidV emptyH s.left s.right hu s.E_nonempty hh).2
  have hu' : 13 ≤ s.U.card := by omega
  have hW : Common 5 W s.U M := by
    intro P hp hcard hb z hz
    obtain ⟨b, hcond⟩ := hM z hz
    have ho := (WV_parity avoidV emptyH s.left s.right hu s.E_nonempty hcond).1
    exact (hcond _ (hp.trans subset_union_left) hcard hb).resolve_right
      ((s.left.mono hp).V.notMem (by omega))
  obtain ⟨h₁, h₂⟩ := boundW hu' ⟨w, hw⟩ hW
  omega

include boundT in
private theorem side_bound (hu : U.card ≤ 16) (hl : L.card ≤ 7) (hc : Common 5 T U L) :
    U.card + L.card ≤ 16 := by
  by_cases h : 9 ≤ U.card
  · rcases L.eq_empty_or_nonempty with rfl | hn
    · simpa only [card_empty, add_zero] using hu
    · exact (boundT h hn hc).2
  omega

include avoidV emptyH boundW boundT in
/-- Pure case. The final hypothesis is the forward congruence rule on the two
neighboring classes, viewed as a constraint on the common T-targets. -/
theorem Common.six_bound (hl : Common 6 T S L) (hs : 17 ≤ S.card) (hn : L.Nonempty)
    (h8 : ∀ R ⊆ L, ∀ m : ℤ, 0 < m → 8 ≤ R.card → OneClass R m → OneClass S m) :
    S.card + L.card ≤ 32 := by
  obtain ⟨s, _⟩ := split_exists S (by omega)
  have hs' := s.card
  have hle := s.large
  have hu : 9 ≤ s.U.card := by omega
  obtain ⟨x, hx⟩ := s.E_nonempty
  have hx' := s.right x hx
  have hex : ∃ Q ⊆ S, Q.card = 6 ∧ BF Q := by
    obtain ⟨P, hp, hc, hb, _⟩ := avoidV s.U hu 0
    have hp' := s.left.mono hp
    have hP : insert x P ⊆ s.U ∪ s.E :=
      insert_subset (mem_union_right _ hx) (hp.trans subset_union_left)
    refine ⟨_, (affine_mono hP).trans s.eq.symm.subset, ?_,
      (affine_BF s.pos.ne').mpr (BF_insert hb hp' hx')⟩
    rw [card_affine s.pos.ne', card_insert_of_notMem (hp'.notMem (by omega)), hc]
  obtain ⟨M, he, hc, hM⟩ := hl.normalize_T s hex
  obtain ⟨A, hA, B, hB, _, hm, hAp, hBp⟩ := partition_targets M s.p
  have hca := s.bound_targets he h8 hA hAp
  have hcb := s.bound_targets he h8 hB hBp
  have ha : Common 5 T s.U A :=
    hM.T_same subset_union_left s.left (mem_union_right _ hx) hx' hA hAp
  by_cases hsmall : s.U.card ≤ 16
  · obtain ⟨y, hy⟩ := s.U_nonempty
    have hb : Common 5 T s.E B :=
      hM.T_same subset_union_right s.right (mem_union_left _ hy) (s.left.add_two y hy) hB hBp
    have h₁ := side_bound boundT hsmall hca ha
    have h₂ := side_bound boundT (hle.trans hsmall) hcb hb
    omega
  have ha0 : A.card = 0 := by
    by_contra! he
    have := (boundT hu (card_pos.mp (Nat.pos_of_ne_zero he)) ha).1
    omega
  have hnb : B.Nonempty := card_pos.mp (by have := card_pos.mpr hn; omega)
  have ht := hM.WV_differences subset_union_left s.left subset_union_right s.right hB hBp
  have hdiff := card_sub_lower hnb s.E_nonempty
  have hsum := WV_bound avoidV emptyH boundW (by omega) (hnb.sub s.E_nonempty) ht
  omega

end Bounds

end SevenOdd
