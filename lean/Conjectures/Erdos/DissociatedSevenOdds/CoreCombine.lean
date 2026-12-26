import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CoreEight
import Conjectures.Erdos.DissociatedSevenOdds.CoreMixed
import Conjectures.Erdos.DissociatedSevenOdds.CoreLast
import Conjectures.Erdos.DissociatedSevenOdds.CountT
import Conjectures.Erdos.DissociatedSevenOdds.Count

/-! Combining the four residue classes. This file isolates the cardinality
argument from the derivation of its residue-class hypotheses. -/

namespace SevenOdd.ClassBound

open Finset
open scoped Pointwise

variable {A B C D X Y Z : ZS}

/-- Every large congruent part of X forces congruence of Y. -/
def Forward (X Y : ZS) : Prop :=
  3 ≤ Y.card →
    ∀ R ⊆ X, ∀ m : ℤ, 0 < m → 8 ≤ R.card → OneClass R m → OneClass Y m

/-- Conversely, all but the common-target allowance are congruent in X. -/
def Reverse (X Y : ZS) : Prop :=
  9 ≤ Y.card → ∀ m : ℤ, 0 < m → OneClass Y m →
    ∃ R ⊆ X, X.card ≤ R.card + f Y.card ∧ OneClass R m

/-- Choose five points in X and one outsider each from Z and Y. -/
def FiveRule (X Y Z : ZS) : Prop :=
  ∀ P ⊆ X, P.card = 5 → BF P → ∀ z ∈ Z, ∀ y ∈ Y, -y ∈ T P ∨ y-z ∈ V P

theorem FiveRule.family (h : FiveRule X Y Z) :
    ∀ t ∈ -Y, ∃ H : ZS, H.card = Z.card ∧ Mixed X t H := by
  intro t ht
  obtain ⟨y, hy, rfl⟩ := mem_neg.mp ht
  refine ⟨Z.image (fun z => y-z), card_image_of_injective _ sub_right_injective, ?_⟩
  intro P hp hc hb
  by_cases hh : -y ∈ T P
  · exact Or.inl hh
  right
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  exact (h P hp hc hb u hu y hy).resolve_left hh

theorem FiveRule.common (h : FiveRule X Y Z) (hz : 6 ≤ Z.card) :
    Common 5 T X (-Y) := by
  intro P hp hc hb t ht
  obtain ⟨H, ch, hm⟩ := h.family t ht
  refine (hm P hp hc hb).resolve_right ?_
  intro hsub
  have hle := card_le_card hsub
  rw [card_V_five hc, ch] at hle
  omega

private theorem no_five_sum_target (hx : 15 ≤ X.card) (h : Common 6 (sums 5) X Y) :
    Y.card = 0 := by
  by_contra! hne
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨P, hp, hc, hb, hmiss⟩ := selectFiveSum X hx y
  exact hmiss (h P hp hc hb hy)

private theorem f_small (n : ℕ) : f n ≤ 7 := by
  unfold f
  split_ifs <;> omega

private theorem f_total {n : ℕ} (h₁ : 9 ≤ n) (h₂ : n ≤ 14) : n + f n ≤ 16 := by
  unfold f
  split_ifs <;> omega

private theorem sizes_positive {a b c d : ℕ}
    (ha : 9 ≤ a) (ha' : a ≤ 11) (hc : c ≤ 8) (hb : b ≤ f a) (hb' : b ≤ 5)
    (hn : a+b+c+d = 33) :
    10 ≤ d ∧ 14 ≤ d+b ∧ (d = 10 → 5 ≤ b) := by
  unfold f at hb
  split_ifs at hb <;> omega

section Targets

variable
  (boundH : ∀ {S L : ZS}, 6 ≤ S.card → (∀ w ∈ L, ∃ h : ℤ, Bad S w h) →
    L.card ≤ (if S.card = 6 then 6 else if S.card = 7 then 3 else
      if S.card = 8 then 1 else 0))
  (boundFive : ∀ {S L : ZS} {p : ℤ}, S.card = 5 → residue S p 2 →
    (∀ w ∈ L, ∃ t x : ℤ, 2 ∣ t-(p+1) ∧ 2 ∣ x-(p+1) ∧
        w = t-x ∧ Bad S w (t+x)) → L.card ≤ (sums 2 S).card)

include boundH in
private theorem no_bad (S : ZS) (hs : 9 ≤ S.card) (w h : ℤ) : ¬ Bad S w h := by
  intro hb
  have hle := boundH (S := S) (L := {w}) (by omega) (by
    intro v hv
    rw [mem_singleton] at hv
    exact ⟨h, hv.symm ▸ hb⟩)
  rw [card_singleton] at hle
  split_ifs at hle <;> omega

include boundH in
private theorem bad_six {S L : ZS} (hs : 6 ≤ S.card)
    (hb : ∀ w ∈ L, ∃ h : ℤ, Bad S w h) :
    L.card ≤ if S.card = 6 then 6 else 3 := by
  have hle := boundH hs hb
  split_ifs at * <;> omega

include boundH in
private theorem bad_seven {S L : ZS} (hs : 7 ≤ S.card)
    (hb : ∀ w ∈ L, ∃ h : ℤ, Bad S w h) : L.card ≤ 3 := by
  have hle := boundH (by omega : 6 ≤ S.card) hb
  split_ifs at hle <;> omega

include boundH in
private theorem large_majority (ha : 12 ≤ A.card) (hc : 0 < C.card)
    (hl : 17 ≤ A.card + C.card) (h : FiveRule A B C) : B.card = 0 := by
  by_contra! hB
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hB)
  obtain ⟨H, hh, hm⟩ := h.family (-y) (mem_neg.mpr ⟨y, hy, rfl⟩)
  exact hm.impossible (bad_seven boundH) ha (by omega) (by omega)

include boundH boundFive in
private theorem direct_bound (hx : 9 ≤ X.card) (hz : 6 ≤ Z.card) (h : FiveRule X Y Z) :
    Y.card ≤ f X.card := by
  have hle := commonT_of_H boundH boundFive hx (h.common hz)
  rwa [card_neg] at hle

include boundH boundFive in
private theorem positive_case (ha : 9 ≤ A.card) (ha' : A.card ≤ 11)
    (hc : C.card ≤ 8) (hl : 17 ≤ A.card+C.card)
    (hn : A.card+B.card+C.card+D.card = 33) (hb : 0 < B.card)
    (hAD : Forward A D) (hABC : FiveRule A B C) (hDAB : FiveRule D A B) :
    False := by
  have hB := direct_bound boundH boundFive ha (by omega) hABC
  have hd : 9 ≤ D.card := by
    have := f_total ha (by omega)
    omega
  have hB' : B.card ≤ 5 := by
    by_contra! h6
    have := (direct_bound boundH boundFive hd h6 hDAB).trans (f_small _)
    omega
  obtain ⟨hd', hs, h10⟩ := sizes_positive ha ha' hc hB hB' hn
  have hlim := mixed_family_bound hd' hb hs h10 hDAB.family
    (neg_forward (hAD (by omega)))
  rw [card_neg] at hlim
  omega

include boundH boundFive in
/-- The four classes cannot have the prescribed total size once the
one- and two-outsider constraints hold. -/
theorem impossible
    (ha : C.card ≤ A.card) (hl : 17 ≤ A.card + C.card) (hne : 0 < B.card + D.card)
    (hn : A.card + B.card + C.card + D.card = 33)
    (h16 : OneClass D 16) (hAC : ∀ y ∈ A, ∀ x ∈ C, ¬16 ∣ x-y)
    (hBA : Forward B A) (hAD : Forward A D) (hDC : Forward D C) (hDA : Reverse A D)
    (hAB6 : Common 6 T A (-B))
    (hAD6 : Common 6 (sums 5) A D) (hDC6 : Common 6 (sums 5) D C)
    (hABC : FiveRule A B C) (hCDA : FiveRule C D A) (hDAB : FiveRule D A B)
    (hACD : ∀ P ⊆ A, P.card = 5 → BF P → ∀ x ∈ C, ∀ z ∈ D,
      -z-x ∈ W P ∨ x-z ∈ V P ∨ z = P.sum id) : False := by
  have ha9 : 9 ≤ A.card := by omega
  by_cases hc : C.card = 0
  · have hd := no_five_sum_target (by omega : 15 ≤ A.card) hAD6
    have hnb : B.Nonempty := card_pos.mp (by omega)
    have hlim := Common.six_bound selectV (no_bad boundH) commonW
      (commonT_limits boundH boundFive) hAB6 (by omega) hnb.neg
      (neg_forward (hBA (by omega)))
    rw [card_neg] at hlim
    omega
  have hd14 : D.card ≤ 14 := by
    by_contra! h
    exact hc (no_five_sum_target h hDC6)
  have h12 (h : 12 ≤ A.card) : B.card = 0 :=
    large_majority boundH h (by omega) hl hABC
  have ha14 : A.card ≤ 14 := by
    by_contra! h
    have := no_five_sum_target h hAD6
    omega
  have hc8 : C.card ≤ 8 := by
    by_contra! h9
    have hd := direct_bound boundH boundFive h9 (by omega) hCDA
    have hcd := f_total h9 (by omega)
    by_cases h : 12 ≤ A.card
    · have := h12 h
      omega
    have hb := direct_bound boundH boundFive ha9 (by omega) hABC
    have hab := f_total ha9 ha14
    omega
  by_cases hb : 0 < B.card
  · exact positive_case boundH boundFive ha9 (by omega) hc8 hl hn hb hAD hABC hDAB
  have hd11 : 11 ≤ D.card := by omega
  by_cases ha12 : 12 ≤ A.card
  · have rev : ∀ m : ℤ, 0 < m → OneClass D m →
        ∃ R ⊆ A, A.card ≤ R.card + (if D.card = 11 then 2 else 0) ∧ OneClass R m := by
      intro m hm hd
      have hh := hDA (by omega) m hm hd
      have hf : f D.card = if D.card = 11 then 2 else 0 := by
        unfold f
        split_ifs <;> omega
      rwa [hf] at hh
    exact last_mixed_impossible (bad_six boundH) ha12 ha14 hc8 hd14 (by omega)
      h16 hAC (hAD (by omega)) (fun m hm => hDC (by omega) D Subset.rfl m hm (by omega))
      rev hACD
  have ht := hCDA.common (by omega)
  have hlim := ht.five_bound_thirteen (by omega) (neg_forward (hDC (by omega)))
  rw [card_neg] at hlim
  omega

end Targets

end SevenOdd.ClassBound
