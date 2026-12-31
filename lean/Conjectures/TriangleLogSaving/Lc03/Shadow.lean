import Mathlib

open Finset
namespace BoolLC

variable {α : Type} [DecidableEq α]

private def loadAt (D : Finset (Finset α)) (f : Finset α → Finset α) (X : Finset α) :=
  (D.filter fun A => f A ⊆ X).card

private def above (P : Finset α) (t : ℕ) (A : Finset α) :=
  ((P.powersetCard (t+1)).filter (A ⊆ ·)).card

private lemma above_eq {P A : Finset α} {t : ℕ} (ha : A ∈ P.powersetCard t) :
    above P t A = P.card - t := by
  obtain ⟨hs, he⟩ := mem_powersetCard.mp ha
  unfold above
  rw [card_filter_powersetCard_subset A P _ hs (by omega), he]
  simp

private lemma totalLoad (P : Finset α) (t : ℕ) (D : Finset (Finset α))
    (f : Finset α → Finset α) (hf : ∀ A ∈ D, f A ∈ P.powersetCard t) :
    ∑ X ∈ P.powersetCard (t+1), loadAt D f X = D.card * (P.card - t) := by
  unfold loadAt
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _A ∈ D, (P.card - t) := by
      refine sum_congr rfl fun A ha => ?_
      rw [← card_filter]
      exact above_eq (hf A ha)
    _ = _ := by simp

private lemma squareLoad (P : Finset α) (t : ℕ) (D : Finset (Finset α))
    (f : Finset α → Finset α) :
    ∑ X ∈ P.powersetCard (t+1), (loadAt D f X)^2 =
      ∑ A ∈ D, ∑ B ∈ D, above P t (f A ∪ f B) := by
  unfold loadAt above
  simp only [card_filter, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ => sum_congr rfl fun X _ => ?_
  simp [union_subset_iff, mul_ite, ite_and]

private lemma unequalAbove {P A B : Finset α} {t : ℕ}
    (ha : A ∈ P.powersetCard t) (hb : B ∈ P.powersetCard t) (hne : A ≠ B) :
    above P t (A ∪ B) = if (A ∪ B).card ≤ t+1 then 1 else 0 := by
  obtain ⟨has, hae⟩ := mem_powersetCard.mp ha
  obtain ⟨hbs, hbe⟩ := mem_powersetCard.mp hb
  have hu : A ∪ B ⊆ P := union_subset has hbs
  have hl : t < (A ∪ B).card := by
    by_contra! h
    have e := eq_of_subset_of_card_le (subset_union_left (s₂ := B) (s₁ := A)) (by omega)
    have d := eq_of_subset_of_card_le (subset_union_right (s₂ := B) (s₁ := A)) (by omega)
    exact hne (e.trans d.symm)
  unfold above
  split
  · rename_i h
    rw [card_filter_powersetCard_subset _ _ _ hu h, show (A ∪ B).card = t+1 by omega]
    simp
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨hm, hs⟩ := mem_filter.mp hx
    have := (mem_powersetCard.mp hm).2
    have := card_le_card hs
    omega

private lemma compareLoad (P N : Finset α) (t : ℕ)
    (D : Finset (Finset α)) (b : Finset α → Finset α)
    (hs : D ⊆ N.powersetCard t)
    (hb : ∀ A ∈ D, b A ∈ P.powersetCard t)
    (hi : Set.InjOn b D)
    (hc : ∀ A ∈ D, ∀ B ∈ D, (A ∩ B).card ≤ (b A ∩ b B).card)
    (ht : t ≤ N.card) (hd : N.card + 4 ≤ P.card) :
    (∑ X ∈ N.powersetCard (t+1), (loadAt D id X)^2) + D.card * (P.card - N.card) ≤
      ∑ X ∈ P.powersetCard (t+1), (loadAt D b X)^2 := by
  rw [squareLoad, squareLoad, ← Nat.nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun A ha => ?_
  have e : P.card - N.card = ∑ B ∈ D, if A = B then P.card - N.card else 0 := by
    simp [ha]
  rw [e, ← sum_add_distrib]
  refine sum_le_sum fun B hb' => ?_
  by_cases he : A = B
  · subst B
    simp only [id_eq, union_idempotent, ite_true, above_eq (hs ha), above_eq (hb A ha)]
    omega
  · simp only [id_eq, ite_eq_right he, add_zero]
    rw [unequalAbove (hs ha) (hs hb') he,
      unequalAbove (hb A ha) (hb B hb') (fun h => he (hi ha hb' h))]
    have h := hc A ha B hb'
    have u := card_union_add_card_inter A B
    have v := card_union_add_card_inter (b A) (b B)
    rw [(mem_powersetCard.mp (hs ha)).2, (mem_powersetCard.mp (hs hb')).2] at u
    rw [(mem_powersetCard.mp (hb A ha)).2, (mem_powersetCard.mp (hb B hb')).2] at v
    split_ifs <;> omega

private lemma lowerLoad (N : Finset α) (t : ℕ) (D : Finset (Finset α))
    (hs : D ⊆ N.powersetCard t) :
    (2*t+1) * (D.card * (N.card - t)) ≤
      (∑ X ∈ N.powersetCard (t+1), (loadAt D id X)^2) +
      N.card.choose (t+1) * (t*(t+1)) := by
  rw [← totalLoad N t D id (fun _ h => hs h), ← card_powersetCard,
    mul_sum, ← Nat.nsmul_eq_mul (N.powersetCard (t+1)).card, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  let k := loadAt D id X
  change (2*t+1)*k ≤ k^2 + t*(t+1)
  rcases Nat.lt_or_ge t k with h | h
  · have h1 : t+1 ≤ k := h
    have h2 : t ≤ k := by omega
    nlinarith
  · have h1 : k ≤ t+1 := by omega
    nlinarith

private lemma upperLoad (P : Finset α) (t : ℕ) (D : Finset (Finset α))
    (b : Finset α → Finset α)
    (hb : ∀ A ∈ D, b A ∈ P.powersetCard t)
    (hi : Set.InjOn b D) :
    (∑ X ∈ P.powersetCard (t+1), (loadAt D b X)^2) +
      ((P.powersetCard (t+1)).filter fun X => ∃ A ∈ D, b A ⊆ X).card * (t+1) ≤
      (t+2) * (D.card * (P.card - t)) := by
  rw [← totalLoad P t D b hb, card_filter, sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun X hx => ?_
  have he := (mem_powersetCard.mp hx).2
  let E := D.filter fun A => b A ⊆ X
  change E.card^2 + _ ≤ (t+2) * E.card
  split
  · rename_i h
    obtain ⟨A, ha, hx'⟩ := h
    have hpos : 1 ≤ E.card := card_pos.mpr ⟨A, mem_filter.mpr ⟨ha, hx'⟩⟩
    have hle : E.card ≤ t+1 := by
      have sub : E.image b ⊆ X.powersetCard t := by
        intro Y hy
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hy
        obtain ⟨hD, hX⟩ := mem_filter.mp hB
        exact mem_powersetCard.mpr ⟨hX, (mem_powersetCard.mp (hb B hD)).2⟩
      have H := card_le_card sub
      rw [card_image_of_injOn (hi.mono (show (E : Set (Finset α)) ⊆ D from
        fun _ h => (mem_filter.mp h).1)), card_powersetCard, he, Nat.choose_succ_self_right] at H
      exact H
    nlinarith
  · rename_i h
    have hem : E = ∅ := eq_empty_of_forall_notMem fun A ha =>
      h ⟨A, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
    simp [hem]

private lemma shadowNumbers (n p t d s a b : ℕ) (ht : t ≤ n)
    (hd : n + 4 ≤ p) (hn : n ≤ 9) (hdc : d ≤ n.choose t)
    (hl : (2*t+1) * (d * (n - t)) ≤ a + n.choose (t+1) * (t*(t+1)))
    (hu : b + s * (t+1) ≤ (t+2) * (d * (p - t)))
    (hc : a + d * (p - n) ≤ b) :
    s ≤ (p-n) * n.choose t + n.choose (t+1) := by
  have h₁ : t*(n-t) ≤ (n-t) + (t+1)*(p-n) := by
    have h₂ : (t+1)*4 ≤ (t+1)*(p-n) := Nat.mul_le_mul_left _ (by omega)
    by_cases hz : t = 0
    · simp [hz]
    have h₃ : n-t+t ≤ 9 := by omega
    have h₄ : 1 ≤ t := by omega
    have h₅ : 6*t ≤ t*t+9 := by nlinarith [sq_nonneg ((t:ℤ)-3)]
    nlinarith only [h₂, h₃, h₄, h₅]
  have h₃ := Nat.mul_le_mul_left (n.choose t - d) h₁
  have h₄ := Nat.choose_succ_right_eq n t
  rw [show p-t = (p-n)+(n-t) by omega] at hu
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t+1 by omega)
  linarith only [hl, hu, hc, h₃, h₄, congrArg (fun x => x*t) h₄,
    congrArg (fun x => x*(t*(n-t))) (Nat.sub_add_cancel hdc),
    congrArg (fun x => x*((n-t)+(t+1)*(p-n))) (Nat.sub_add_cancel hdc)]

theorem shadow {α : Type} [DecidableEq α] (P N : Finset α) (t : ℕ)
    (D : Finset (Finset α)) (b : Finset α → Finset α)
    (hs : D ⊆ N.powersetCard t)
    (hb : ∀ A ∈ D, b A ∈ P.powersetCard t)
    (hi : Set.InjOn b D)
    (hc : ∀ A ∈ D, ∀ B ∈ D, (A ∩ B).card ≤ (b A ∩ b B).card)
    (ht : t ≤ N.card) (hd : N.card + 4 ≤ P.card) (hn : N.card ≤ 9) :
    ((P.powersetCard (t+1)).filter fun X => ∃ A ∈ D, b A ⊆ X).card ≤
      (P.card - N.card) * N.card.choose t + N.card.choose (t+1) := by
  have hdc := card_le_card hs
  rw [card_powersetCard] at hdc
  exact shadowNumbers _ _ _ _ _ _ _ ht hd hn hdc (lowerLoad N t D hs)
    (upperLoad P t D b hb hi) (compareLoad P N t D b hs hb hi hc ht hd)

end BoolLC
