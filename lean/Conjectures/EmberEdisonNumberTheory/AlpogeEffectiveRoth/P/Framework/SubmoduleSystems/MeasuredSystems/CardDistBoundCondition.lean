module

public import Mathlib

@[expose] public section

namespace ArithmeticProofFramework.LatticeInfCommTheory

variable {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
  {x : α → L} {y : β → L}

def distBound_6 (x : α → L) (y : β → L) (p : α × β) : L := x p.1 ⊓ y p.2

omit [OrderBot L] [IsModularLattice L] in
theorem distBoundBound_5 (hx : Antitone x) (hy : Antitone y) {p q : α × β} (h₁ : p.1 ≤ q.1) (h₂ : p.2 ≤ q.2) :
    distBound_6 x y q ≤ distBound_6 x y p := inf_le_inf (hx h₁) (hy h₂)

open Classical in
noncomputable def inlConditionLeDist (a : α) (s : Finset (α × β)) : Finset (α × β) := s.image fun p => (max p.1 a, p.2)

theorem supBound_2 (hx : Antitone x) (hy : Antitone y) (s : Finset (α × β)) (a : α) :
    s.sup (distBound_6 x y) ⊓ x a ≤ (inlConditionLeDist a s).sup (distBound_6 x y) := by
  classical
  set R := (inlConditionLeDist a s).sup (distBound_6 x y)
  have hR : ∀ p ∈ s, distBound_6 x y (max p.1 a, p.2) ≤ R := fun p hp => Finset.le_sup (Finset.mem_image_of_mem _ hp)
  have hlowImpl : ∀ p ∈ s, a ≤ p.1 → distBound_6 x y p ≤ R := fun p hp h => by
    have := hR p hp
    rwa [max_eq_left h] at this
  have hRLeA : R ≤ x a := Finset.sup_le fun q hq => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact inf_le_of_left_le (hx (le_max_right ..))
  rcases (s.filter fun p => p.1 < a).eq_empty_or_nonempty with h | h
  · exact inf_le_of_left_le (Finset.sup_le fun p hp => hlowImpl p hp (not_lt.1 (Finset.filter_eq_empty_iff.1 h hp)))
  obtain ⟨p₀, hp₀, hminImpl⟩ := Finset.exists_min_image _ Prod.snd h
  rw [Finset.mem_filter] at hp₀
  have hs : s.sup (distBound_6 x y) ≤ R ⊔ y p₀.2 := Finset.sup_le fun p hp => by
    rcases le_or_gt a p.1 with h | h
    · exact le_sup_of_le_left (hlowImpl p hp h)
    · exact le_sup_of_le_right (inf_le_of_right_le (hy (hminImpl p (Finset.mem_filter.2 ⟨hp, h⟩))))
  calc s.sup (distBound_6 x y) ⊓ x a ≤ (R ⊔ y p₀.2) ⊓ x a := inf_le_inf_right _ hs
    _ = R ⊔ y p₀.2 ⊓ x a := sup_inf_assoc_of_le _ hRLeA
    _ ≤ R := sup_le le_rfl <| le_trans (by rw [max_eq_right hp₀.2.le, inf_comm]; rfl) (hR p₀ hp₀.1)

def CardDistBoundCondition (x : α → L) (y : β → L) (z : L) (n : ℕ) : Prop :=
  ∀ s t : Finset (α × β), s.card + t.card ≤ n → (∀ p ∈ s, ∀ q ∈ t, distBound_6 x y p ⊓ distBound_6 x y q ≤ z) →
    s.sup (distBound_6 x y) ⊓ t.sup (distBound_6 x y) ≤ z

variable {z : L} {n : ℕ}

omit [LinearOrder α] [LinearOrder β] in
theorem supLeZ (ih : CardDistBoundCondition x y z n) {s t : Finset (α × β)} (hn : s.card + t.card ≤ n + 1)
    (H : ∀ p ∈ s, ∀ q ∈ t, distBound_6 x y p ⊓ distBound_6 x y q ≤ z) {u v : α × β} (hu : u ∈ s) (hvImpl : v ∈ t)
    (huv : distBound_6 x y v ≤ distBound_6 x y u) : s.sup (distBound_6 x y) ⊓ t.sup (distBound_6 x y) ≤ z := by
  classical
  have hcard := Finset.card_erase_add_one hvImpl
  rw [← Finset.insert_erase hvImpl, Finset.sup_insert, inf_comm, sup_inf_assoc_of_le _ (huv.trans (Finset.le_sup hu)),
    inf_comm]
  exact sup_le ((le_inf huv le_rfl).trans (H u hu v hvImpl))
    (ih s _ (by omega) fun p hp q hq => H p hp q (Finset.mem_of_mem_erase hq))

theorem supLeZ_2 (hx : Antitone x) (hy : Antitone y) (ih : CardDistBoundCondition x y z n) {s t : Finset (α × β)}
    (hn : s.card + t.card ≤ n + 1) (H : ∀ p ∈ s, ∀ q ∈ t, distBound_6 x y p ⊓ distBound_6 x y q ≤ z) {u v : α × β}
    (hu : u ∈ s) (hvImpl : v ∈ t) (huv : u.1 ≤ v.1) (hminImpl : ∀ q ∈ t, v.1 ≤ q.1) :
    s.sup (distBound_6 x y) ⊓ t.sup (distBound_6 x y) ≤ z := by
  classical
  have ht : t.sup (distBound_6 x y) ≤ x v.1 := Finset.sup_le fun q hq => inf_le_of_left_le (hx (hminImpl q hq))
  have hSupIdentity : s.sup (distBound_6 x y) ⊓ t.sup (distBound_6 x y) ≤ (inlConditionLeDist v.1 s).sup (distBound_6 x y) ⊓ t.sup (distBound_6 x y) :=
    le_inf ((inf_le_inf_left _ ht).trans (supBound_2 hx hy s v.1)) inf_le_right
  have hcard : (inlConditionLeDist v.1 s).card ≤ s.card := Finset.card_image_le
  have H' : ∀ p ∈ inlConditionLeDist v.1 s, ∀ q ∈ t, distBound_6 x y p ⊓ distBound_6 x y q ≤ z := fun p' hp' q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    exact (inf_le_inf_right _ (inf_le_inf_right _ (hx (le_max_left ..)))).trans (H p hp q hq)
  have hu' : (v.1, u.2) ∈ inlConditionLeDist v.1 s := Finset.mem_image.2 ⟨u, hu, by rw [max_eq_right huv]⟩
  refine hSupIdentity.trans ?_
  rcases le_total u.2 v.2 with h | h
  · exact supLeZ ih (by omega) H' hu' hvImpl (distBoundBound_5 hx hy le_rfl h)
  · rw [inf_comm]
    exact supLeZ ih (by omega) (fun q hq p hp => (inf_comm ..).le.trans (H' p hp q hq)) hvImpl hu'
      (distBoundBound_5 hx hy le_rfl h)

theorem cardEqZeroCard (hx : Antitone x) (hy : Antitone y) (z : L) (n : ℕ) : CardDistBoundCondition x y z n := by
  induction n with
  | zero =>
    intro s t hn _
    rw [Finset.card_eq_zero.1 (show s.card = 0 by omega), Finset.sup_empty, bot_inf_eq]
    exact bot_le
  | succ n ih =>
    intro s t hn H
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    obtain ⟨u, hu, hExistsMinImage_4⟩ := s.exists_min_image Prod.fst hs
    obtain ⟨v, hvImpl, hTrivSqZeroExt_5⟩ := t.exists_min_image Prod.fst ht
    rcases le_total u.1 v.1 with h | h
    · exact supLeZ_2 hx hy ih hn H hu hvImpl h hTrivSqZeroExt_5
    · rw [inf_comm]
      exact supLeZ_2 hx hy ih (by omega) (fun q hq p hp => (inf_comm ..).le.trans (H p hp q hq)) hvImpl hu h hExistsMinImage_4

omit [OrderBot L] [IsModularLattice L] in
theorem distBoundEqMax (hx : Antitone x) (hy : Antitone y) (p q : α × β) :
    distBound_6 x y p ⊓ distBound_6 x y q = x (max p.1 q.1) ⊓ y (max p.2 q.2) := by
  rw [hx.map_sup, hy.map_sup, distBound_6, distBound_6, inf_inf_inf_comm]

theorem supIdentity_12 (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := by
  simp only [← distBoundEqMax hx hy]
  refine le_antisymm (cardEqZeroCard hx hy _ _ s t le_rfl fun p hp q hq => ?_) (Finset.sup_le fun q hq => ?_)
  · exact Finset.le_sup (f := fun q : (α × β) × α × β => distBound_6 x y q.1 ⊓ distBound_6 x y q.2)
      (Finset.mk_mem_product hp hq)
  · rw [Finset.mem_product] at hq
    exact inf_le_inf (Finset.le_sup (f := distBound_6 x y) hq.1) (Finset.le_sup (f := distBound_6 x y) hq.2)

end ArithmeticProofFramework.LatticeInfCommTheory
