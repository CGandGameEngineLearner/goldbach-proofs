import Conjectures.TriangleLogSaving.Ra01.Chunk

/-! Two successive hypergeometric splits. The computations only need
the sizes of two neighbor sets and their intersection. -/
namespace RAOne.Table
open Finset

variable {α : Type} [DecidableEq α]

lemma join {R I X Y : Finset α} (hx : X ⊆ R ∩ I) (hy : Y ⊆ R \ I) :
    Disjoint X Y ∧ (X ∪ Y) ∩ I = X ∧ (X ∪ Y) \ I = Y := by
  have hu (a) (ha : a ∈ X) := (mem_inter.mp (hx ha)).2
  have hv (a) (ha : a ∈ Y) := (mem_sdiff.mp (hy ha)).2
  refine ⟨disjoint_left.mpr (fun {_} ha hb => hv _ hb (hu _ ha)), ?_, ?_⟩
  · ext a
    simp only [mem_inter, mem_union]
    exact ⟨fun h => h.1.resolve_right (fun hb => hv _ hb h.2),
      fun ha => ⟨.inl ha,hu _ ha⟩⟩
  · ext a
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_left (fun ha => h.2 (hu _ ha)),
      fun hb => ⟨.inr hb,hv _ hb⟩⟩

lemma sum_split (R I : Finset α) (k : ℕ) (F : Finset α → ℕ) :
    ∑ S ∈ R.powersetCard k, F S =
    ∑ x ∈ range (k+1), ∑ X ∈ (R ∩ I).powersetCard x,
      ∑ Y ∈ (R \ I).powersetCard (k-x), F (X ∪ Y) := by
  have hm : ∀ S ∈ R.powersetCard k, (S ∩ I).card ∈ range (k+1) := by
    intro S hS
    rw [mem_range, ← (mem_powersetCard.mp hS).2]
    exact Nat.lt_succ_of_le (card_le_card inter_subset_left)
  rw [← sum_fiberwise_of_maps_to (g := fun S => (S ∩ I).card) hm]
  refine sum_congr rfl ?_
  intro x hx
  have hx' := mem_range.mp hx
  rw [← sum_product _ _ (fun p => F (p.1 ∪ p.2))]
  refine sum_bij' (fun S _ => (S ∩ I, S \ I)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h1,h2⟩ := mem_filter.mp hS
    obtain ⟨h3,h4⟩ := mem_powersetCard.mp h1
    have h5 := card_inter_add_card_sdiff S I
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_inter h3 Subset.rfl,h2⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff h3 Subset.rfl,?_⟩⟩
    change (S ∩ I).card = x at h2
    change (S \ I).card = k-x
    omega
  · rintro ⟨X,Y⟩ h
    obtain ⟨hX,hY⟩ := mem_product.mp h
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp hX
    obtain ⟨h3,h4⟩ := mem_powersetCard.mp hY
    obtain ⟨h5,h6,_⟩ := join h1 h3
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (h1.trans inter_subset_left)
      (h3.trans sdiff_subset),?_⟩,?_⟩
    · rw [card_union_of_disjoint h5, h2, h4]
      omega
    · exact (congrArg Finset.card h6).trans h2
  · intro S _
    ext a
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · rintro ⟨X,Y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨_,h₁,h₂⟩ := join (mem_powersetCard.mp hx).1 (mem_powersetCard.mp hy).1
    exact Prod.ext h₁ h₂
  · intro S _
    apply congrArg F
    ext a
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto

lemma bin_eq (a b : ℕ) : bin a b = a.choose b := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

lemma sum_block (R I : Finset α) (k : ℕ) (flag : Bool) :
    ∑ S ∈ R.powersetCard k, mark flag (S ∩ I).card * word (S ∩ I).card =
    block flag (R ∩ I).card (R.card-(R ∩ I).card) k := by
  rw [sum_split R I, block, fold_range]
  refine sum_congr rfl ?_
  intro x _
  have he : (R \ I).card = R.card - (R ∩ I).card := by
    have := card_inter_add_card_sdiff R I
    omega
  simp_rw [bin_eq, ← he]
  have aux X (hX : X ∈ (R ∩ I).powersetCard x) :
      ∑ Y ∈ (R \ I).powersetCard (k-x), mark flag ((X ∪ Y) ∩ I).card * word ((X ∪ Y) ∩ I).card =
      (R \ I).card.choose (k-x) * (mark flag x * word x) := by
    obtain ⟨h1,h2⟩ := mem_powersetCard.mp hX
    rw [← card_powersetCard, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro Y hY
    rw [(join h1 (mem_powersetCard.mp hY).1).2.1, h2]
  rw [sum_congr rfl aux, sum_const, card_powersetCard, smul_eq_mul]
  ring

end RAOne.Table
