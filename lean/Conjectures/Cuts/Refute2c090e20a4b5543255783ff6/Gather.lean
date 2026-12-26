import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Bucket

open Finset OA09Fix
namespace OA09Search

def collect (ps : List ℕ) (f : ℕ → Out) : Out :=
  ps.foldr (fun p s => merge (f p) s) (0,0,0)

def fixedIndices := I.filter (fun i => i ∈ P ∨ (KAO.r i).card = 2)

/-- The parent of a movable row is determined by its index, so different
parents charge disjoint sets of edits. -/
private lemma apart {p : ℕ} {s : Finset ℕ} (h : p ∉ s) :
    Disjoint (mov p) (s.biUnion mov) := by
  refine disjoint_left.mpr ?_
  intro i hi hit
  obtain ⟨q,hq,hiq⟩ := mem_biUnion.mp hit
  have he : p = q := (mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hiq).2.1
  exact h (he.symm ▸ hq)

private lemma charges {r : Table} {s t : Finset ℕ} (hd : Disjoint s t) :
    countEd r (s ∪ t) = countEd r s + countEd r t := by
  unfold countEd
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

private lemma collect_spec {d : Deck} {a : Paint} {r : Table} {f : ℕ → Out}
    (hf : ∀ p ∈ P, View d a r p (mov p) (f p)) {ps : List ℕ}
    (hn : ps.Nodup) (hs : ps.toFinset ⊆ P) :
    (collect ps f).1 ≤ countEd r (ps.toFinset.biUnion mov) ∧
    (∀ j : ℕ, (collect ps f).2.1.testBit j = true ↔
      ∃ p ∈ ps.toFinset, ∃ i ∈ mov p, (a p (mark (r i))).testBit j = true) ∧
    (∀ y, shows d (collect ps f).2.2 y ↔
      ∃ i ∈ ps.toFinset.biUnion mov, mark (r i) = y) := by
  induction ps with
  | nil => simp [collect, shows]
  | cons p ps ih =>
    rw [List.toFinset_cons] at hs ⊢
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hn
    have hp' : p ∉ ps.toFinset := fun h => hp (List.mem_toFinset.mp h)
    have head := hf p (hs (mem_insert_self _ _))
    obtain ⟨fee, ink, rows⟩ := ih hps ((subset_insert _ _).trans hs)
    have step : collect (p :: ps) f = merge (f p) (collect ps f) := rfl
    rw [step, biUnion_insert]
    refine ⟨?_, ?_, ?_⟩
    · rw [charges (apart hp')]
      exact Nat.add_le_add head.fee fee
    · intro j
      change ((f p).2.1 ||| (collect ps f).2.1).testBit j = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, head.inked, ink]
      simp only [mem_insert, or_and_right, exists_or, exists_eq_left]
    · intro y
      change shows d ((f p).2.2 ||| (collect ps f).2.2) y ↔ _
      rw [shows_or, head.rows, rows]
      simp only [mem_union, or_and_right, exists_or]

private lemma moving_in : P.biUnion mov ⊆ I := by
  intro i hi
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hi
  exact mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2

private lemma split_indices {i : ℕ} (hi : i ∈ I) :
    i ∈ P.biUnion mov ∨ i ∈ fixedIndices := by
  by_cases fixed : i ∈ P ∨ (KAO.r i).card = 2
  · exact Or.inr (mem_filter.mpr ⟨hi, fixed⟩)
  have hk : i ∈ K := mem_Ico.mpr
    ⟨le_of_not_gt fun h => fixed (.inl (mem_range.mpr h)), mem_range.mp hi⟩
  have hc := KAO.structureOK.2.2.2.2.2.1 i hk
  have hlarge : 2 < (KAO.r i).card :=
    lt_of_le_of_ne hc.2.2.1 (fun h => fixed (.inr h.symm))
  exact Or.inl (mem_biUnion.mpr
    ⟨KAO.owner i, hc.1, mem_filter.mpr ⟨hk, rfl, hlarge⟩⟩)

theorem gather {d : Deck} {a : Paint} {r : Table} {f : ℕ → Out}
    (h : Laws r) (hb : countEd r I ≤ 6)
    (hf : ∀ p ∈ P, View d a r p (mov p) (f p))
    {ps : List ℕ} (hn : ps.Nodup) (he : ps.toFinset = P) :
    let v := collect ps f
    v.1 ≤ 6 ∧
    (∀ j : ℕ, v.2.1.testBit j = true ↔
      ∃ p ∈ P, ∃ i ∈ mov p, (a p (mark (r i))).testBit j = true) ∧
    (∀ y, (shows d v.2.2 y ∨ (∃ i ∈ fixedIndices, mark (KAO.r i) = y)) ↔
      ∃ i ∈ I, mark (r i) = y) := by
  have hc := collect_spec hf hn he.subset
  rw [he] at hc
  have fixed (i : ℕ) (hi : i ∈ fixedIndices) : r i = KAO.r i :=
    h.fixed i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  refine ⟨hc.1.trans ((card_le_card (filter_subset_filter _ moving_in)).trans hb),
    hc.2.1, ?_⟩
  intro y
  rw [hc.2.2]
  constructor
  · rintro (⟨i, hi, heq⟩ | ⟨i, hi, heq⟩)
    · exact ⟨i, moving_in hi, heq⟩
    · exact ⟨i, (mem_filter.mp hi).1, by rw [fixed i hi, heq]⟩
  · rintro ⟨i, hi, heq⟩
    rcases split_indices hi with hm | hf'
    · exact .inl ⟨i, hm, heq⟩
    · exact .inr ⟨i, hf', by rw [← fixed i hf', heq]⟩

end OA09Search
