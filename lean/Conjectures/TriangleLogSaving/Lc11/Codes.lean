import Conjectures.TriangleLogSaving.Lc11.Defs

open Finset
namespace LCbl

theorem codes (D h l : ℕ) (hl : h < 2^l) (P : F) (hp : P.card ≤ h) :
    ∃ φ : Fin l → F → F, (∀ i, Subst D (h+1) (φ i)) ∧
      ∀ T : F, T.card ≤ 2 → (T ∩ P).Nonempty →
        ∃ i, φ i T ∈ model h ∧ φ i T ≠ ∅ := by
  classical
  let B := base (h+1)
  let C := (univ : Finset (Fin l)).powerset.erase ∅
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card B by
      simp only [Fintype.card_coe, B, base, Nat.card_Icc]
      omega)
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card C by
      simp only [Fintype.card_coe, C, card_erase_of_mem (show (∅ : Finset (Fin l)) ∈
        (univ : Finset (Fin l)).powerset by simp), card_powerset, card_univ, Fintype.card_fin]
      omega)
  let e : P ↪ ℕ := b.trans (Function.Embedding.subtype _)
  let S := fun (T : F) => univ.filter fun x : P => x.val ∈ T
  let R := fun i T => (S T).filter fun x => i ∈ (c x).val
  refine ⟨fun i T => (R i T).map e, ?_, ?_⟩
  · intro i
    refine ⟨by simp [R, S], ?_, ?_⟩
    · intro T _ y hy
      obtain ⟨x, _, rfl⟩ := mem_map.mp hy
      exact (b x).property
    · intro X Y
      rw [← map_inter]
      apply congrArg (Finset.map e)
      ext x
      simp only [R, S, mem_filter, mem_univ, true_and, mem_inter]
      exact ⟨fun ⟨⟨a,d⟩,f⟩ => ⟨⟨a,f⟩,d,f⟩, fun ⟨⟨a,f⟩,d,_⟩ => ⟨⟨a,d⟩,f⟩⟩
  intro T ht hn
  obtain ⟨z, hz⟩ := hn
  let x : P := ⟨z, (mem_inter.mp hz).2⟩
  have hx : x ∈ S T := mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hz).1⟩
  have hs : (S T).card ≤ 2 := by
    apply le_trans _ ht
    exact card_le_card_of_injOn Subtype.val (fun _ hy => (mem_filter.mp hy).2)
      Subtype.val_injective.injOn
  suffices ∃ i, (R i T).card = 1 by
    obtain ⟨i, hi⟩ := this
    obtain ⟨y, hy⟩ := card_eq_one.mp hi
    refine ⟨i, ?_⟩
    dsimp only
    rw [hy, map_singleton]
    exact ⟨mem_insert_of_mem (mem_image.mpr ⟨(b y).val, (b y).property, rfl⟩),
      singleton_ne_empty _⟩
  by_contra! hno
  have full (i : Fin l) (hi : (R i T).Nonempty) : R i T = S T := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change (S T).card ≤ (R i T).card
    have := card_pos.mpr hi
    specialize hno i
    omega
  have eq (y : P) (hy : y ∈ S T) : y = x := by
    apply c.injective
    apply Subtype.ext
    ext i
    exact ⟨fun hi => (mem_filter.mp (show x ∈ R i T from
      (full i ⟨y, mem_filter.mpr ⟨hy, hi⟩⟩).symm ▸ hx)).2,
      fun hi => (mem_filter.mp (show y ∈ R i T from
      (full i ⟨x, mem_filter.mpr ⟨hx, hi⟩⟩).symm ▸ hy)).2⟩
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp (c x).property).1
  apply hno i
  rw [full i ⟨x, mem_filter.mpr ⟨hx, hi⟩⟩]
  exact card_eq_one.mpr ⟨x, eq_singleton_iff_unique_mem.mpr ⟨hx, eq⟩⟩

end LCbl
