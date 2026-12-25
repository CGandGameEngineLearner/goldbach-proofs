import Mathlib

open Finset ConjClasses

/-- In a centerless group of order six the noncentral sizes partition five into
parts of size at least two. This leaves no room for a repetition. -/
lemma six_class_injective {G : Type*} [Group G] [Finite G] (hc : Nat.card G = 6)
    (hz : ∀ g : G, g ∈ Subgroup.center G → g = 1)
    (c d : ConjClasses G) (e : Nat.card c.carrier = Nat.card d.carrier) : c = d := by
  classical
  have hm (a : ConjClasses G) : a ∈ noncenter G ↔ 1 < Nat.card a.carrier := by
    rw [mem_noncenter, Nat.card_coe_set_eq, Set.one_lt_ncard_iff_nontrivial]
  have h1 (a : ConjClasses G) (h : a ∉ noncenter G) : a = ConjClasses.mk 1 := by
    obtain ⟨g,hg,rfl⟩ := (mk_bijOn G).surjOn (show a ∈ (noncenter G)ᶜ from h)
    rw [hz g hg]
  have ht : c ∈ noncenter G ↔ d ∈ noncenter G := by rw [hm, hm, e]
  by_cases h : c ∈ noncenter G
  · have : Subsingleton (Subgroup.center G) :=
      ⟨fun x y => Subtype.ext ((hz x x.2).trans (hz y y.2).symm)⟩
    let := Fintype.ofFinite ↥(noncenter G)
    have H := Group.nat_card_center_add_sum_card_noncenter_eq_card G
    rw [hc, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩,
      ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype] at H
    let f := fun a : noncenter G => Nat.card a.val.carrier
    have hf (a : noncenter G) : 1 < f a := (hm _).mp a.2
    change 1 + ∑ x, f x = 6 at H
    let u : noncenter G := ⟨c,h⟩
    let v : noncenter G := ⟨d,ht.mp h⟩
    by_contra hne
    have hne' : v ≠ u := fun he => hne (congrArg Subtype.val he.symm)
    rw [← add_sum_erase _ _ (mem_univ u), ← add_sum_erase _ _
      (mem_erase.mpr ⟨hne',mem_univ v⟩)] at H
    change f u = f v at e
    have he : ∑ x ∈ (univ.erase u).erase v, f x = 1 := by have := hf u; omega
    obtain ⟨x,hx,_⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne he one_ne_zero)
    exact (hf x).not_ge ((single_le_sum (f := f) (fun i _ => Nat.zero_le _) hx).trans_eq he)
  · exact (h1 c h).trans (h1 d (mt ht.mpr h)).symm

theorem Conjectures.PaperProblems.MarkelS3DistinctClassSizes : (∀ c d : ConjClasses (Equiv.Perm (Fin 3)), Nat.card c.carrier = Nat.card d.carrier → c = d) := by
  apply six_class_injective
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  · intro g hg
    apply Equiv.ext
    intro x
    have fix : ∀ x y : Fin 3, (∀ a b : Fin 3, Equiv.swap a b x = x →
        Equiv.swap a b y = y) → y = x := by decide
    apply fix x (g x)
    intro a b h
    have eq := congrArg (fun σ : Equiv.Perm (Fin 3) => σ x)
      (Subgroup.mem_center_iff.mp hg (Equiv.swap a b))
    simpa [h] using eq
