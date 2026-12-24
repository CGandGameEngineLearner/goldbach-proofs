import Mathlib

theorem Conjectures.Erdos.Hgt2PinnedFibres : (∀ (V : Type) [DecidableEq V] (W B : Finset V) (K : Finset (Finset V))
  (k s m : ℕ) (f g : Finset V → Finset V), B ⊆ W →
  (∀ I ∈ K, I ⊆ W ∧ B ⊆ I ∧ I.card = k ∧ f I ⊆ I ∧ I ⊆ g (f I) ∧
    (g (f I)).card ≤ m ∧ (f I).card ≤ s) →
  K.card ≤ ∑ j ∈ Finset.range (s + 1), ∑ a ∈ Finset.range (j + 1),
    let u := B.card + (j - a)
    (B.card.choose a) * ((W.card - B.card).choose (j - a)) *
      (if u ≤ k then (m - u).choose (k - u) else 0)) := by
  classical
  intro V _ W B K k s m f g hB h
  let A := fun I => (f I ∩ B).card
  let F := fun I => (f I ∩ B, f I \ B)
  have hj : ∀ I ∈ K, (f I).card ∈ Finset.range (s+1) :=
    fun I hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (h I hi).2.2.2.2.2.2)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun I => (f I).card)
    (t := Finset.range (s+1)) (by intro I hi; exact hj I hi)]
  refine Finset.sum_le_sum fun j _ => ?_
  let R := K.filter (fun I => (f I).card = j)
  have ha : ∀ I ∈ R, A I ∈ Finset.range (j+1) := by
    intro I hi
    rw [Finset.mem_range, Nat.lt_succ_iff, ← (Finset.mem_filter.mp hi).2]
    exact Finset.card_le_card Finset.inter_subset_left
  rw [Finset.card_eq_sum_card_fiberwise (s := R) (f := A)
    (t := Finset.range (j+1)) (by intro I hi; exact ha I hi)]
  refine Finset.sum_le_sum fun a _ => ?_
  let D := R.filter (fun I => A I=a)
  let T := (B.powersetCard a) ×ˢ ((W \ B).powersetCard (j-a))
  let u := B.card + (j-a)
  let N := if u ≤ k then (m-u).choose (k-u) else 0
  have mem (I) (hi : I ∈ D) : I ∈ K ∧ F I ∈ T := by
    obtain ⟨hr,eq⟩ := Finset.mem_filter.mp hi
    obtain ⟨hx,sz⟩ := Finset.mem_filter.mp hr
    obtain ⟨e,_,_,d,_⟩ := h I hx
    refine ⟨hx, Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right, eq⟩, Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩⟩
    · exact Finset.sdiff_subset_sdiff (d.trans e) (Finset.Subset.refl B)
    · change (f I ∩ B).card = a at eq
      change (f I \ B).card = j - a
      have e' := Finset.card_sdiff_add_card_inter (f I) B
      omega
  have bd (p : Finset V × Finset V) (_ : p ∈ T) :
      (D.filter fun I => F I=p).card ≤ N := by
    let Y := D.filter fun I => F I=p
    by_cases hy : Y.Nonempty
    · obtain ⟨I,hi⟩ := hy
      obtain ⟨hd,rfl⟩ := Finset.mem_filter.mp hi
      obtain ⟨wi,bi,ik,fi,gi,gm,_⟩ := h I (mem I hd).1
      let C := B ∪ (f I \ B)
      have cc : C.card=u := by
        have pt := Finset.mem_product.mp (mem I hd).2
        have e : (f I \ B).card=j-a := (Finset.mem_powersetCard.mp pt.2).2
        have ds : Disjoint B (f I \ B) := Finset.disjoint_left.mpr
          (fun _ hb hx => (Finset.mem_sdiff.mp hx).2 hb)
        exact (Finset.card_union_of_disjoint ds).trans (congrArg (B.card + ·) e)
      have ci : C ⊆ I := Finset.union_subset bi (Finset.sdiff_subset.trans fi)
      have ck : C.card ≤ k := (Finset.card_le_card ci).trans_eq ik
      have sub : (D.filter fun J => F J=F I) ⊆
          (((g (f I)).powersetCard k).filter (C ⊆ ·)) := by
        intro J hj
        obtain ⟨jd,eq⟩ := Finset.mem_filter.mp hj
        obtain ⟨_,bj,jk,fj,gj,_⟩ := h J (mem J jd).1
        have e : f J = f I := by
          have q := congrArg (fun p : Finset V × Finset V => p.2 ∪ p.1) eq
          simpa [F,Finset.sdiff_union_inter] using q
        rw [e] at gj fj
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨gj,jk⟩,
          Finset.union_subset bj (Finset.sdiff_subset.trans fj)⟩
      refine (Finset.card_le_card sub).trans ?_
      rw [Finset.card_filter_powersetCard_subset C _ k (ci.trans gi) ck]
      unfold N
      rw [←cc,if_pos ck]
      exact Nat.choose_le_choose _ (Nat.sub_le_sub_right gm _)
    · have em := Finset.not_nonempty_iff_eq_empty.mp hy
      change Y.card ≤ _
      rw [em]; simp
  refine (Finset.card_le_mul_card_image_of_maps_to (s:=D) (t:=T) (f:=F)
    (fun I hi => (mem I hi).2) N bd).trans ?_
  change N * T.card ≤ B.card.choose a * (W.card-B.card).choose (j-a) * N
  simp only [T,Finset.card_product,Finset.card_powersetCard,Finset.card_sdiff_of_subset hB]
  exact le_of_eq (mul_comm _ _)
