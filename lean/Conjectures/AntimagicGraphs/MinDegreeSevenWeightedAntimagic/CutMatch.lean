import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.CutBase

namespace WAM
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace CutProof

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def cross (s : V → Bool) (v w : V) : ℕ :=
  if G.Adj v w ∧ s v ≠ s w then 1 else 0

omit [Fintype V] [DecidableEq V] in
lemma cross_symm (s : V → Bool) (u v : V) : cross G s u v = cross G s v u := by
  unfold cross
  simp only [G.adj_comm u v, ne_comm (a := s u) (b := s v)]

def score (s : V → Bool) := ∑ u, ∑ v, cross G s u v

lemma split_score (s : V → Bool) (v : V) :
    score G s = (∑ u ∈ univ.erase v, ∑ w ∈ univ.erase v, cross G s u w) +
      2 * (∑ w, cross G s v w) := by
  have hh : (∑ u ∈ univ.erase v, cross G s u v) = ∑ w, cross G s v w := by
    simp_rw [cross_symm G s _ v]
    rw [← sum_erase_add _ (fun w => cross G s v w) (mem_univ v)]
    simp [cross]
  unfold score
  rw [← sum_erase_add _ (fun u => ∑ w, cross G s u w) (mem_univ v)]
  have hsum : ∀ u, (∑ w, cross G s u w) =
      (∑ w ∈ univ.erase v, cross G s u w) + cross G s u v :=
    fun u => (sum_erase_add _ (fun w => cross G s u w) (mem_univ v)).symm
  calc
    _ = (∑ u ∈ univ.erase v, ((∑ w ∈ univ.erase v, cross G s u w) + cross G s u v)) +
        ∑ w, cross G s v w := by
          congr 1
          exact sum_congr rfl (fun u _ => hsum u)
    _ = _ := by rw [sum_add_distrib, hh]; omega

lemma cut_aux (h : ∀ x, 7 ≤ G.degree x) :
    ∃ s : V → Bool, ∀ v,
      4 ≤ (univ.filter (fun w => G.Adj v w ∧ s v ≠ s w)).card := by
  obtain ⟨s, -, hs⟩ := univ.exists_max_image (score G) univ_nonempty
  refine ⟨s, fun v => ?_⟩
  let t := Function.update s v (!s v)
  have hscore := hs t (mem_univ _)
  rw [split_score G t v, split_score G s v] at hscore
  have het : (∑ u ∈ univ.erase v, ∑ w ∈ univ.erase v, cross G t u w) =
      ∑ u ∈ univ.erase v, ∑ w ∈ univ.erase v, cross G s u w := by
    refine sum_congr rfl (fun u hu => sum_congr rfl (fun w hw => ?_))
    simp [cross, t, (mem_erase.mp hu).1, (mem_erase.mp hw).1]
  rw [het] at hscore
  have hdeg : (∑ w, cross G s v w) + (∑ w, cross G t v w) = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter,
        ← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    by_cases hv : v = w
    · subst w
      simp [cross]
    · simp only [cross, t, Function.update_self, Function.update_of_ne (Ne.symm hv)]
      by_cases hA : G.Adj v w <;> cases s v <;> cases s w <;> simp [hA]
  have hd := h v
  rw [card_filter]
  change 4 ≤ ∑ w, cross G s v w
  omega

def indep (s : V → Bool) (T : Finset V) :=
  ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → s u = s v

variable {G}

lemma hall_one {s : V → Bool} {Y : Finset V} (hY : indep G s Y)
    (hy : ∀ T, indep G s T → T.card ≤ Y.card)
    (I : Finset ↥Yᶜ) (b : Bool) (hb : ∀ x ∈ I, s x = b) :
    I.card ≤ (I.biUnion (fun x => univ.filter
      (fun y : Y => G.Adj x y ∧ s x ≠ s y))).card := by
  let A := I.map (Function.Embedding.subtype _)
  let N := I.biUnion (fun x => univ.filter (fun y : Y => G.Adj x y ∧ s x ≠ s y))
  let B := N.map (Function.Embedding.subtype _)
  have hd : Disjoint A (Y \ B) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨u, -, rfl⟩ := mem_map.mp hx
    exact (mem_compl.mp u.property) (mem_sdiff.mp hx').1
  have heq : ∀ x ∈ A, s x = b := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    exact hb _ hu
  have hcr : ∀ x ∈ A, ∀ y ∈ Y \ B, G.Adj x y → s x = s y := by
    intro x hx y hyt hxy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨hy', hn⟩ := mem_sdiff.mp hyt
    by_contra hne
    apply hn
    exact mem_map.mpr ⟨⟨y, hy'⟩, mem_biUnion.mpr
      ⟨u, hu, mem_filter.mpr ⟨mem_univ _, hxy, hne⟩⟩, rfl⟩
  have hi : indep G s (A ∪ (Y \ B)) := by
    intro u hu v hv huv
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact (heq u hu).trans (heq v hv).symm
    · exact hcr u hu v hv huv
    · exact (hcr v hv u hu huv.symm).symm
    · exact hY u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 huv
  have hcard := hy _ hi
  rw [card_union_of_disjoint hd, show A.card = I.card from card_map _] at hcard
  have hdiff := card_le_card_sdiff_add_card (s := Y) (t := B)
  rw [show B.card = N.card from card_map _] at hdiff
  change I.card ≤ N.card
  omega

lemma hall_both {s : V → Bool} {Y : Finset V} (hY : indep G s Y)
    (hy : ∀ T, indep G s T → T.card ≤ Y.card) :
    ∃ m : ↥Yᶜ → Y, Function.Injective m ∧ ∀ x : ↥Yᶜ, G.Adj x (m x) := by
  let N := fun x : ↥Yᶜ => univ.filter (fun y : Y => G.Adj x y ∧ s x ≠ s y)
  have hall : ∀ I : Finset ↥Yᶜ, I.card ≤ (I.biUnion N).card := by
    intro I
    let A := I.filter (fun x : ↥Yᶜ => s x = true)
    let B := I.filter (fun x : ↥Yᶜ => ¬ s x = true)
    have ha : A.card ≤ (A.biUnion N).card :=
      hall_one hY hy A true (fun _ hx => (mem_filter.mp hx).2)
    have hb : B.card ≤ (B.biUnion N).card :=
      hall_one hY hy B false (fun x hx => Bool.eq_false_iff.mpr (mem_filter.mp hx).2)
    have hd : Disjoint (A.biUnion N) (B.biUnion N) := by
      refine disjoint_left.mpr ?_
      intro y hya hyb
      obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hya
      obtain ⟨z, hz, hzy⟩ := mem_biUnion.mp hyb
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hz).2
      have h3 := (mem_filter.mp hxy).2.2
      have h4 := (mem_filter.mp hzy).2.2
      have h2' := Bool.eq_false_iff.mpr h2
      rw [h1] at h3
      rw [h2'] at h4
      cases h : s y
      · exact h4 h.symm
      · exact h3 h.symm
    have he : A ∪ B = I := filter_union_filter_not_eq _ _
    have hi : A.card + B.card = I.card := card_filter_add_card_filter_not _
    rw [← he, union_biUnion, card_union_of_disjoint hd]
    rw [he]; omega
  obtain ⟨m, hm, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨m, hm, fun x => (mem_filter.mp (h x)).2.1⟩

end CutProof

open CutProof in
theorem exists_cut (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ x : V, 7 ≤ G.degree x) :
    Nonempty (CutWitness G) := by
  classical
  obtain ⟨s, hs⟩ := cut_aux G h
  let T := univ.filter (indep G s)
  have he : T.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [indep]⟩⟩
  obtain ⟨Y, hY, hmax⟩ := T.exists_max_image Finset.card he
  have hy := (mem_filter.mp hY).2
  obtain ⟨m, hm, ha⟩ := hall_both hy (fun U hu => hmax U (mem_filter.mpr ⟨mem_univ _, hu⟩))
  refine ⟨⟨Yᶜ, Y, disjoint_left.mpr (fun _ hx => mem_compl.mp hx), by simp, m, hm, ha, ?_⟩⟩
  intro y
  refine (hs y).trans ?_
  rw [← card_map (Function.Embedding.subtype _) (s := univ.filter (fun x : ↥Yᶜ => G.Adj x y))]
  apply card_le_card
  intro x hx
  obtain ⟨-, hxy, hne⟩ := mem_filter.mp hx
  have hn : x ∈ Yᶜ := mem_compl.mpr fun hxY => hne (hy y y.property x hxY hxy)
  exact mem_map.mpr ⟨⟨x, hn⟩, mem_filter.mpr ⟨mem_univ _, hxy.symm⟩, rfl⟩

end WAM
