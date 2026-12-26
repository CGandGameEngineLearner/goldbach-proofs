import Conjectures.Cuts.Refute035636f8810791f538da49b7.Slots

/-!
Use the packing bound of WeightedRowLoss. A blank
point can be charged twice only as the uncovered point of a parent
with one broken child. In this case the other point of that child is
also blank, is not fixed, and can be charged at most once.
-/

open Finset BalancedCuts
open scoped Classical

namespace TapeRigidity.OG2

variable {H : Family} {L U V : Block} {i j t : ℕ}

noncomputable def marks (H : Family) (L : Block) (t : ℕ) : Block :=
  active H L t ∪ ((sunk L t) ∩ broken L).biUnion (fun j => ({j,mate j} : Block))

lemma marks_le (H : Family) (L : Block) {t : ℕ} (ht : t ∈ pts) :
    (marks H L t).card ≤ 2 := by
  apply le_trans _ (bad_count L ht)
  apply card_le_card
  intro i hi
  rcases mem_union.mp hi with a|a
  · exact mem_union_left _ (mem_filter.mp a).1
  obtain ⟨j,hj,hij⟩ := mem_biUnion.mp a
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,(mem_inter.mp hj).1,hij⟩)

lemma marks_one (g : Live H L) (t : ℕ) (h : sunk L t ∩ broken L = ∅) :
    (marks H L t).card ≤ 1 := by
  simpa only [marks,h,biUnion_empty,union_empty] using active_card g t

lemma tip_one (g : Live H L) (bi : i ∈ broken L) :
    (marks H L (tip i)).card ≤ 1 := by
  apply marks_one g
  apply eq_empty_of_forall_notMem
  intro j hj
  exact gap_tip (own j) (broken_pair bi) (mem_filter.mp (mem_inter.mp hj).1).2.2

variable {G : Type} [AddCommGroup G] {a : ℕ → G}

lemma extra_tip (g : Live H L) (w : neutral H a) (bi : i ∈ broken L)
    (si : i ∈ sunk L t) (zt : t ∈ blank a) : tip i ∈ blank a \ fixed L := by
  have pi := broken_pair bi
  obtain ⟨li,reg,e⟩ := mem_filter.mp si
  have zi : a (pivot i) = 0 :=
    (mem_filter.mp (live_fixed g w (mem_union_left _ (mem_image_of_mem gap (broken_base bi))))).2
  have hp : a (gap (owner i)) = 0 := by
    rw [e]
    exact (mem_filter.mp zt).2
  have h := w _ (g.parent _ (own i))
  have childsum : (∑ j ∈ below (owner i), ∑ x ∈ row j, a x) = ∑ x ∈ row i, a x := by
    apply sum_eq_single_of_mem i (child (pair_kid pi))
    intro j hj ne
    have n : j ∉ L := fun m => ne (at_most_one reg li m (unchild hj).2)
    exact w _ (g.retained _ (kids_rows (unchild hj).1) n)
  rw [kids_total a (own i),hp,zero_add,childsum,tip_sum _ pi,zi,zero_add] at h
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨tip_pt pi,h⟩,?_⟩
  intro fi
  rcases mem_union.mp fi with q|q
  · obtain ⟨p,hp',ep⟩ := mem_image.mp q
    exact gap_tip (clean_sub hp') pi ep
  obtain ⟨j,hj,ej⟩ := mem_image.mp q
  have pj := (mem_filter.mp (mem_sdiff.mp hj).1).1
  have eq := armUnique.2.1 j pj i pi ej
  exact (mem_sdiff.mp hj).2 (eq.symm ▸ li)

lemma light (g : Live H L) (w : neutral H a) (h : (blank a \ fixed L).Nonempty) :
    ∃ t ∈ blank a \ fixed L, (marks H L t).card ≤ 1 := by
  obtain ⟨t,ht⟩ := h
  rcases (sunk L t ∩ broken L).eq_empty_or_nonempty with e|⟨i,hi⟩
  · exact ⟨t,ht,marks_one g t e⟩
  obtain ⟨si,bi⟩ := mem_inter.mp hi
  exact ⟨tip i,extra_tip g w bi si (mem_sdiff.mp ht).1,tip_one g bi⟩

lemma marks_lt (g : Live H L) (w : neutral H a) (h : (blank a \ fixed L).Nonempty) :
    ((blank a \ fixed L).biUnion (marks H L)).card < 2 * (blank a \ fixed L).card := by
  let E := blank a \ fixed L
  obtain ⟨t,ht,lt⟩ := light g w h
  have ub : ((E.erase t).biUnion (marks H L)).card ≤ (E.erase t).card * 2 :=
    card_biUnion_le_card_mul _ _ 2 fun x hx =>
      marks_le H L (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase hx)).1).1
  have sz := card_erase_add_one (show t ∈ E from ht)
  have he : E.biUnion (marks H L) = marks H L t ∪ (E.erase t).biUnion (marks H L) := by
    rw [← biUnion_insert, insert_erase (show t ∈ E from ht)]
  have bound := card_union_le (marks H L t) ((E.erase t).biUnion (marks H L))
  change (E.biUnion (marks H L)).card < 2 * E.card
  rw [he]
  omega

/-- The exact weight in OG02 cannot saturate the packing bound. -/
lemma uncovered (g : Live H L) (w : neutral H a) (z : (blank a).card ≤ 48)
    (ll : L.card = 11) (ls : 2 * (touched L).card + (L ∩ pairs).card = 28) :
    ∃ i ∈ broken L, i ∉ (repeated L).biUnion nearOwner ∪
      (blank a \ fixed L).biUnion (marks H L) := by
  apply outside_card
  have y := card_biUnion_le_card_mul (repeated L) nearOwner 4
    fun p hp => near_size _ (touched_sub (mem_filter.mp hp).1)
  have h := card_biUnion_le_card_mul (blank a \ fixed L) (marks H L) 2
    fun t ht => marks_le H L (mem_filter.mp (mem_sdiff.mp ht).1).1
  have u := card_union_le ((repeated L).biUnion nearOwner)
    ((blank a \ fixed L).biUnion (marks H L))
  have b := broken_size L
  have c : (L ∩ pairs).card ≤ L.card := card_le_card inter_subset_left
  have r := repeat_budget L
  have v := fixed_count L
  have t := card_sdiff_add_card_eq_card (live_fixed g w)
  by_contra! no
  have pos : 0 < (blank a \ fixed L).card := by omega
  have strict := marks_lt g w (card_pos.mp pos)
  omega

lemma lit {Z : Block} 
    (avoid : i ∉ (Z \ fixed L).biUnion (marks H L))
    (bj : j ∈ broken L) (reg : owner j ∉ repeated L) (near : i = j ∨ i = mate j) :
    gap (owner j) ∉ Z := by
  have lj := broken_lost bj
  intro hz
  have nf : gap (owner j) ∉ fixed L := by
    intro m
    rcases mem_union.mp m with q|q
    · obtain ⟨p,hp,eq⟩ := mem_image.mp q
      exact untouched hp (armUnique.1 _ (own j) _ (clean_sub hp) eq.symm) lj
    · obtain ⟨k,hk,eq⟩ := mem_image.mp q
      exact gap_tip (own j) (mem_filter.mp (mem_sdiff.mp hk).1).1 eq.symm
  apply avoid
  refine mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hz,nf⟩,mem_union_right _ ?_⟩
  exact mem_biUnion.mpr ⟨j,mem_inter.mpr ⟨mem_filter.mpr ⟨lj,reg,rfl⟩,bj⟩,
    by simpa only [mem_insert,mem_singleton] using near⟩

/-- The overlap condition is only required when that two-point set
actually occurs as a fresh observation. -/
structure Armed (H : Family) (L Z : Block) (i : ℕ) : Prop where
  brokenRow : i ∈ broken L
  left : owner i ∉ repeated L
  right : owner (mate i) ∉ repeated L
  bright : gap (owner i) ∉ Z
  other : mate i ∈ L → gap (owner (mate i)) ∉ Z
  rigid : ∀ t ∈ Z, mate i ∉ L → t ≠ pivot i →
    t ∈ row (owner i) → t ∈ row (owner (mate i)) →
    {pivot i,t} ∈ H → Fresh L {pivot i,t} → t ∈ fixed L

lemma Armed.bare {Z : Block} (s : Armed H L Z i) : Selected L ∅ i :=
  ⟨s.brokenRow,s.left,s.right,notMem_empty _,fun _ => notMem_empty _,
    fun t ht => (notMem_empty t ht).elim⟩

lemma choose (g : Live H L) (w : neutral H a) (z : (blank a).card ≤ 48)
    (ll : L.card = 11) (ls : 2 * (touched L).card + (L ∩ pairs).card = 28) :
    ∃ i, Armed H L (blank a) i := by
  obtain ⟨i,hi,good⟩ := uncovered g w z ll ls
  have pi := broken_pair hi
  have left : owner i ∉ repeated L :=
    fun h => good (mem_union_left _ (mem_biUnion.mpr
      ⟨_,h,mem_filter.mpr ⟨pi,Or.inl rfl⟩⟩))
  have right : owner (mate i) ∉ repeated L :=
    fun h => good (mem_union_left _ (mem_biUnion.mpr
      ⟨_,h,mem_filter.mpr ⟨pi,Or.inr rfl⟩⟩))
  have avoid : i ∉ (blank a \ fixed L).biUnion (marks H L) :=
    fun h => good (mem_union_right _ h)
  refine ⟨i,hi,left,right,lit avoid hi left (Or.inl rfl),?_,?_⟩
  · intro m
    have bm : mate i ∈ broken L := mem_inter.mpr ⟨mem_filter.mpr
      ⟨mateP pi,by rw [sameBase pi]; exact broken_base hi⟩,m⟩
    exact lit avoid bm right (Or.inr (mate2 pi).symm)
  · intro t hz ok ne xi yi hu nu
    by_contra no
    exact avoid (mem_biUnion.mpr ⟨t,mem_sdiff.mpr ⟨hz,no⟩,mem_union_left _
      (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,ok,ne,xi,yi⟩,hu,nu⟩)⟩)

end TapeRigidity.OG2
