import Conjectures.TriangleLogSaving.Ox02.Quads
namespace OX2
open F Finset F.Entry
open scoped Classical

def chosen (i : ℕ) : Prop :=
  (gMask i &&& side) ≠ 0 ∧ (gMask i).testBit (color i) = true ∧
  (gMask i).testBit (alt (color i)) = true

/- Keep the eight color classes from Os04.Upper instead of discarding
   them after bounding the number of live rows. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
private lemma classes {J : Finset ℕ} (h : J.card = 10) (b : ∀ j ∈ J, j < 4777)
    (cover : ∀ i < needSize, ∃ j ∈ J, (gMask j).testBit i = true)
    (two : (J.filter fun i => alive i = true).card = 2) :
    (∀ i ∈ J, alive i ≠ true → chosen i) ∧
    (∃ i ∈ J, alive i ≠ true ∧ chosen i ∧ color i = 0) := by
  let X := J.filter fun j => (gMask j &&& side) ≠ 0
  have xs : X ⊆ J := filter_subset _ _
  have hv (j : ℕ) (hj : j ∈ J) := List.all_eq_true.mp marks_ok j (List.mem_range.mpr (b j hj))
  unfold marks at hv
  have row (j : ℕ) (hj : j ∈ J) := of_decide_eq_true (hv j hj)
  have edge (j : ℕ) (hj : j ∈ X) := (row j (xs hj)).2.1 (mem_filter.mp hj).2
  have far (i : ℕ) (hi : core.testBit i = true) :
      ∃ j ∈ J \ X, (gMask j).testBit i = true := by
    obtain ⟨j,hj,hb⟩ := cover i (within (by decide) hi)
    exact ⟨j, mem_sdiff.mpr ⟨hj, fun hm => blocked (edge j hm).1 hi hb⟩, hb⟩
  have many : 2 ≤ (J \ X).card := by
    by_contra! he
    have he' := card_le_one.mp (show (J \ X).card ≤ 1 by omega)
    obtain ⟨j,hj,_⟩ := far 1 (by decide)
    apply (row j (mem_sdiff.mp hj).1).1
    apply covers
    intro i hi
    obtain ⟨t,ht,ht'⟩ := far i hi
    rwa [he' j hj t ht]
  have get (k : ℕ) (hk : k ∈ keys) :
      (∃ j ∈ X, color j = k ∧ (gMask j).testBit k = true) ∧
      (∃ j ∈ X, color j = k ∧ (gMask j).testBit (alt k) = true) := by
    have hs : ∀ t ∈ keys, side.testBit t = true ∧ side.testBit (alt t) = true := by decide
    obtain ⟨a,ha,pa⟩ := cover k (within (by decide) (hs k hk).1)
    obtain ⟨d,hd,pd⟩ := cover (alt k) (within (by decide) (hs k hk).2)
    have ax : a ∈ X := mem_filter.mpr ⟨ha, fun he => blocked he (hs k hk).1 pa⟩
    have dx : d ∈ X := mem_filter.mpr ⟨hd, fun he => blocked he (hs k hk).2 pd⟩
    exact ⟨⟨a,ax,((edge a ax).2 k hk).1 (Or.inl pa),pa⟩,
      ⟨d,dx,((edge d dx).2 k hk).1 (Or.inr pd),pd⟩⟩
  have sub : keys.toFinset ⊆ X.image color := by
    intro k hk
    obtain ⟨a,ha,pa,_⟩ := (get k (List.mem_toFinset.mp hk)).1
    exact mem_image.mpr ⟨a,ha,pa⟩
  have hh := card_sdiff_of_subset xs
  have hk : keys.toFinset.card = 8 := by decide
  have low := card_le_card sub
  have high : (X.image color).card ≤ X.card := card_image_le
  have eq := eq_of_subset_of_card_le sub (by omega)
  have inj : Set.InjOn color ↑X := card_image_iff.mp (by omega)
  have inert (j : ℕ) (hj : j ∈ X) : chosen j ∧ alive j ≠ true := by
    have key : color j ∈ keys := List.mem_toFinset.mp (eq.symm ▸ mem_image_of_mem color hj)
    obtain ⟨⟨a,ha,ea,pa⟩,⟨d,hd,ed,pd⟩⟩ := get _ key
    have aeq : a = j := inj ha hj ea
    have deq : d = j := inj hd hj ed
    subst a
    subst d
    exact ⟨⟨(mem_filter.mp hj).2,pa,pd⟩,fun ht =>
      Bool.noConfusion (ht.symm.trans (((edge j hj).2 _ key).2 pa pd).1)⟩
  have sub' : (J.filter fun i => alive i = true) ⊆ J \ X := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp hi).1,fun hx => (inert i hx).2 (mem_filter.mp hi).2⟩
  have eq' := eq_of_subset_of_card_le sub' (by omega)
  constructor
  · intro i hi hn
    have hx : i ∈ X := by
      by_contra n
      have ht : i ∈ J \ X := mem_sdiff.mpr ⟨hi,n⟩
      rw [← eq'] at ht
      exact hn (mem_filter.mp ht).2
    exact (inert i hx).1
  · obtain ⟨i,hi,he,_⟩ := (get 0 (by decide)).1
    exact ⟨i,xs hi,(inert i hi).2,(inert i hi).1,he⟩

def corner : ℕ × ℕ × ℕ × ℕ := (126,12,126,103)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private lemma dry_corner {H : Finset (Finset ℕ)} (hh : H ∈ best) :
    ∃ C ∈ H, C ∉ act H ∧ hit C corner := by
  have hp := (mem_filter.mp (mem_filter.mp hh).1).2.1.2.2
  have hg : corner ∈ gaps := by
    rw [gaps_eq]
    exact mem_image.mpr ⟨366,by decide,by decide +kernel⟩
  obtain ⟨C,hC,e⟩ := Request.scarce hp hg
  refine ⟨C,hC,fun hc => ?_,e⟩
  obtain ⟨k,hk,eq⟩ := activeIndex hh
  rw [← eq] at hc
  have no : ∀ j ∈ [2,5], ∀ U ∈ couple j, ¬hit U corner := by
    unfold hit corner
    decide +kernel
  exact no k (by rcases hk with rfl | rfl <;> decide) C hc e

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
lemma dry_rows {H : Finset (Finset ℕ)} (hh : H ∈ best) :
    (∀ C ∈ H, C ∉ act H → ∃ i, Axis C i ∧ chosen i) ∧
    (∃ C ∈ H, C ∉ act H ∧ ∃ i, Axis C i ∧ chosen i ∧ color i = 0) ∧
    (∃ C ∈ H, C ∉ act H ∧ ∃ i, Axis C i ∧ chosen i ∧ Request.check (extra i) corner = true) := by
  obtain ⟨⟨hs,hc,hp⟩,hf⟩ := (mem_filter.mp (mem_filter.mp hh).1).2
  obtain ⟨a,ha⟩ := encode hs
  have v : detects := by intro C i h; exact live_axis h
  have hJ : (H.image a).card = 10 := (card_image_of_injOn ha.1).trans hc
  have b : ∀ j ∈ H.image a, j < 4777 := by
    intro j hj
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hj
    exact (ha.2 C hC).1
  have two : ((H.image a).filter fun i => alive i = true).card = 2 := by
    rw [← active_image v ha,card_image_of_injOn]
    · exact le_antisymm (upper_rows v H ⟨hs,hc,hp⟩).1 (live_min (full_active hf))
    · intro C hC U hU e
      exact ha.1 (mem_filter.mp hC).1 (mem_filter.mp hU).1 e
  obtain ⟨all,ex⟩ := classes hJ b (Request.coverage hp ha) two
  have sel {C : Finset ℕ} (hC : C ∈ H) (hn : C ∉ act H) : chosen (a C) :=
    all _ (mem_image_of_mem _ hC) fun e => hn (mem_filter.mpr ⟨hC,(v (ha.2 C hC)).mpr e⟩)
  refine ⟨fun C hC hn => ⟨a C,ha.2 C hC,sel hC hn⟩,?_,?_⟩
  · obtain ⟨i,hi,hn,hx,he⟩ := ex
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hi
    exact ⟨C,hC,fun hu => hn ((v (ha.2 C hC)).mp (mem_filter.mp hu).2),a C,ha.2 C hC,hx,he⟩
  · obtain ⟨C,hC,hn,hx⟩ := dry_corner hh
    have hg : corner ∈ gaps := by
      rw [gaps_eq]
      exact mem_image.mpr ⟨366,by decide,by decide +kernel⟩
    exact ⟨C,hC,hn,a C,ha.2 C hC,sel hC hn,Request.flagged (ha.2 C hC) hg hx⟩
end OX2
