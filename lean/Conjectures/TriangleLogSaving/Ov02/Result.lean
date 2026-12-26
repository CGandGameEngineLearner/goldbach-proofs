import Conjectures.TriangleLogSaving.Ov02.Logic

namespace OV2
open PairErasure Finset
open scoped Classical

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem listing : oldflip = edges.image pack := by
  ext F
  constructor
  · intro h
    obtain ⟨sub,card⟩ := mem_powersetCard.mp (mem_filter.mp h).1
    obtain ⟨A,B,ne,rfl⟩ := card_eq_two.mp card
    have ma : A ∈ M := sub (mem_insert_self _ _)
    have mb : B ∈ M := sub (mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨ha,hb,hab⟩ := (flip_pair ma mb ne).mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rcases lt_or_gt_of_ne (show i ≠ j from fun he => ne (congrArg row he)) with lt|lt
    · exact mem_image.mpr ⟨(i,j),edge_iff.mpr ⟨hi,hj,lt,hab⟩,rfl⟩
    · exact mem_image.mpr ⟨(j,i),edge_iff.mpr ⟨hj,hi,lt,meets_comm hab⟩,pair_comm _ _⟩
  · intro h
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hi,hj,hij,hab⟩ := (edge_iff (i:=i) (j:=j)).mp hp
    have ha : row i ∈ family := mem_image_of_mem _ hi
    have hb : row j ∈ family := mem_image_of_mem _ hj
    have ne : row i ≠ row j := fun he => hij.ne (inj (fam_sub hi) (fam_sub hj) he)
    exact (flip_pair (family_in ha) (family_in hb) ne).mpr ⟨ha,hb,hab⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem losses_card (p : ℕ × ℕ) (hp : p ∈ edges) :
    (missed (pack p)).card = (losses p).card := by
  have eq : missed (pack p) = (losses p).image OU02.winner := by
    obtain ⟨hi,hj,hij,hab⟩ := (edge_iff (i:=p.1) (j:=p.2)).mp hp
    have ha : row p.1 ∈ family := mem_image_of_mem _ hi
    have hb : row p.2 ∈ family := mem_image_of_mem _ hj
    have ne : row p.1 ≠ row p.2 := fun he => hij.ne (inj (fam_sub hi) (fam_sub hj) he)
    ext C
    constructor
    · intro h
      have hc : C ∈ OU02.fixes := (mem_filter.mp h).1
      rw [fix_list] at hc
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
      exact mem_image.mpr ⟨k,(loss_iff hp).mpr ⟨hk,(repaired ha hb ne hab hk).mp h⟩,rfl⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨hk',ht⟩ := (loss_iff hp).mp hk
      exact (repaired ha hb ne hab hk').mpr ht
  rw [eq]
  exact card_image_of_injOn (fun _ ha _ hb => winner_inj
    ((loss_iff hp).mp ha).1 ((loss_iff hp).mp hb).1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem histogram (n : ℕ) : hist n = freq n := by
  have eq : oldflip.filter (fun F => (missed F).card = n) =
      (edges.filter fun p => (losses p).card = n).image pack := by
    rw [listing]
    ext F
    constructor
    · intro h
      obtain ⟨hm,hf⟩ := mem_filter.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(losses_card p hp).symm.trans hf⟩,rfl⟩
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hm,hf⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_image_of_mem _ hm,(losses_card p hm).trans hf⟩
  unfold hist freq
  rw [eq]
  exact card_image_of_injOn (fun _ ha _ hb => pack_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem result :
    {OU02.r 28,OU02.r 29} ∈ oldflip ∧ missed {OU02.r 28,OU02.r 29} = ∅ ∧
    hist 0 = 145 ∧ hist 1 = 36 ∧ hist 2 = 3 ∧ hist 3 = 3 ∧
    ∀ F ∈ oldflip, (missed F).card ≤ 3 := by
  obtain ⟨h,h0,a,b,c,d,all⟩ := numerical
  rw [orig_pair,histogram,histogram,histogram,histogram]
  refine ⟨listing.symm ▸ (show pack (28,29) ∈ edges.image pack from mem_image_of_mem _ h),
    card_eq_zero.mp ((losses_card _ h).trans h0),a,b,c,d,?_⟩
  intro F hf
  rw [listing] at hf
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hf
  exact (losses_card p hp).trans_le (all p hp)

end OV2
