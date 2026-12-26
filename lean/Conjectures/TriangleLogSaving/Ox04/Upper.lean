import Conjectures.TriangleLogSaving.Ox04.Sieve
namespace OX4
open F Finset F.Entry
open scoped Classical

/- Extract every idle row in the color proof from Os04.Upper. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
private lemma classes {J : Finset ℕ} (h : J.card = 10) (b : ∀ j ∈ J, j < 4777)
    (cover : ∀ i < needSize, ∃ j ∈ J, (gMask j).testBit i = true)
    (two : (J.filter fun i => alive i = true).card = 2) :
    let W := J.filter fun i => ¬ alive i = true
    (∀ i ∈ W, i < 4777 ∧ chosen i = true) ∧ W.image color = keys.toFinset ∧
      Set.InjOn color ↑W := by
  intro W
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
  have inert (j : ℕ) (hj : j ∈ X) : chosen j = true ∧ alive j ≠ true := by
    have key : color j ∈ keys := List.mem_toFinset.mp (eq.symm ▸ mem_image_of_mem color hj)
    obtain ⟨⟨a,ha,ea,pa⟩,⟨d,hd,ed,pd⟩⟩ := get _ key
    have aeq : a = j := inj ha hj ea
    have deq : d = j := inj hd hj ed
    subst a
    subst d
    simp only [chosen,Bool.and_eq_true,bne_iff_ne]
    exact ⟨⟨⟨(mem_filter.mp hj).2,pa⟩,pd⟩,fun ht =>
      Bool.noConfusion (ht.symm.trans (((edge j hj).2 _ key).2 pa pd).1)⟩
  have sub' : (J.filter fun i => alive i = true) ⊆ J \ X := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp hi).1,fun hx => (inert i hx).2 (mem_filter.mp hi).2⟩
  have eq' := eq_of_subset_of_card_le sub' (by omega)
  have ew : W = X := by
    ext i
    constructor
    · intro hW
      obtain ⟨hi,hn⟩ := mem_filter.mp hW
      by_contra n
      have ht : i ∈ J \ X := mem_sdiff.mpr ⟨hi,n⟩
      rw [← eq'] at ht
      exact hn (mem_filter.mp ht).2
    · intro hX
      exact mem_filter.mpr ⟨xs hX,(inert i hX).2⟩
  rw [ew]
  exact ⟨fun i hi => ⟨b _ (xs hi),(inert i hi).1⟩,eq.symm,inj⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma stage_ok : ∀ k ∈ range 12, k ∈ stages ↔ Probe.keep k = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
lemma upper {H : Cuts} (hh : H ∈ family) :
    ∃ k ∈ stages, ∃ q ∈ stocks, act H = couple k ∧ H \ act H = dry q := by
  obtain ⟨_,⟨hs,hc,hp⟩,hf⟩ := mem_filter.mp hh
  have v : detects := by intro C i h; exact live_axis h
  have f := full_active hf
  have u := upper_rows v H ⟨hs,hc,hp⟩
  have two := le_antisymm u.1 (live_min f)
  obtain ⟨k,hk,hk'⟩ := mem_image.mp (u.2 two)
  rw [← hk'] at f
  have st := (stage_ok k hk).mpr ((Probe.rank_sample k hk).mp f)
  obtain ⟨a,ha⟩ := encode hs
  have hJ : (H.image a).card = 10 := (card_image_of_injOn ha.1).trans hc
  have b : ∀ j ∈ H.image a, j < 4777 := by
    intro j hj
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hj
    exact (ha.2 C hC).1
  have ha' : Set.InjOn a (↑(act H) : Set (Finset ℕ)) :=
    fun _ h _ g e => ha.1 (mem_filter.mp h).1 (mem_filter.mp g).1 e
  have hi : ((H.image a).filter fun i => alive i = true).card = 2 := by
    rw [← active_image v ha,card_image_of_injOn ha',two]
  have ew : (H \ act H).image a = (H.image a).filter fun i => ¬ alive i = true := by
    rw [filter_image]
    apply congrArg (Finset.image a)
    ext C
    simp only [mem_sdiff,act,mem_filter]
    by_cases h : C ∈ H
    · simp only [h,true_and,v (ha.2 C h)]
    · simp [h]
  have cs := classes hJ b (Request.coverage hp ha) hi
  have hits := gapHits st hk'.symm hp ha
  rw [ew] at hits
  obtain ⟨q,hq,eq⟩ := reduced cs.1 cs.2.1 cs.2.2 hits
  refine ⟨k,st,q,hq,hk'.symm,?_⟩
  have im := ew.trans eq
  have same {C : Finset ℕ} (hC : C ∈ H \ act H) : C = tile (a C) := by
    have hj : a C ∈ ids q := by rw [← im]; exact mem_image_of_mem _ hC
    have h := (mem_sdiff.mp hC).1
    exact axis_unique (hs h) (tile_E _ (ids_sub hq hj)) (ha.2 _ h) (tileAxis (ids_sub hq hj))
  rw [dry,← im,image_image]
  ext C
  constructor
  · intro hC
    exact mem_image.mpr ⟨C,hC,(same hC).symm⟩
  · intro hC
    obtain ⟨U,hu,e⟩ := mem_image.mp hC
    exact ((same hu).trans e) ▸ hu

end OX4
