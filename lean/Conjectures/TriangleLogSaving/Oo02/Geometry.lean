import Conjectures.TriangleLogSaving.Oo02.Max
import Conjectures.TriangleLogSaving.Of04.Geometry

-- The simultaneous restrictions on surviving cuts adapt OF04.Geometry by kanfanle233.
namespace OO02
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

lemma old_failure {t : Bool} {H : Family} (hV : H ⊆ V t) (hsize : 2 ≤ H.card)
    (hbad : ¬ OF04.works t H) :
    ∃ e ∈ I, ∃ w v, domain t w ∧ domain t v ∧ ¬ eqDS w v ∧
      RowsAgree e w v ∧ ∀ C ∈ H, equalSq w v C := by
  unfold OF04.works injS at hbad
  push Not at hbad
  obtain ⟨U,hu,w,v,hw,hv',hagree,hn⟩ := hbad
  rcases mem_union.mp hu with hold|hnew
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hold
    refine ⟨e,he,w,v,hw,hv',hn,?_,?_⟩
    · intro i hi
      obtain ⟨hne,hI⟩ := mem_erase.mp hi
      rw [← readout,← readout]
      exact hagree _ (mem_erase.mpr ⟨fun hh => hne (OA07Frame.distinct hI he hh),
        mem_union_left _ (mem_image_of_mem R hI)⟩)
    · intro C hc
      have hC := new_cut (mem_filter.mp (hV hc)).1
      exact hagree _ (mem_erase.mpr ⟨fun h => hC (h.symm ▸ mem_image_of_mem R he),
        mem_union_right _ hc⟩)
  · have hne : (H.erase U).Nonempty := card_pos.mp (by rw [card_erase_of_mem hnew]; omega)
    obtain ⟨C,hc⟩ := hne
    obtain ⟨hneC,hCH⟩ := mem_erase.mp hc
    have hinj := (mem_filter.mp (hV hCH)).2
    have hU := new_cut (mem_filter.mp (hV hnew)).1
    exfalso
    apply hn (hinj w v hw hv' ?_)
    intro A hA
    apply hagree
    rcases mem_insert.mp hA with rfl|ho
    · exact mem_erase.mpr ⟨hneC,mem_union_right _ hCH⟩
    · exact mem_erase.mpr ⟨fun he => hU (he ▸ ho),mem_union_left _ ho⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
lemma geometry {t : Bool} {H : Family} (hV : H ⊆ V t) (hsize : 2 ≤ H.card)
    (hbad : ¬ OF04.works t H) :
    ∃ p ∈ patterns, (∀ c ∈ candidates t, pairSet c ∈ H → miss t p c = true) ∧
    ∀ c ∈ candidates t, pairSet c ∈ H → ∀ d ∈ candidates t, pairSet d ∈ H →
      c ≠ d → flat p c ≠ true → flat p d ≠ true →
      apart c d ≠ true ∧ ¬ (special p c = true ∧ special p d = true) := by
  obtain ⟨e,he,w,v,hw,hv,hn,hs,hall⟩ := old_failure hV hsize hbad
  have hgw := toGood hw
  have hgv := toGood hv
  obtain ⟨p,hp,_,hs',hf⟩ := match_pattern he hgw hgv hn hs
  have h := verified_mem hp
  obtain ⟨r,hr,hdif⟩ := scaled hp hn hf
  have scene := OF01Proof.make_scene hgw.1 hgv.1 hgw.2 hs'
  have bal {i : ℕ} (hi : i ∈ p.flips) : OF01Proof.Half (w+v) (R i) :=
    scene.bal i (by rw [active_eq hf,List.mem_toFinset]; exact hi)
  have alive {x : ℕ} (hx : x ∈ D) (hnx : p.d x ≠ 0) : x ∈ OF01Proof.live (w+v) := by
    apply scene.incl
    exact mem_filter.mpr ⟨hx, by rw [hdif _ hx]; exact mul_ne_zero hr (Int.cast_ne_zero.mpr hnx)⟩
  have half {u : Edge} (hu : Basic u) (hu' : equalSq w v (pairSet u))
      (hz : flat p u ≠ true) : OF01Proof.Half (w+v) (pairSet u) := by
    have hz' : p.d u.1 + p.d u.2 ≠ 0 := fun heq => hz (beq_iff_eq.mpr heq)
    have hnz : linS (pairSet u) w - linS (pairSet u) v ≠ 0 := by
      rw [pairSet,pair_delta h hu.1 hu.2.1 hu.2.2.ne hdif]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hr) (Int.cast_ne_zero.mpr hz')
    have hg := (sq_eq_sq_iff_eq_or_eq_neg.mp hu').resolve_left (sub_ne_zero.mp hnz)
    have hsub : pairSet u ⊆ D := pair_sub hu.1 hu.2.1
    rw [linS,linS,lin_eq_score_gen _ hsub,lin_eq_score_gen _ hsub] at hg
    simp only [OF01Proof.Half, Pi.add_apply, sum_add_distrib]
    linarith only [hg]
  have fail {u : Edge} (hu : Basic u) (hu' : equalSq w v (pairSet u)) :
      miss t p u = true := by
    by_cases hz : flat p u = true
    · exact flat_miss t hz
    have hb : blocks p u.1 u.2 ≠ true := by
      intro hbl
      have hpass : passes p u.1 u.2 = true :=
        Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (fun h => hz (beq_iff_eq.mpr h)),hbl⟩
      exact rules_out hp hu.1 hu.2.1 hu.2.2.ne hpass hgw hgv hn hs' hf hu'
    have hc' : (t && contained p u) ≠ true := by
      intro hct
      obtain ⟨ht',hcon⟩ := Bool.and_eq_true_iff.mp hct
      obtain ⟨i,hi,hdata⟩ := List.any_eq_true.mp hcon
      have hi' : i ∈ I := mem_range.mpr (h.2.1 _ hi)
      simp only [Bool.and_eq_true,List.any_eq_true,bne_iff_ne,bit hi'] at hdata
      obtain ⟨⟨ha,hb'⟩,x,hx,hxa,hxb⟩ := hdata
      have hiX : x ∈ R i := by rw [← tab hi',List.mem_toFinset]; exact hx
      have hX := inside _ hiX
      have hl : x ∈ OF01Proof.live (w+v) := by
        have hw' : posS w := by simpa [domain,ht'] using hw
        exact mem_filter.mpr ⟨hX,add_pos_of_pos_of_nonneg (hw' x hX) (hgv.1 x hX)⟩
      have hsu : pairSet u ⊆ R i := insert_subset ha (singleton_subset_iff.mpr hb')
      have hhit := OF01Proof.vanish scene hsu (inside i)
        (by have h1 := half hu hu' hz; have h2 := bal hi
            unfold OF01Proof.Half at h1 h2; linarith only [h1,h2]) hl hiX
      simp [pairSet,hxa,hxb] at hhit
    simp [miss,hb,hc']
  refine ⟨p,hp,fun c hc hC => fail (basic hc) (hall _ hC),?_⟩
  intro c hc hC d hd hD hcd hfc hfd
  have bc := basic hc
  have bd := basic hd
  have hne : pairSet c ≠ pairSet d := fun heq => hcd (edge_inj bc bd heq)
  have hc' := half bc (hall _ hC) hfc
  have hd' := half bd (hall _ hD) hfd
  constructor
  · intro hsep
    have hfull := OF01Proof.full scene (pair_sub bc.1 bc.2.1) (pair_sub bd.1 bd.2.1)
      hc' hd' (sep_iff.mp hsep)
    have hnum := of_decide_eq_true (List.all_eq_true.mp enough _ hp)
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hnum
    have hsub : ((List.range 171).filter fun x => p.d x != 0).toFinset ⊆ pairSet c ∪ pairSet d := by
      intro x hx
      simp only [List.mem_toFinset,List.mem_filter,List.mem_range,bne_iff_ne] at hx
      exact hfull (alive (mem_range.mpr hx.1) hx.2)
    have hle := hnum.trans ((card_le_card hsub).trans (card_union_le _ _))
    rw [pairSet,pairSet,card_pair bc.2.2.ne,card_pair bd.2.2.ne] at hle
    omega
  rintro ⟨sc,sd⟩
  have hi : 105 ∈ I := mem_range.mpr (by decide)
  simp only [special,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq,bit hi] at sc sd
  obtain ⟨⟨⟨⟨⟨⟨_,hr105⟩,hr11⟩,hne81⟩,hc141⟩,hca⟩,hcb⟩ := sc
  obtain ⟨⟨⟨_,hd141⟩,hda⟩,hdb⟩ := sd
  have hab := bal hr105
  have hsing : (∑ x ∈ ({141} : Finset ℕ), (w+v) x) = ∑ x ∈ R 105, (w+v) x := by
    have h141 : 141 ∈ R 105 := by rw [← bit hi]; decide +kernel
    apply sum_subset (singleton_subset_iff.mpr h141)
    intro x hx hx'
    by_contra hh
    have hl : x ∈ OF01Proof.live (w+v) :=
      mem_filter.mpr ⟨inside _ hx,lt_of_le_of_ne (scene.nn _ (inside _ hx)) (Ne.symm hh)⟩
    have hxc := OF01Proof.vanish scene (show pairSet c ⊆ R 105 from
      insert_subset hca (singleton_subset_iff.mpr hcb)) (inside _)
      (by unfold OF01Proof.Half at hc' hab; linarith only [hc',hab]) hl hx
    have hxd := OF01Proof.vanish scene (show pairSet d ⊆ R 105 from
      insert_subset hda (singleton_subset_iff.mpr hdb)) (inside _)
      (by unfold OF01Proof.Half at hd' hab; linarith only [hd',hab]) hl hx
    apply hne
    simp only [pairSet,mem_insert,mem_singleton] at hxc hxd hx'
    ext y
    simp only [pairSet,mem_insert,mem_singleton]
    grind
  have h81 : 81 ∈ R 11 := by rw [← bit (i:=11) (mem_range.mpr (by decide))]; decide +kernel
  have h141 : ({141} : Finset ℕ) ⊆ R 11 := by
    rw [singleton_subset_iff,← bit (i:=11) (mem_range.mpr (by decide))]; decide +kernel
  have hbad := OF01Proof.vanish scene h141 (inside 11)
    (by have hb := bal hr11; unfold OF01Proof.Half at hb hab
        linarith only [hsing,hb,hab]) (alive (inside _ h81) hne81) h81
  simp at hbad

end
end OO02
