import Mathlib
import Conjectures.TriangleLogSaving.Ol05.Decision

/- FlipFive -/

namespace F
open Finset
open scoped Classical

theorem flip_twice {V : Finset ℕ} (hs : V ⊆ D) : D \ (D \ V) = V := by
  ext x
  simp only [mem_sdiff]
  exact ⟨fun h => by_contra fun hx => h.2 ⟨h.1,hx⟩,fun h => ⟨hs h,fun e => e.2 h⟩⟩

theorem flip_lin (V : Finset ℕ) (m : ℕ → ℝ) : lin (D \ V) m = -lin V m := by
  unfold lin
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases hv : x ∈ V <;> simp [hx,hv]

theorem Cert.Valid.swap {V : Finset ℕ} (h : Cert.Valid V) : Cert.Valid (D \ V) := by
  refine ⟨sdiff_subset,?_,h.orig',by rw [flip_twice h.sub]; exact h.orig,?_,
    h.neg,by rw [flip_twice h.sub]; exact h.pos⟩
  · intro W hw
    have he := h.okV W hw
    obtain ⟨hd,hwe,_⟩ := mem_filter.mp hw
    have hs : V ∩ W ⊆ W := inter_subset_right
    rw [Nat.even_iff] at he hwe
    rw [Nat.even_iff,sdiff_inter_right_comm,inter_eq_right.mpr (mem_powerset.mp hd),
      ← sdiff_inter_self_right W V,card_sdiff_of_subset hs]
    omega
  · rintro ⟨G,hg,m,hm,hv,hu⟩
    rw [flip_lin,neg_eq_zero] at hv
    exact h.safe ⟨G,hg,m,hm,hv,hu⟩

theorem flip_card {V : Finset ℕ} (hs : V ⊆ D) :
    V.card + (D \ V).card = 171 := by
  have hle := card_le_card hs
  rw [show D.card = 171 from card_range 171] at hle
  rw [card_sdiff_of_subset hs,show D.card = 171 from card_range 171]
  omega

set_option maxHeartbeats 3000000 in
theorem flip_bound : ∀ i ∈ List.range 175, lawWt (code i) ≤ 85 := by
  decide +kernel

theorem pool_iff_valid (V : Finset ℕ) : V ∈ pool ↔ Cert.Valid V ∧ V.card ≤ 85 := by
  constructor
  · intro hv
    obtain ⟨hd,hp,hc,ho,hk,hs⟩ := mem_filter.mp hv
    have hD := mem_powerset.mp hd
    have hh := flip_card hD
    refine ⟨⟨hD,hk,ho,?_,hs,hp,card_pos.mp (by omega)⟩,hc⟩
    intro he
    obtain ⟨i,hi,hi'⟩ := mem_image.mp he
    have ht := flip_bound i (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hi).1))
    rw [← lawWt_eq] at ht
    change (r i).card ≤ 85 at ht
    rw [hi'] at ht
    omega
  · rintro ⟨hv,hc⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr hv.sub,hv.pos,hc,hv.orig,hv.okV,hv.safe⟩

theorem flip_sep (V : Finset ℕ) {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    sep (D \ V) x y ↔ sep V x y := by
  simp only [sep,mem_sdiff,hx,hy,true_and,not_not]
  tauto

end F

/- MiniFive -/

namespace F.Cert
open Finset
variable {V : Finset ℕ} {g : List ℕ} {k i : ℕ}

set_option maxRecDepth 4096 in
theorem block_seven : ∀ W ∈ ({132,134,142} : Finset ℕ).powerset,
    (∀ m ∈ lawMasks, (W ∩ paint m).card % 2 = 0) → W = ∅ ∨ W = {132,134,142} := by
  decide +kernel

theorem seven_eq : bigRow 7 = {132,134,142} := by decide +kernel

theorem diff_ok {A : Finset ℕ} (hv : ok V) (ha : ok A) (hs : A ⊆ V) : ok (V \ A) := by
  intro W hw
  have x := hv W hw
  have y := ha W hw
  have e : (V \ A) ∩ W = (V ∩ W) \ (A ∩ W) := by
    ext a
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,fun w => h.1.2 w.1⟩,fun h =>
      ⟨⟨h.1.1,fun w => h.2 ⟨w,h.1.2⟩⟩,h.1.2⟩⟩
  have hs' : A ∩ W ⊆ V ∩ W := inter_subset_inter hs (Subset.refl W)
  rw [e,card_sdiff_of_subset hs']
  rw [Nat.even_iff] at x y ⊢
  omega

theorem apt_mono (hs : Settled V g) (h : apt g k) (hi : i ∈ insert 21 (bigIdx k))
    (hne : i ≠ 7) : ∀ x ∈ paint (bigPart k i), x ∈ V → paint (bigPart k i) ⊆ V := by
  unfold apt at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have hl : i < 22 := by
    rcases mem_insert.mp hi with rfl | h'
    · decide
    have hw := (bigSmall k (mem_range.mpr (by omega)) i h').1
    omega
  have hb := List.all_eq_true.mp h.2 i (List.mem_range.mpr hl)
  have he : holds g (bigPart k i) := by simpa [hi,hne] using hb
  have hm := holds_mono hs he
  intro x hx hxv y hy
  by_contra hyv
  obtain ⟨hd,hx⟩ := mem_filter.mp hx
  obtain ⟨hd',hy⟩ := mem_filter.mp hy
  exact hm ⟨⟨x,hd,hxv,hx⟩,y,hd',hyv,hy⟩

theorem big_add (hk : k < 2) {J : Finset ℕ} (hs : J ⊆ bigIdx k) :
    J.biUnion bigRow ∈ bigUnion := by
  have hb : J.biUnion bigRow ∈ bigFamily k := mem_image.mpr ⟨J,mem_powerset.mpr hs,rfl⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact mem_union_left _ hb
  · exact mem_union_right _ hb

end F.Cert

/- JoinWide -/

namespace F.Cert
open Finset
variable {V : Finset ℕ} {g : List ℕ} {k i : ℕ}

theorem apt_sound (hv : Valid V) (hz : 0 ∉ V) (hs : Settled V g) (h : apt g k) :
    V ∈ bigUnion := by
  have hk : k < 2 := by
    simp only [apt,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  let J := (bigIdx k).filter fun i => bigRow i ⊆ V
  let A := J.biUnion bigRow
  have hJ : J ⊆ bigIdx k := filter_subset _ _
  have hA : A ⊆ V := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hj).2 hxj
  have ha : A ∈ bigUnion := big_add hk hJ
  have hx : V \ A ⊆ bigRow 7 := by
    intro x hx
    obtain ⟨hxv,hxa⟩ := mem_sdiff.mp hx
    have hd := hv.sub hxv
    obtain ⟨i,hi,hxi⟩ :=
      (bigCheck k (mem_range.mpr hk)).2.1 x (List.mem_range.mpr (mem_range.mp hd))
    have hx' : x ∈ paint (bigPart k i) := mem_filter.mpr ⟨hd,hxi⟩
    by_cases hh : i = 7
    · subst i
      simp only [bigPart,show (7 : ℕ) ≠ 21 by decide,ite_false] at hx'
      exact hx'
    have hi' := apt_mono hs h hi hh x hx' hxv
    rcases mem_insert.mp hi with rfl | hj
    · exact False.elim (hz (hi' (bigAnchor_mem hk)))
    rw [bigPart_row hk hj] at hi' hx'
    exact False.elim (hxa (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hj,hi'⟩,hx'⟩))
  have ho := diff_ok hv.okV (bigUnion_ok ha) hA
  rw [seven_eq] at hx
  have hh := block_seven (V \ A) (mem_powerset.mpr hx)
    (fun m hm => Nat.even_iff.mp ((ok_iff_masks _).mp ho m hm))
  have he : (V \ A) ∪ A = V := sdiff_union_of_subset hA
  rcases hh with h0 | h7
  · rw [h0,empty_union] at he
    rw [← he]
    exact ha
  · rw [← seven_eq] at h7
    have h7i : 7 ∈ bigIdx k := by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> decide
    have sub : insert 7 J ⊆ bigIdx k := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact h7i
      exact hJ hj
    have hx' := big_add hk sub
    rw [biUnion_insert] at hx'
    rw [h7] at he
    rw [← he]
    exact hx'
end F.Cert
