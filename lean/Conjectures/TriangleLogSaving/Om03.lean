import Mathlib
import Conjectures.TriangleLogSaving.Of04.Geometry
import Conjectures.TriangleLogSaving.Of04.Counter

namespace OM03
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

def anchored (Z : Finset ℕ) (w : ℕ → ℝ) := goodS w ∧ ∀ x ∈ Z, 0 < w x

def resistant (q : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) :=
  ∀ E ∈ oldS ∪ H, injS q ((oldS ∪ H).erase E)

def req (k : ℕ) (Z : Finset ℕ) :=
  49 ∈ Z ∧ (63 ∈ Z ∨ 2 ≤ (Z ∩ {139,142,151}).card) ∧ (3 ≤ k → 7 ∈ Z ∧ 36 ∈ Z)

def same (k : ℕ) (Z : Finset ℕ) :=
  ∀ H ∈ cutsS.powerset, H.card ≤ k → (resistant (anchored Z) H ↔ resistant posS H)

end
end OM03

namespace OM03
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

set_option maxRecDepth 8192 in
lemma pivot_mem {p : Pattern} (hp : p ∈ patterns) : p.pivot ∈ p.flips := by
  have h : (patterns.all fun q => q.flips.contains q.pivot) = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ hp)

lemma edge_shape {C : Finset ℕ} {x : ℕ} (hc : C.card = 2) (hx : x ∈ C) :
    ∃ y, x ≠ y ∧ C = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,pair_comm _ _⟩

lemma split_pair {x y : ℕ} {S : Finset ℕ} (hxy : x ≠ y)
    (h : (({x,y} : Finset ℕ) ∩ S).card = 1) : x ∈ S ↔ y ∉ S := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · have hsub : ({x,y} : Finset ℕ) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    rw [inter_eq_left.mpr hsub,card_pair hxy] at h
    contradiction
  · simp [hx,hy]
  · simp [hx,hy]
  · have hdis : Disjoint ({x,y} : Finset ℕ) S := by
      apply disjoint_left.mpr
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [disjoint_iff_inter_eq_empty.mp hdis,card_empty] at h
    contradiction

-- A pairwise intersecting family crossing one fixed cut cannot contain a triangle.
lemma hub {L : Finset (Finset ℕ)} (hL : ∀ C ∈ L, C ⊆ D ∧ C.card = 2)
    {S : Finset ℕ} (hS : ∀ C ∈ L, (C ∩ S).card = 1)
    (hP : ∀ C ∈ L, ∀ C' ∈ L, ¬ Disjoint C C') :
    ∃ a ∈ D, ∀ C ∈ L, a ∈ C := by
  by_cases h : L.Nonempty
  · obtain ⟨C,hC⟩ := h
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hL C hC).2
    have ha := (hL _ hC).1 (mem_insert_self _ _)
    have hb := (hL _ hC).1 (mem_insert_of_mem (mem_singleton_self b))
    by_cases hc : ∀ E ∈ L, a ∈ E
    · exact ⟨a,ha,hc⟩
    push Not at hc
    obtain ⟨E,hE,han⟩ := hc
    have hbe : b ∈ E := by
      obtain ⟨z,hz,he⟩ := not_disjoint_iff.mp (hP _ hC E hE)
      simp only [mem_insert,mem_singleton] at hz
      grind
    obtain ⟨c,hbc,rfl⟩ := edge_shape (hL _ hE).2 hbe
    refine ⟨b,hb,?_⟩
    intro F hF
    by_contra hbn
    obtain ⟨x,hx,hxf⟩ := not_disjoint_iff.mp (hP _ hC F hF)
    obtain ⟨y,hy,hyf⟩ := not_disjoint_iff.mp (hP _ hE F hF)
    simp only [mem_insert,mem_singleton] at hx hy han
    have haf : a ∈ F := by grind
    have hcf : c ∈ F := by grind
    have hac : a ≠ c := by grind
    have heq : ({a,c} : Finset ℕ) = F := eq_of_subset_of_card_le
      (insert_subset haf (singleton_subset_iff.mpr hcf)) (by rw [(hL _ hF).2,card_pair hac])
    have hs1 := split_pair hab (hS _ hC)
    have hs2 := split_pair hbc (hS _ hE)
    have hs3 := split_pair hac (hS _ (heq.symm ▸ hF : ({a,c} : Finset ℕ) ∈ L))
    tauto
  · exact ⟨0,mem_range.mpr (by decide),fun C hC => (h ⟨C,hC⟩).elim⟩

lemma below_half {m : ℕ → ℝ} (hm : posS m) {S : Finset ℕ}
    (hs : S ⊆ D) (hc : 2 ≤ S.card) {x : ℕ} (hx : x ∈ S) :
    m x < ∑ y ∈ S, m y := by
  have hn : (S.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  have hp : 0 < ∑ y ∈ S.erase x, m y :=
    sum_pos (fun y hy => hm y (hs (mem_erase.mp hy).2)) hn
  rw [← add_sum_erase _ _ hx]
  exact lt_add_of_pos_right _ hp

lemma shift_center {m : ℕ → ℝ} (hm : posS m) (a : ℕ) {T : ℝ}
    (ha : a ∈ D) (hat : m a < T) (Y : Finset ℕ)
    (hy : ∀ y ∈ Y, m y < T) (hs : (∑ y ∈ Y, m y) ≤ T) :
    0 < m a + ∑ y ∈ Y, (T - m a - m y) := by
  rcases lt_or_ge Y.card 2 with h | h
  · rcases (show Y.card = 0 ∨ Y.card = 1 by omega) with h0 | h1
    · rw [card_eq_zero.mp h0,sum_empty,add_zero]
      exact hm _ ha
    · obtain ⟨y,rfl⟩ := card_eq_one.mp h1
      rw [sum_singleton]
      linarith only [hy y (mem_singleton_self _)]
  · have h' : (2 : ℝ) ≤ Y.card := by exact_mod_cast h
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    nlinarith only [hat,hs,mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hat.le)]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 2500000 in
lemma balance_star {p : Pattern} (hp : p ∈ patterns)
    {L : Finset (Finset ℕ)} (hL : ∀ C ∈ L, C ⊆ D ∧ C.card = 2)
    (hU : ∀ C ∈ L, ∀ i ∈ p.flips, (C ∩ R i).card = 1)
    (hP : ∀ C ∈ L, ∀ C' ∈ L, ¬ Disjoint C C')
    {m : ℕ → ℝ} (hm : posS m) (hbal : ∀ i ∈ p.flips, OF01Proof.Half m (R i)) :
    ∃ n : ℕ → ℝ, posS n ∧ (∀ i ∈ p.flips, OF01Proof.Half n (R i)) ∧
      ∀ C ∈ L, OF01Proof.Half n C := by
  have hpin := pivot_mem hp
  obtain ⟨a,ha,hall⟩ := hub hL (fun C hc => hU _ hc _ hpin) hP
  let Y := D.filter fun y => a ≠ y ∧ ({a,y} : Finset ℕ) ∈ L
  have hY : Y ⊆ D := filter_subset _ _
  have han : a ∉ Y := by simp [Y]
  have hside (i : ℕ) (hi : i ∈ p.flips) (y : ℕ) (hy : y ∈ Y) :
      a ∈ R i ↔ y ∉ R i := by
    obtain ⟨_,hne,hl⟩ := mem_filter.mp hy
    exact split_pair hne (hU _ hl _ hi)
  let T := (∑ x ∈ D, m x) / 2
  have hT : ∀ i ∈ p.flips, (∑ x ∈ R i, m x) = T := by
    intro i hi
    dsimp only [T]
    have hb := hbal _ hi
    unfold OF01Proof.Half at hb
    linarith only [hb]
  let S := R p.pivot
  have hS : S ⊆ D := inside _
  have hcard := row_card_bounds (mem_range.mpr (verified_mem hp).2.2.2.1.1)
  have hsize : 2 ≤ (D \ S).card := by
    rw [card_sdiff_of_subset hS,D,card_range]
    change 2 ≤ 171 - (R p.pivot).card
    omega
  have hST : (∑ x ∈ S, m x) = T := hT _ hpin
  have hCT : (∑ x ∈ D \ S, m x) = T := by
    rw [sum_sdiff_eq_sub hS,hST]
    unfold T
    ring
  have hsmall (x : ℕ) (hx : x ∈ D) : m x < T := by
    by_cases hxS : x ∈ S
    · rw [← hST]; exact below_half hm hS hcard.1 hxS
    · rw [← hCT]; exact below_half hm sdiff_subset hsize (mem_sdiff.mpr ⟨hx,hxS⟩)
  have hle : (∑ y ∈ Y, m y) ≤ T := by
    by_cases h : a ∈ S
    · have hs : Y ⊆ D \ S := fun y hy =>
        mem_sdiff.mpr ⟨hY hy,(hside _ hpin y hy).mp h⟩
      rw [← hCT]
      exact sum_le_sum_of_subset_of_nonneg hs (fun y hy _ => (hm y (mem_sdiff.mp hy).1).le)
    · have hs : Y ⊆ S := fun y hy => by
        by_contra hh
        exact h ((hside _ hpin y hy).mpr hh)
      rw [← hST]
      exact sum_le_sum_of_subset_of_nonneg hs (fun y hy _ => (hm y (hS hy)).le)
  let f := fun y => T - m a - m y
  let b := ∑ y ∈ Y, f y
  let n := fun x => m x + (if x = a then b else 0) + (if x ∈ Y then f x else 0)
  have hn : posS n := by
    intro x hx
    by_cases he : x = a
    · subst x
      simp only [n,ite_eq_left (rfl : a = a),ite_true,ite_eq_right han,add_zero]
      exact shift_center hm a ha (hsmall a ha) Y (fun y hy => hsmall _ (hY hy)) hle
    · by_cases hy : x ∈ Y
      · simp only [n,ite_eq_right he,ite_eq_left hy,add_zero,f]
        linarith only [hsmall a ha]
      · simpa [n,he,hy] using hm x hx
  have hsum (U : Finset ℕ) : (∑ x ∈ U, n x) =
      (∑ x ∈ U, m x) + (if a ∈ U then b else 0) + (∑ x ∈ U ∩ Y, f x) := by
    simp only [n,sum_add_distrib,sum_ite_eq',sum_ite_mem]
  have htot : (∑ x ∈ D, n x) = 2 * (T + b) := by
    rw [hsum,ite_eq_left ha,inter_eq_right.mpr hY]
    dsimp only [T,b]
    ring
  refine ⟨n,hn,?_,?_⟩
  · intro i hi
    rw [OF01Proof.Half, hsum,htot,hT i hi]
    by_cases h : a ∈ R i
    · have hdis : Disjoint (R i) Y := disjoint_left.mpr fun x hx hy => (hside i hi x hy).mp h hx
      rw [ite_eq_left h,disjoint_iff_inter_eq_empty.mp hdis,sum_empty,add_zero]
    · have hs : Y ⊆ R i := fun y hy => by
        by_contra hh
        exact h ((hside i hi y hy).mpr hh)
      rw [ite_eq_right h,add_zero,inter_eq_right.mpr hs] <;> rfl
  · intro C hc
    obtain ⟨y,hne,rfl⟩ := edge_shape (hL C hc).2 (hall _ hc)
    have hy : y ∈ Y := mem_filter.mpr
      ⟨(hL _ hc).1 (mem_insert_of_mem (mem_singleton_self _)),hne,hc⟩
    rw [OF01Proof.Half,sum_pair hne,htot]
    simp only [n,ite_eq_left (rfl : a = a),ite_true,ite_eq_right han,ite_eq_right hne.symm,ite_eq_left hy,f]
    ring

lemma star {p : Pattern} (hp : p ∈ patterns) {L : Finset (Finset ℕ)}
    (hL : ∀ C ∈ L, C ⊆ D ∧ C.card = 2)
    (hU : ∀ C ∈ L, ∀ i ∈ p.flips, (C ∩ R i).card = 1)
    (hP : ∀ C ∈ L, ∀ C' ∈ L, ¬ Disjoint C C') :
    ∃ w v, posS w ∧ posS v ∧ ¬ eqDS w v ∧ RowsAgree p.er w v ∧
      (∃ r : ℝ, ∀ x ∈ D, (w-v) x = r * realVec p.d x) ∧ ∀ C ∈ L, equalSq w v C := by
  obtain ⟨_,_,w,v,hw,hv,hn,hs,hf,_⟩ := OF01Proof.pos_witness_of_mem_P20 (index_ok hp)
  change Flipped p.er w v = p.flips.toFinset at hf
  obtain ⟨r,_,hr⟩ := scaled hp hn hf
  have hgw := goodS_of_posS hw
  have hgv := goodS_of_posS hv
  have scene := OF01Proof.make_scene (e:=p.er) hgw.1 hgv.1 hgw.2 hs
  have hbal : ∀ i ∈ p.flips, OF01Proof.Half (w+v) (R i) :=
    fun i hi => scene.bal i (by rw [active_eq hf,List.mem_toFinset]; exact hi)
  obtain ⟨m,hm,hrows,hedges⟩ := balance_star hp hL hU hP (m:=w+v)
    (fun x hx => add_pos (hw x hx) (hv x hx)) hbal
  let f := fun x => m x / (|(w-v) x| + 1)
  obtain ⟨y,hy,hmin⟩ := D.exists_min_image f ⟨0,mem_range.mpr (by decide)⟩
  let ε := f y
  have hε : 0 < ε := div_pos (hm y hy) (by positivity)
  let g := fun x => ε * (w-v) x
  let u := m+g
  let z := m-g
  have hsmall (x : ℕ) (hx : x ∈ D) : |g x| < m x := by
    have hm' : ε ≤ m x / (|(w-v) x| + 1) := hmin x hx
    have h := (le_div_iff₀ (by positivity : 0 < |(w-v) x| + 1)).mp hm'
    unfold g
    rw [abs_mul,abs_of_pos hε]
    linarith only [h,hε]
  have hd (x : ℕ) : (u-z) x = 2 * ε * (w-v) x := by
    simp only [u,z,Pi.sub_apply,Pi.add_apply,g]
    ring
  have hhalf (C : Finset ℕ) (hc : C ⊆ D) (hb : OF01Proof.Half m C) : equalSq u z C := by
    unfold OF01Proof.Half at hb
    unfold equalSq
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    right
    rw [linS,linS,lin_eq_score_gen _ hc,lin_eq_score_gen _ hc]
    simp only [u,z,Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib]
    linarith only [hb]
  refine ⟨u,z,?_,?_,?_,?_,⟨2*ε*r,?_⟩,fun C hc => hhalf C (hL _ hc).1 (hedges _ hc)⟩
  · intro x hx
    change 0 < m x + g x
    linarith only [(abs_lt.mp (hsmall x hx)).1]
  · intro x hx
    exact sub_pos.mpr (abs_lt.mp (hsmall x hx)).2
  · intro he
    apply hn
    intro x hx
    have h : (u-z) x = 0 := sub_eq_zero.mpr (he x hx)
    rw [hd] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  · intro i hi
    by_cases h : i ∈ p.flips
    · rw [← readout,← readout]
      exact hhalf _ (inside _) (hrows _ h)
    have he : score w i = score v i := by
      by_contra hne
      have ht : i ∈ Flipped p.er w v := mem_filter.mpr ⟨hi,hne⟩
      rw [hf,List.mem_toFinset] at ht
      exact h ht
    have hg : score g i = ε * (score w i - score v i) := by
      simp only [score,g,Pi.sub_apply,← mul_sum,sum_sub_distrib]
      ring
    rw [he,sub_self,mul_zero] at hg
    have hu : score u i = score m i + score g i := by
      simp only [u,score,Pi.add_apply,sum_add_distrib]
      ring
    have hz : score z i = score m i - score g i := by
      simp only [z,score,Pi.sub_apply,sum_sub_distrib]
      ring
    rw [hu,hz,hg,add_zero,sub_zero]
  · intro x hx
    rw [hd,hr _ hx,mul_assoc (2*ε) r]

end
end OM03

/-! The support and half-sum arguments use OF04.Geometry. For a new pair
contained in a flipped row we check the other entries of that row. At
least one such entry must be strictly positive under the anchor condition. -/

namespace OM03
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

def extra (i a b x : ℕ) : Bool := (rb i).testBit x && x != a && x != b

-- Checking only pairs in each flipped row avoids scanning all pairs in D.
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma extras :
    ∀ p ∈ patterns, ∀ i ∈ p.flips, ∀ a ∈ rows i, ∀ b ∈ rows i,
    eligible a b = true → p.d a + p.d b ≠ 0 → blocks p a b ≠ true →
      extra i a b 49 = true ∨
      (okPosPair a b ≠ true ∧ (extra i a b 7 = true ∨ extra i a b 36 = true)) ∨
      (extra i a b 63 = true ∧ ∀ x ∈ ([139,142,151] : List ℕ),
        ∀ y ∈ ([139,142,151] : List ℕ), x ≠ y →
        extra i a b x = true ∨ extra i a b y = true) := by
  decide +kernel

lemma small_family {H : Finset (Finset ℕ)} {C}
    (hc : C ∈ H) (hk : H.card ≤ 2) (hr : resistant posS H) :
    injS posS (insert C oldS) := by
  have h1 : (H.erase C).card ≤ 1 := by rw [card_erase_of_mem hc]; omega
  obtain ⟨E,hE,he⟩ : ∃ E ∈ H, ∀ U ∈ H, U ≠ E → U = C := by
    by_cases h : (H.erase C).Nonempty
    · obtain ⟨E,hE⟩ := h
      refine ⟨E,(mem_erase.mp hE).2,?_⟩
      intro U hU hne
      by_contra hnc
      exact hne ((card_le_one.mp h1) U (mem_erase.mpr ⟨hnc,hU⟩) E hE)
    · refine ⟨C,hc,?_⟩
      intro U hU hne
      exact False.elim (h ⟨U,mem_erase.mpr ⟨hne,hU⟩⟩)
  intro w v hw hv hs
  apply hr E (mem_union_right _ hE) w v hw hv
  intro U hU
  obtain ⟨hne,hm⟩ := mem_erase.mp hU
  apply hs
  exact mem_insert.mpr ((mem_union.mp hm).elim Or.inr fun h => Or.inl (he U h hne))

lemma edge_of_cut {C} (hc : C ∈ cutsS) : ∃ c : Edge, Basic c ∧ pairSet c = C := by
  obtain ⟨hs,hcard⟩ := mem_powersetCard.mp (mem_filter.mp hc).1
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
  have ha : a ∈ D := hs (by simp)
  have hb : b ∈ D := hs (by simp)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨(a,b),⟨ha,hb,h⟩,rfl⟩
  · exact ⟨(b,a),⟨hb,ha,h⟩,pair_comm b a⟩

lemma extra_anchor {k : ℕ} {Z : Finset ℕ} (h : req k Z)
    {p : Pattern} (hp : p ∈ patterns) {i} (hi : i ∈ p.flips)
    {c : Edge} (hc : Basic c) (ht : pairSet c ∈ cutsS)
    (ho : k ≤ 2 → injS posS (insert (pairSet c) oldS))
    (hd : p.d c.1 + p.d c.2 ≠ 0) (hb : blocks p c.1 c.2 ≠ true)
    (hs : pairSet c ⊆ R i) : ∃ x ∈ Z, x ∈ R i ∧ x ∉ pairSet c := by
  have hi' : i ∈ I := mem_range.mpr ((verified_mem hp).2.1 i hi)
  have hm (x) (hx : x ∈ pairSet c) : x ∈ rows i := by
    rw [← List.mem_toFinset,tab hi']
    exact hs hx
  have he := extras p hp i hi c.1 (hm _ (by simp [pairSet])) c.2
    (hm _ (by simp [pairSet])) ((eligible_iff hc.1 hc.2.1).mpr ⟨hc.2.2,ht⟩) hd hb
  have takeExtra {x} (hx : x ∈ Z) (he : extra i c.1 c.2 x = true) :
      ∃ x ∈ Z, x ∈ R i ∧ x ∉ pairSet c := by
    simp only [extra,Bool.and_eq_true,bne_iff_ne,bit hi'] at he
    exact ⟨x,hx,he.1.1,by simp [pairSet,he.1.2,he.2]⟩
  rcases he with he | ⟨hn,he⟩ | ⟨h63,he⟩
  · exact takeExtra h.1 he
  · have hk : 3 ≤ k := by
      by_contra! hk
      exact hn ((okPosPair_iff hc.2.2.ne).mpr ((posS_iff ht).mp (ho (by omega))))
    exact he.elim (takeExtra (h.2.2 hk).1) (takeExtra (h.2.2 hk).2)
  · rcases h.2.1 with hz | hz
    · exact takeExtra hz h63
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hz
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    exact (he x (by simpa using hx') y (by simpa using hy') hxy).elim
      (takeExtra hx) (takeExtra hy)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma find_pattern {E : Finset ℕ} {w v} (hw : goodS w) (hv : goodS v)
    (hn : ¬ eqDS w v) (hs : ∀ i ∈ I, R i ≠ E → equalSq w v (R i)) :
    ∃ p ∈ patterns, RowsAgree p.er w v ∧ Flipped p.er w v = p.flips.toFinset ∧
      ∀ i ∈ I, R i ≠ E → i ∈ I.erase p.er := by
  have h179 {i} (hi : i ∈ I) : i ≠ 179 := (mem_range.mp hi).ne
  by_cases he : E ∈ oldS
  · obtain ⟨e,hei,rfl⟩ := mem_image.mp he
    have ha : RowsAgree e w v := by
      intro i hi
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      rw [← readout,← readout]
      exact hs i hi (fun h => hne (OA07Frame.distinct hi hei h))
    obtain ⟨p,hp,hr,hh,hf⟩ := match_pattern hei hw hv hn ha
    refine ⟨p,hp,hh,hf,?_⟩
    intro i hi h
    refine mem_erase.mpr ⟨?_,hi⟩
    rcases hr with hr|hr
    · exact fun heq => h (congrArg R (heq.trans hr))
    · rw [hr]; exact h179 hi
  have ha : RowsAgree 179 w v := by
    intro i hi
    have hi' := (mem_erase.mp hi).2
    rw [← readout,← readout]
    exact hs i hi' fun h => he (h ▸ mem_image_of_mem R hi')
  have hm : (179, Flipped 179 w v) ∈ OF01Proof.P20 :=
    OF01Proof.mem_P20_of_good (by decide : 179 < 180) hw hv hn ha rfl (Or.inl rfl)
  rw [catalogue,List.mem_toFinset,List.mem_map] at hm
  obtain ⟨p,hp,h⟩ := hm
  change (p.er,p.flips.toFinset) = _ at h
  obtain ⟨heq,hf⟩ := Prod.mk.inj h
  refine ⟨p,hp,by rw [heq]; exact ha,by rw [heq,hf],?_⟩
  intro i hi _
  rw [heq]
  exact mem_erase.mpr ⟨h179 hi,hi⟩

lemma meet_once {k : ℕ} {Z : Finset ℕ} (h : req k Z)
    {p : Pattern} (hp : p ∈ patterns) {i} (hi : i ∈ p.flips)
    {C} (ht : C ∈ cutsS) (ho : k ≤ 2 → injS posS (insert C oldS))
    {w v} (hw : anchored Z w) (hv : anchored Z v) (hn : ¬ eqDS w v)
    (hs : RowsAgree p.er w v) (hf : Flipped p.er w v = p.flips.toFinset)
    (he : equalSq w v C) (hne : linS C w ≠ linS C v)
    (hh : OF01Proof.Half (w+v) C) : (C ∩ R i).card = 1 := by
  obtain ⟨c,hc,rfl⟩ := edge_of_cut ht
  have hi' : i ∈ I := mem_range.mpr ((verified_mem hp).2.1 i hi)
  obtain ⟨r,_,hd⟩ := scaled hp hn hf
  have hnc : p.d c.1 + p.d c.2 ≠ 0 := by
    intro hz
    have hdelta := pair_delta (verified_mem hp) hc.1 hc.2.1 hc.2.2.ne hd
    rw [hz,Int.cast_zero,mul_zero] at hdelta
    exact hne (sub_eq_zero.mp hdelta)
  have hb : blocks p c.1 c.2 ≠ true := fun hbl =>
    rules_out hp hc.1 hc.2.1 hc.2.2.ne (Bool.and_eq_true_iff.mpr
      ⟨bne_iff_ne.mpr hnc,hbl⟩) hw.1 hv.1 hn hs hf he
  by_cases ha : c.1 ∈ R i
  · by_cases hb' : c.2 ∈ R i
    · have hsub : pairSet c ⊆ R i := insert_subset ha (singleton_subset_iff.mpr hb')
      obtain ⟨x,hx,hxi,hxo⟩ := extra_anchor h hp hi hc ht ho hnc hb hsub
      have scene := OF01Proof.make_scene hw.1.1 hv.1.1 hw.1.2 hs
      have hbal := scene.bal i (by rw [active_eq hf,List.mem_toFinset]; exact hi)
      have hlive : x ∈ OF01Proof.live (w+v) :=
        mem_filter.mpr ⟨inside i hxi,add_pos (hw.2 x hx) (hv.2 x hx)⟩
      exact False.elim (hxo (OF01Proof.vanish scene hsub (inside i)
        (by unfold OF01Proof.Half at hh hbal; linarith only [hh,hbal]) hlive hxi))
    have heq : pairSet c ∩ R i = {c.1} := by
      ext x
      simp only [pairSet,mem_inter,mem_insert,mem_singleton]
      grind
    rw [heq,card_singleton]
  · by_cases hb' : c.2 ∈ R i
    · have heq : pairSet c ∩ R i = {c.2} := by
        ext x
        simp only [pairSet,mem_inter,mem_insert,mem_singleton]
        grind
      rw [heq,card_singleton]
    exfalso
    apply hb
    apply List.any_eq_true.mpr
    refine ⟨i,hi,?_⟩
    have h1 : (rb i).testBit c.1 = false := Bool.eq_false_iff.mpr (mt (bit hi' _).mp ha)
    have h2 : (rb i).testBit c.2 = false := Bool.eq_false_iff.mpr (mt (bit hi' _).mp hb')
    simp [h1,h2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma sufficient {k : ℕ} (_hk : 2 ≤ k) {Z : Finset ℕ} (hZ : Z ⊆ D) (h : req k Z) :
    same k Z := by
  intro H hH hk
  have hsub : H ⊆ cutsS := mem_powerset.mp hH
  constructor
  · intro hr E hE w v hw hv hs
    have anc {u} (hu : posS u) : anchored Z u :=
      ⟨goodS_of_posS hu,fun x hx => hu x (hZ hx)⟩
    exact hr E hE w v (anc hw) (anc hv) hs
  intro hr E hE w v hw hv hs
  by_contra hn
  have oldEq (i) (hi : i ∈ I) (hne : R i ≠ E) : equalSq w v (R i) :=
    hs _ (mem_erase.mpr ⟨hne,mem_union_left _ (mem_image_of_mem R hi)⟩)
  obtain ⟨p,hp,ha,hf,hsurv⟩ := find_pattern hw.1 hv.1 hn oldEq
  let L := (H.erase E).filter fun C => linS C w ≠ linS C v
  have measured {C} (hc : C ∈ H.erase E) : equalSq w v C := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hc
    exact hs _ (mem_erase.mpr ⟨hne,mem_union_right _ hm⟩)
  have cut {C} (hc : C ∈ L) : C ∈ cutsS :=
    hsub (mem_erase.mp (mem_filter.mp hc).1).2
  have hL (C) (hc : C ∈ L) : C ⊆ D ∧ C.card = 2 :=
    mem_powersetCard.mp (mem_filter.mp (cut hc)).1
  have half {C} (hc : C ∈ L) : OF01Proof.Half (w+v) C := by
    obtain ⟨hm,hne⟩ := mem_filter.mp hc
    have he := (sq_eq_sq_iff_eq_or_eq_neg.mp (measured hm)).resolve_left hne
    have hC := (hL C hc).1
    rw [linS,linS,lin_eq_score_gen _ hC,lin_eq_score_gen _ hC] at he
    simp only [OF01Proof.Half,Pi.add_apply,sum_add_distrib]
    linarith only [he]
  have hU (C) (hc : C ∈ L) (i) (hi : i ∈ p.flips) : (C ∩ R i).card = 1 := by
    obtain ⟨hm,hne⟩ := mem_filter.mp hc
    exact meet_once h hp hi (cut hc)
      (fun h2 => small_family (mem_erase.mp hm).2 (hk.trans h2) hr)
      hw hv hn ha hf (measured hm) hne (half hc)
  obtain ⟨r,hr0,hd⟩ := scaled hp hn hf
  have hP (C) (hc : C ∈ L) (B) (hb : B ∈ L) : ¬ Disjoint C B := by
    intro hdis
    have scene := OF01Proof.make_scene hw.1.1 hv.1.1 hw.1.2 ha
    have hfull := OF01Proof.full scene (hL C hc).1 (hL B hb).1 (half hc) (half hb) hdis
    have hnum := of_decide_eq_true (List.all_eq_true.mp enough _ hp)
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hnum
    have hinc : ((List.range 171).filter fun x => p.d x != 0).toFinset ⊆ C ∪ B := by
      intro x hx
      simp only [List.mem_toFinset,List.mem_filter,List.mem_range,bne_iff_ne] at hx
      have hxD : x ∈ D := mem_range.mpr hx.1
      apply hfull
      apply scene.incl
      exact mem_filter.mpr ⟨hxD,by rw [hd _ hxD]; exact mul_ne_zero hr0 (Int.cast_ne_zero.mpr hx.2)⟩
    have hle := hnum.trans ((card_le_card hinc).trans (card_union_le _ _))
    rw [(hL C hc).2,(hL B hb).2] at hle
    omega
  obtain ⟨w',v',hw',hv',hn',ha',⟨t,ht⟩,hnew⟩ := star hp hL hU hP
  apply hn' (hr E hE w' v' hw' hv' ?_)
  intro C hc
  obtain ⟨hne,hm⟩ := mem_erase.mp hc
  rcases mem_union.mp hm with hold | hnewC
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hold
    rw [linS,linS,readout,readout]
    exact ha' _ (hsurv i hi hne)
  by_cases hlin : linS C w = linS C v
  · obtain ⟨c,bc,rfl⟩ := edge_of_cut (hsub hnewC)
    apply flat_eq hp ht bc
    apply beq_iff_eq.mpr
    have hdelta := pair_delta (verified_mem hp) bc.1 bc.2.1 bc.2.2.ne hd
    have hz := hdelta.symm.trans (sub_eq_zero.mpr hlin)
    exact Int.cast_injective ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (by norm_num) hr0))
  exact hnew C (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hnewC⟩,hlin⟩)

end
end OM03

-- The mass and positive-test arguments adapt the OF04 proofs by kanfanle233.
namespace OM03
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

lemma anchored_mass {p : Pattern} (hp : p ∈ patterns) {z : ℕ} {Z : Finset ℕ}
    (hZ : ∀ x ∈ Z, |p.d x| < getS20 z x)
    (hz : correct false p z = true) :
    ∃ w v, anchored Z w ∧ anchored Z v ∧ ¬ eqDS w v ∧ RowsAgree p.er w v ∧
      ∀ c : Edge, Basic c → (flat p c = true ∨ fits z c = true) → equalSq w v (pairSet c) := by
  let m := getS20 z
  let w := realVec m + realVec p.d
  let v := realVec m - realVec p.d
  simp only [correct, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at hz
  obtain ⟨⟨⟨h1,h2⟩,ht⟩,h3⟩ := hz
  have valid {u : ℕ → ℝ} (hu : ∀ x, (m x : ℝ) - |(p.d x : ℝ)| ≤ u x) : anchored Z u := by
    refine ⟨good_of_mass h1 h2 hu, ?_⟩
    intro x hx
    have hl : |(p.d x : ℝ)| < (m x : ℝ) := by exact_mod_cast hZ x hx
    exact (sub_pos.mpr hl).trans_le (hu x)
  have hw : anchored Z w := valid fun x => by
    change (m x : ℝ) - |(p.d x : ℝ)| ≤ (m x : ℝ) + (p.d x : ℝ)
    linarith only [neg_le_abs (p.d x : ℝ)]
  have hv : anchored Z v := valid fun x => sub_le_sub_left (le_abs_self (p.d x : ℝ)) (m x : ℝ)
  have h := verified_mem hp
  have hn : ¬ eqDS w v := by
    intro heq
    have hz : ∑ x ∈ R p.pivot, realVec p.d x = 0 := by
      apply sum_eq_zero
      intro x hx
      have ht : realVec m x + realVec p.d x = realVec m x - realVec p.d x := heq x (inside _ hx)
      linarith
    rw [real_part _ (mem_range.mpr h.2.2.2.1.1)] at hz
    exact h.2.2.2.1.2 (Int.cast_injective hz)
  refine ⟨w,v,hw,hv,hn,?_,?_⟩
  · intro i hi
    obtain ⟨hne,hiI⟩ := mem_erase.mp hi
    have ha' : score w i = score (realVec m) i + score (realVec p.d) i := by
      simp only [w, score, Pi.add_apply, sum_add_distrib]
      ring
    have hb' : score v i = score (realVec m) i - score (realVec p.d) i := by
      simp only [v, score, Pi.sub_apply, sum_sub_distrib]
      ring
    rw [ha',hb']
    rcases (h.2.2.1 i (mem_range.mp hiI)).resolve_left hne with hf | hz
    · have hm : 2 * part m i = total m := h3 i hf
      have hm' : score (realVec m) i = 0 := by
        rw [score, real_sum, real_part _ hiI, ← hm]
        push_cast
        ring
      rw [hm']; ring
    · have hd : score (realVec p.d) i = 0 := by
        rw [score, real_sum, real_part _ hiI, h.1, hz]
        norm_num
      rw [hd]; ring
  · intro c hc hc'
    rcases hc' with hf | hf
    · apply flat_eq hp (r := 2) _ hc hf
      intro x _
      simp only [w,v,Pi.sub_apply,Pi.add_apply]
      ring
    have hm : 2 * (m c.1 + m c.2) = total m := beq_iff_eq.mp hf
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    right
    have hab := pair_sub hc.1 hc.2.1
    rw [pairSet,linS,linS,lin_eq_score_gen _ hab,lin_eq_score_gen _ hab]
    simp only [w,v, Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib]
    rw [real_sum m, ← hm, sum_pair hc.2.2.ne]
    simp only [realVec,Int.cast_mul,Int.cast_ofNat,Int.cast_add]
    ring

lemma pos_miss {p : Pattern} (hp : p ∈ patterns) {w v : ℕ → ℝ}
    (hw : posS w) (hv : posS v) (hn : ¬ eqDS w v) (hs' : RowsAgree p.er w v)
    (hf : Flipped p.er w v = p.flips.toFinset) {u : Edge}
    (hu : Basic u) (hu' : equalSq w v (pairSet u)) : miss true p u = true := by
  have hgw := goodS_of_posS hw
  have hgv := goodS_of_posS hv
  have h := verified_mem hp
  obtain ⟨r,hr,hdif⟩ := scaled hp hn hf
  have scene := OF01Proof.make_scene hgw.1 hgv.1 hgw.2 hs'
  have bal {i : ℕ} (hi : i ∈ p.flips) : OF01Proof.Half (w+v) (R i) :=
    scene.bal i (by rw [active_eq hf,List.mem_toFinset]; exact hi)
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
      miss true p u = true := by
    by_cases hz : flat p u = true
    · exact flat_miss true hz
    have hb : blocks p u.1 u.2 ≠ true := by
      intro hbl
      have hpass : passes p u.1 u.2 = true :=
        Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (fun h => hz (beq_iff_eq.mpr h)),hbl⟩
      exact rules_out hp hu.1 hu.2.1 hu.2.2.ne hpass hgw hgv hn hs' hf hu'
    have hc' : (true && contained p u) ≠ true := by
      intro hct
      obtain ⟨ht',hcon⟩ := Bool.and_eq_true_iff.mp hct
      obtain ⟨i,hi,hdata⟩ := List.any_eq_true.mp hcon
      have hi' : i ∈ I := mem_range.mpr (h.2.1 _ hi)
      simp only [Bool.and_eq_true,List.any_eq_true,bne_iff_ne,bit hi'] at hdata
      obtain ⟨⟨ha,hb'⟩,x,hx,hxa,hxb⟩ := hdata
      have hiX : x ∈ R i := by rw [← tab hi',List.mem_toFinset]; exact hx
      have hX := inside _ hiX
      have hl : x ∈ OF01Proof.live (w+v) := by
        have hw' : posS w := hw
        exact mem_filter.mpr ⟨hX,add_pos_of_pos_of_nonneg (hw' x hX) (hgv.1 x hX)⟩
      have hsu : pairSet u ⊆ R i := insert_subset ha (singleton_subset_iff.mpr hb')
      have hhit := OF01Proof.vanish scene hsu (inside i)
        (by have h1 := half hu hu' hz; have h2 := bal hi
            unfold OF01Proof.Half at h1 h2; linarith only [h1,h2]) hl hiX
      simp [pairSet,hxa,hxb] at hhit
    simp [miss,hb,hc']
  exact fail hu hu'

def legal (u : Edge) : Bool :=
  decide (u.1 < 171) && decide (u.2 < 171) && eligible u.1 u.2

lemma legal_spec {u : Edge} (hu : legal u = true) :
    Basic u ∧ pairSet u ∈ cutsS := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hu
  have ha : u.1 ∈ D := mem_range.mpr hu.1.1
  have hb : u.2 ∈ D := mem_range.mpr hu.1.2
  have he := (eligible_iff ha hb).mp hu.2
  exact ⟨⟨ha,hb,he.1⟩,he.2⟩

def pack (L : List Edge) := (L.map pairSet).toFinset

lemma in_pack {L : List Edge} {C} :
    C ∈ pack L ↔ ∃ u ∈ L, pairSet u = C := by
  rw [pack, List.mem_toFinset,List.mem_map]

def robust (L : List Edge) : Bool :=
  L.all legal &&
  (L.all fun c => L.any fun e => e != c && okPosPair e.1 e.2) &&
  (patterns.all fun p => L.any fun u => !miss true p u)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma robust_spec {L : List Edge} (hl : robust L = true) :
    pack L ∈ cutsS.powerset ∧ resistant posS (pack L) := by
  simp only [robust,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,bne_iff_ne,
    Bool.not_eq_true'] at hl
  obtain ⟨⟨hl,hn⟩,ht⟩ := hl
  have hsub : pack L ⊆ cutsS := by
    intro C hc
    obtain ⟨u,hu,rfl⟩ := in_pack.mp hc
    exact (legal_spec (hl _ hu)).2
  refine ⟨mem_powerset.mpr hsub,?_⟩
  intro E hE w v hw hv hs
  rcases mem_union.mp hE with ho | hnew
  · obtain ⟨e,he,rfl⟩ := mem_image.mp ho
    by_contra hne
    have hr : RowsAgree e w v := by
      intro i hi
      obtain ⟨hie,hi⟩ := mem_erase.mp hi
      rw [← readout,← readout]
      exact hs _ (mem_erase.mpr ⟨fun heq => hie (OA07Frame.distinct hi he heq),
        mem_union_left _ (mem_image_of_mem R hi)⟩)
    obtain ⟨p,hp,_,hs',hf⟩ := match_pattern he (goodS_of_posS hw) (goodS_of_posS hv) hne hr
    obtain ⟨u,hu,hmiss⟩ := ht _ hp
    have hmem : pairSet u ∈ pack L := in_pack.mpr ⟨u,hu,rfl⟩
    have hnot : pairSet u ≠ R e := fun h => new_cut (hsub hmem) (h.symm ▸ mem_image_of_mem R he)
    have hsq := hs _ (mem_erase.mpr ⟨hnot,mem_union_right _ hmem⟩)
    have hm := pos_miss hp hw hv hne hs' hf (legal_spec (hl _ hu)).1 hsq
    simp [hm] at hmiss
  · obtain ⟨c,hc,rfl⟩ := in_pack.mp hnew
    obtain ⟨u,hu,hne,hok⟩ := hn c hc
    obtain ⟨bu,hcut⟩ := legal_spec (hl _ hu)
    have hnoc := new_cut (legal_spec (hl _ hc)).2
    have hinj := (posS_iff hcut).mpr ((okPosPair_iff bu.2.2.ne).mp hok)
    apply hinj w v hw hv
    intro C hC
    apply hs
    rcases mem_insert.mp hC with rfl | ho
    · exact mem_erase.mpr ⟨fun h => hne (edge_inj bu (legal_spec (hl _ hc)).1 h),
        mem_union_right _ (in_pack.mpr ⟨u,hu,rfl⟩)⟩
    · exact mem_erase.mpr ⟨fun h => hnoc (h ▸ ho),mem_union_left _ ho⟩

structure Certificate where
  L : List Edge
  idx : ℕ
  del : Edge
  zeros : List ℕ
  mass : ℕ

def validCert (c : Certificate) : Bool :=
  robust c.L &&
  match patterns[c.idx]? with
  | none => false
  | some p =>
      correct false p c.mass &&
      ((List.range 171).all fun x => c.zeros.contains x || decide (|p.d x| < getS20 c.mass x)) &&
      (decide (p.er < 179) || c.L.contains c.del) &&
      (c.L.all fun u => (p.er == 179 && u == c.del) || flat p u || fits c.mass u)

set_option maxRecDepth 8192 in
lemma force_zero {Z : Finset ℕ} {k : ℕ} (hZ : Z ⊆ D) (h : same k Z)
    (c : Certificate) (hc : validCert c = true) (hlen : c.L.length ≤ k) :
    ∃ x ∈ c.zeros, x ∈ Z := by
  by_contra hno
  unfold validCert at hc
  obtain ⟨hrob,hcheck⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hsub,hpos⟩ := robust_spec hrob
  have hsize : (pack c.L).card ≤ k := by
    apply (List.toFinset_card_le _).trans
    rwa [List.length_map]
  have hwk := (h _ hsub hsize).mpr hpos
  have hlegal := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hrob).1).1
  cases hp' : patterns[c.idx]? with
  | none => simp only [hp', Bool.false_eq_true] at hcheck
  | some p =>
    have hp := List.mem_of_getElem? hp'
    simp only [hp',Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
      List.contains_iff_mem,decide_eq_true_eq,beq_iff_eq] at hcheck
    obtain ⟨⟨⟨hcorrect,hstrict⟩,hdel⟩,hfits⟩ := hcheck
    have hbound : ∀ x ∈ Z, |p.d x| < getS20 c.mass x := by
      intro x hx
      exact (hstrict x (List.mem_range.mpr (mem_range.mp (hZ hx)))).resolve_left
        (fun h0 => hno ⟨x,h0,hx⟩)
    obtain ⟨w,v,hw,hv,hn,hrow,hpair⟩ := anchored_mass hp hbound hcorrect
    let E := if p.er = 179 then pairSet c.del else R p.er
    have hlt : p.er < 180 := (OF01Proof.pos_witness_of_mem_P20 (index_ok hp)).1
    have hm : E ∈ oldS ∪ pack c.L := by
      unfold E
      split
      · rename_i he
        exact mem_union_right _ (in_pack.mpr ⟨c.del,hdel.resolve_left (by omega),rfl⟩)
      · exact mem_union_left _ (mem_image_of_mem R (mem_range.mpr (by omega : p.er < 179)))
    apply hn (hwk E hm w v hw hv ?_)
    intro U hU
    obtain ⟨hne,hmem⟩ := mem_erase.mp hU
    rcases mem_union.mp hmem with ho | hu
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ho
      have hi' : i < 179 := mem_range.mp hi
      have hne' : i ≠ p.er := by
        intro he
        apply hne
        simp [E,show p.er ≠ 179 by omega,he]
      rw [linS,linS,readout,readout]
      exact hrow _ (mem_erase.mpr ⟨hne',hi⟩)
    · obtain ⟨u,huL,rfl⟩ := in_pack.mp hu
      apply hpair u (legal_spec (List.all_eq_true.mp hlegal _ huL)).1
      rcases hfits u huL with (⟨her,he⟩ | hf) | hb
      · exact (hne (by simp [E,her,he])).elim
      · exact Or.inl hf
      · exact Or.inr hb

def ex49 : Certificate :=
  ⟨[(88, 92), (134, 135)], 2, (134,135), [49],
    0x80064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006483fac800648006480064801f480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648000080064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma ex49_ok : validCert ex49 = true := by decide +kernel

def ex36 : Certificate :=
  ⟨[(113, 128), (85, 144), (87, 133)], 5, (134,135), [36],
    0x800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064801908006480064800648006480064800648006480064800648006480064800648006480064840108006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480000800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma ex36_ok : validCert ex36 = true := by decide +kernel

def ex7 : Certificate :=
  ⟨[(128, 169), (104, 147), (104, 153)], 7, (134,135), [7],
    0x80064800c880064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064840d88006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648000080064800648006480064800648006480064⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma ex7_ok : validCert ex7 = true := by decide +kernel

def ex139 : Certificate :=
  ⟨[(139, 141), (75, 140)], 18, (134,135), [63, 142, 151],
    0x800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648000080064800648006480064800648006480064800648000083a9880064809c480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480000800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064803e88006480064800648006480064800648006480064⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma ex139_ok : validCert ex139 = true := by decide +kernel

def ex142 : Certificate :=
  ⟨[(141, 142), (75, 140)], 18, (134,135), [63, 139, 151],
    0x80064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800008006480064800648006480064800648006480064809c483a98800648000080064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480000800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064803e88006480064800648006480064800648006480064⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma ex142_ok : validCert ex142 = true := by decide +kernel

def ex151 : Certificate :=
  ⟨[(141, 151), (75, 140)], 18, (134,135), [63, 139, 142],
    0x80064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064809c480064800648006480064800648006480064800648000083a98800648000080064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480000800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064800648006480064803e88006480064800648006480064800648006480064⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma ex151_ok : validCert ex151 = true := by decide +kernel

lemma necessary {k : ℕ} (hk : 2 ≤ k) {Z : Finset ℕ} (hZ : Z ⊆ D)
    (h : same k Z) : req k Z := by
  refine ⟨?_,?_,?_⟩
  · have hh := force_zero hZ h ex49 ex49_ok hk
    simpa [ex49] using hh
  · by_cases h63 : 63 ∈ Z
    · exact Or.inl h63
    right
    have a := force_zero hZ h ex139 ex139_ok hk
    have b := force_zero hZ h ex142 ex142_ok hk
    have c := force_zero hZ h ex151 ex151_ok hk
    simp only [ex139,ex142,ex151,List.mem_cons,List.not_mem_nil,or_false,
      or_and_right,exists_or,exists_eq_left,h63,false_or] at a b c
    have lower {i j : ℕ} (hi : i ∈ ({139,142,151} : Finset ℕ)) (hj : j ∈ ({139,142,151} : Finset ℕ))
        (hne : i ≠ j) (h1 : i ∈ Z) (h2 : j ∈ Z) : 2 ≤ (Z ∩ {139,142,151}).card := by
      have hs : ({i,j} : Finset ℕ) ⊆ Z ∩ {139,142,151} :=
        insert_subset (mem_inter.mpr ⟨h1,hi⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2,hj⟩))
      simpa [card_pair hne] using card_le_card hs
    by_cases h139 : 139 ∈ Z
    · by_cases h142 : 142 ∈ Z
      · exact lower (by decide) (by decide) (by decide) h139 h142
      · have h151 : 151 ∈ Z := by tauto
        exact lower (by decide) (by decide) (by decide) h139 h151
    · have h142 : 142 ∈ Z := by tauto
      have h151 : 151 ∈ Z := by tauto
      exact lower (by decide) (by decide) (by decide) h142 h151
  · intro h3
    constructor
    · have hh := force_zero hZ h ex7 ex7_ok h3
      simpa [ex7] using hh
    · have hh := force_zero hZ h ex36 ex36_ok h3
      simpa [ex36] using hh

end
end OM03

-- Conversion of the frozen data follows Of03.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in

theorem Conjectures.TriangleLogSaving.Om03 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let old := I.image r
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
let inj := fun (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → (∀ C ∈ H, (lin C w)^2 = (lin C v)^2) → eqD w v
let works := fun p (H : Finset (Finset ℕ)) =>
  ∀ E ∈ old ∪ H, inj p ((old ∪ H).erase E)
let anchored := fun (Z : Finset ℕ) (w : ℕ → ℝ) => good w ∧ ∀ x ∈ Z, 0 < w x
∀ k : ℕ, 2 ≤ k → ∀ Z ∈ D.powerset,
  (∀ H ∈ cuts.powerset, H.card ≤ k → (works (anchored Z) H ↔ works pos H)) ↔
  49 ∈ Z ∧ (63 ∈ Z ∨ 2 ≤ (Z ∩ {139,142,151}).card) ∧ (3 ≤ k → 7 ∈ Z ∧ 36 ∈ Z)) := by
  intro D' I' tape' r' lin' pos' good' eqD' A' B' enc' old' cuts' inj' works' anchored'
  have hflt : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter ℕ p d1 s = @Finset.filter ℕ p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hA : A' = OF02Frame.ASet := by
    ext x; simp only [A', OF02Frame.ASet, Finset.mem_insert, Finset.mem_singleton]
  have hB : B' = OF02Frame.BSet := by
    ext x; simp only [B', OF02Frame.BSet, Finset.mem_insert, Finset.mem_singleton]
  have hrow : ∀ i ∈ OA07Frame.I, r' i = OA07Frame.R i := fun i hi => by
    have h1 : r' i = OA07Frame.oldRow i := by
      dsimp only [r', OA07Frame.oldRow, D', OA07Frame.D, tape', OA07Frame.tape]
      exact hflt _ _ _ _
    exact h1.trans (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))
  have hold : old' = OF02Frame.oldS := by
    ext U
    simp only [old', OF02Frame.oldS, I', OA07Frame.I, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hrow i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hrow i hi⟩
  have henc : ∀ U, enc' U ↔ OF02Frame.encS U := by
    intro U
    dsimp only [enc', OF02Frame.encS]
    exact and_congr
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hA]))))
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hB]))))
  have hcuts : cuts' = OF02Frame.cutsS := by
    ext C
    dsimp only [cuts', OF02Frame.cutsS]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    refine and_congr Iff.rfl (and_congr (henc C) (by rw [hold]))
  have hlin : ∀ U w, lin' U w = OF02Frame.linS U w := by
    intro U w
    dsimp only [lin', OF02Frame.linS, D', OA07Frame.D]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hpos_eq : ∀ w, pos' w ↔ OF02Frame.posS w := fun _ => Iff.rfl
  have hgood_eq : ∀ w, good' w ↔ OF02Frame.goodS w := by
    intro w
    change good' w ↔ OF02Frame.goodS w
    dsimp only [good', OF02Frame.goodS, D', OA07Frame.D, OF02Frame.live]
    rw [hflt (Finset.range 171) (fun x => 0 < w x) _ (Classical.decPred _)]
  have hinj : ∀ (q : (ℕ → ℝ) → Prop) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ q w) →
      ∀ H, inj' p H ↔ OF02Frame.injS (q) H := by
    intro q p hp H
    constructor
    · intro h w v hw hv hsq
      exact h w v ((hp w).mpr hw) ((hp v).mpr hv) fun C hC => by
        rw [hlin, hlin]; exact hsq C hC
    · intro h w v hw hv hsq
      exact h w v ((hp w).mp hw) ((hp v).mp hv) fun C hC => by
        rw [← hlin, ← hlin]; exact hsq C hC
  have hworks : ∀ (q : (ℕ → ℝ) → Prop) (p : (ℕ → ℝ) → Prop), (∀ w, p w ↔ q w) →
      ∀ H, works' p H ↔ OM03.resistant q H := by
    intro q p hp H
    dsimp only [works', OM03.resistant]
    constructor
    · intro h E hE
      have hi := (hinj q p hp _).mp (h E (by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [hold]))
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]
    · intro h E hE
      have hE' : E ∈ OF02Frame.oldS ∪ H := by
        rw [@Finset.mem_union]; rw [@Finset.mem_union] at hE; rwa [← hold]
      have hi := (hinj q p hp _).mpr (h E hE')
      convert hi using 1
      ext U
      rw [@Finset.mem_erase, @Finset.mem_erase, @Finset.mem_union, @Finset.mem_union, hold]

  intro k hk Z hZ
  have hz : Z ⊆ OA07Frame.D := Finset.mem_powerset.mp hZ
  have ha : ∀ w, anchored' Z w ↔ OM03.anchored Z w :=
    fun w => and_congr (hgood_eq w) Iff.rfl
  have hm : (∀ H ∈ cuts'.powerset, H.card ≤ k →
      (works' (anchored' Z) H ↔ works' pos' H)) ↔ OM03.same k Z := by
    simp only [OM03.same,hcuts,hworks (OM03.anchored Z) (anchored' Z) ha,
      hworks OF02Frame.posS pos' hpos_eq]
  rw [hm]
  refine (Iff.intro (OM03.necessary hk hz) (OM03.sufficient hk hz)).trans ?_
  unfold OM03.req
  refine and_congr Iff.rfl (and_congr (or_congr Iff.rfl ?_) Iff.rfl)
  apply iff_of_eq
  apply congrArg (fun n : ℕ => 2 ≤ n)
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
