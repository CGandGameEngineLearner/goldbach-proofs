import Conjectures.TriangleLogSaving.Kb02.Rows

/- SPDX-License-Identifier: Apache-2.0
   Mass and support arguments adapted to the modified design from alkaid910's
   goldbach-proofs Jr06 (SHA256 1ec332bb05816800c5c74899e7e640c960be76a1674433b75f03d15f48e75776).
   This module is independent of the number of parent blocks. -/
namespace Extra
open Finset
open JRSeven (D)
def fits (x : ℕ) (U V : Finset ℕ) : Prop :=
  (Disjoint U V → x ∈ U ∪ V) ∧ (U ⊆ V → x ∉ V ∨ x ∈ U)
noncomputable def score (w : ℕ → ℝ) (i : ℕ) :=
  (∑ x ∈ D, w x) - 2 * ∑ x ∈ R i, w x

noncomputable section
open scoped Classical
def live (m : ℕ → ℝ) := D.filter fun x => 0 < m x
def diff (d : ℕ → ℝ) := D.filter fun x => d x ≠ 0
def Half (m : ℕ → ℝ) (B : Finset ℕ) := 2 * ∑ x ∈ B, m x = ∑ x ∈ D, m x
def active (e : ℕ) (d : ℕ → ℝ) := (I.erase e).filter fun i => score d i ≠ 0

structure Scene (e : ℕ) (m d : ℕ → ℝ) : Prop where
  nn : ∀ x ∈ D, 0 ≤ m x
  incl : diff d ⊆ live m
  size : 3 ≤ (live m).card
  bal : ∀ i ∈ active e d, Half m (R i)

lemma act_in (e d) : active e d ⊆ I := (filter_subset ..).trans (erase_subset ..)
lemma pos_in (m) : live m ⊆ D := filter_subset _ _
lemma supp_in (d) : diff d ⊆ D := filter_subset _ _

variable {e : ℕ} {m d : ℕ → ℝ}

lemma vanish (h : Scene e m d) {A B : Finset ℕ} (ab : A ⊆ B) (hb : B ⊆ D)
    (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x) {z : ℕ} (hz : z ∈ live m)
    (bz : z ∈ B) : z ∈ A := by
  by_contra out
  have hh := sum_sdiff_eq_sub (f:=m) ab
  rw [eq,sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => h.nn x (hb (mem_sdiff.mp hx).1))).mp hh
  exact (mem_filter.mp hz).2.ne' (h0 z (mem_sdiff.mpr ⟨bz,out⟩))

lemma full (h : Scene e m d) {A B : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D)
    (u : Half m A) (v : Half m B) (hd : Disjoint A B) : live m ⊆ A ∪ B := by
  intro x hx
  apply vanish h (union_subset ha hb) Subset.rfl _ hx (pos_in _ hx)
  rw [sum_union hd]
  unfold Half at u v
  linarith

lemma bind (h : Scene e m d) {i j : ℕ}
    (hi : Half m (R i)) (hj : Half m (R j)) {x} (hx : x ∈ live m) :
    fits x (R i) (R j) := by
  refine ⟨fun hd => full h (inside i) (inside j) hi hj hd hx,?_⟩
  intro hs
  apply or_iff_not_imp_left.mpr
  intro hxj
  apply vanish h hs (inside j) _ hx (not_not.mp hxj)
  unfold Half at hi hj
  linarith

set_option maxRecDepth 4096 in
lemma mass_pos (h : Scene e m d) : 0 < ∑ x ∈ D, m x := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (live m).card by have := h.size;omega)
  exact sum_pos' (s:=D) (f:=m) h.nn ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

lemma restrict_sum {B C : Finset ℕ} (hb : B ⊆ D) (hc : diff d ⊆ C) :
    ∑ x ∈ B ∩ C, d x = ∑ x ∈ B, d x :=
  sum_subset inter_subset_left fun _ hx hout => by_contra fun hn =>
    hout (mem_inter.mpr ⟨hx,hc (mem_filter.mpr ⟨hb hx,hn⟩)⟩)

lemma one_nonzero {B : Finset ℕ} (hb : B ⊆ D) (hc : (B ∩ diff d).card = 1) :
    ∑ x ∈ B, d x ≠ 0 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have h : x ∈ diff d := (mem_inter.mp (show x ∈ B ∩ diff d by rw [hx];simp)).2
  rw [← restrict_sum hb (Subset.rfl : diff d ⊆ diff d),hx,sum_singleton]
  exact (mem_filter.mp h).2

lemma iso_bal (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0) {i} (hi : i ∈ I)
    (hne : i ≠ e) (hc : (R i ∩ diff d).card = 1) : Half m (R i) := by
  apply h.bal
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hi⟩,?_⟩
  have hn := one_nonzero (inside i) hc
  simp [score,hz,hn]

def light (m d : ℕ → ℝ) := (diff d).filter fun x => ¬ Half m {x}

lemma bright_unique (h : Scene e m d) {x y} (hx : x ∈ diff d) (hy : y ∈ diff d)
    (u : Half m {x}) (v : Half m {y}) : x = y := by
  by_contra ne
  have hx' : ({x} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hx)
  have hy' : ({y} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hy)
  have hc := h.size.trans (card_le_card (full h hx' hy' u v (by simpa using ne)))
  simp [card_pair ne] at hc

lemma light_size (h : Scene e m d) (hd : 3 ≤ (diff d).card) :
    1 < (light m d).card := by
  have hsub : light m d ⊆ diff d := filter_subset _ _
  have one : (diff d \ light m d).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hm⟩ := mem_sdiff.mp hy
    exact bright_unique h hx hy (by_contra fun e => hn (mem_filter.mpr ⟨hx,e⟩))
      (by_contra fun e => hm (mem_filter.mpr ⟨hy,e⟩))
  have := card_sdiff_add_card_eq_card hsub
  omega

lemma expose_light (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0)
    {B : Finset ℕ} (hs : live m ⊆ B) (x) (hx : x ∈ light m d)
    (i) (hi : i ∈ I) (he : R i ∩ B = {x}) : i = e := by
  by_contra ne
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  have hr : x ∈ R i := (mem_inter.mp (show x ∈ R i ∩ B by rw [he];simp)).1
  have hh : R i ∩ diff d = {x} := by
    apply Subset.antisymm
    · rw [← he]
      exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hr,hx⟩)
  have bal := iso_bal h hz hi ne (by rw [hh,card_singleton])
  have hsum : ∑ y ∈ R i ∩ B,m y = ∑ y ∈ R i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside i hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨inside i hy,hpos⟩)⟩)
  unfold Half at bal
  rw [← hsum,he] at bal
  exact hl bal

lemma no_bright (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0) (hc : 1 < (light m d).card)
    {i} (hi : i ∈ I) (hne : i ≠ e) (one : (R i ∩ light m d).card = 1)
    {y} (hy : y ∈ diff d) (hy' : Half m {y}) (out : y ∉ R i) : False := by
  have eq : R i ∩ diff d = R i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz
    obtain ⟨hr,hd⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hr,mem_filter.mpr ⟨hd,fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hz hi hne (by rw [eq,one])
  have sub := full h (inside i) (singleton_subset_iff.mpr (supp_in d hy)) hh hy' (by simpa using out)
  have inc : light m d ⊆ R i := by
    intro z hz
    obtain ⟨hd,hn⟩ := mem_filter.mp hz
    rcases mem_union.mp (sub (h.incl hd)) with hr|hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn
      exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one
  omega
lemma restrict_bal (h : Scene e m d) {B : Finset ℕ} (hs : live m ⊆ B)
    {i} (hi : Half m (R i)) : Half m (R i ∩ B) := by
  have eq : ∑ y ∈ R i ∩ B,m y = ∑ y ∈ R i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside i hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨inside i hy,hpos⟩)⟩)
  rw [Half,eq];exact hi

lemma readout (w : ℕ → ℝ) (i : ℕ) :
    (∑ x ∈ D, if x ∈ R i then -w x else w x) = score w i := by
  have e (x : ℕ) : (if x ∈ R i then -w x else w x) =
      w x - 2*(if x ∈ R i then w x else 0) := by split <;> ring
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,inter_eq_right.mpr (inside i)]
  rfl

lemma make_scene {w v : ℕ → ℝ} {e}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (he : ∀ i ∈ I, i ≠ e → score w i ^ 2 = score v i ^ 2) :
    Scene e (w+v) (w-v) := by
  constructor
  · exact fun x hx => add_nonneg (hw _ hx) (hv _ hx)
  · intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    change 0 < w x + v x
    change w x - v x ≠ 0 at hd
    rcases hd.lt_or_gt with a|a <;> linarith [hw x hx,hv x hx]
  · apply hc.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg hp (hv _ hx)⟩
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi ne)
    simp only [score,Half,Pi.sub_apply,Pi.add_apply,sum_add_distrib,sum_sub_distrib] at eq hn ⊢
    rcases eq with eq|eq
    · exact (hn (by linarith only [eq])).elim
    · linarith only [eq]
end

end Extra
