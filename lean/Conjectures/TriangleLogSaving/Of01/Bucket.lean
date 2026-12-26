import Conjectures.TriangleLogSaving.Of01.ScreenB
import Conjectures.TriangleLogSaving.Of01.Pairs

namespace OF01Proof
open OA07Frame Finset

def touch (i j : ℕ) : Prop := ¬ Disjoint (R i) (R j)

lemma touched {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (h : touch i j) :
    rb i &&& rb j ≠ 0 := by
  intro e
  obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp h
  have ht : (rb i &&& rb j).testBit x = true := by
    rw [Nat.testBit_and, Bool.and_eq_true, bit hi, bit hj]
    exact ⟨hx, hy⟩
  simp [e] at ht

lemma meeting {i j : ℕ} (h : touch i j) : rb (label i) &&& rb (label j) ≠ 0 := by
  obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp h
  exact touched (parent_in i) (parent_in j) (not_disjoint_iff.mpr ⟨x, par hx, par hy⟩)

structure Family (A : Finset ℕ) : Prop where
  rows : A ⊆ I
  hits : ∀ i ∈ A, ∀ j ∈ A, touch i j
  sep : Set.InjOn label (A : Set ℕ)

lemma Family.bound {A : Finset ℕ} (h : Family A) : A.card ≤ 3 := by
  by_contra! big
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ab, ac, ad, bc, bd, cd⟩ := three_lt_card_iff.mp big
  have same {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hn : i ≠ j) : joined (label i) (label j) :=
    ⟨fun eq => hn (h.sep hi hj eq), meeting (h.hits _ hi _ hj)⟩
  let f (i : ℕ) : Fin 28 := ⟨label i, label_lt i⟩
  exact noFour (f a) (f b) (same ha hb ab)
    (f c) (same ha hc ac) (same hb hc bc)
    (f d) (same ha hd ad) (same hb hd bd) (same hc hd cd)

lemma Family.point {A : Finset ℕ} (h : Family A) (hc : A.card < 3) :
    ∃ x ∈ D, ∀ i ∈ A, x ∈ R i := by
  have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases this with z | o | t
  · rw [card_eq_zero.mp z]
    exact ⟨0, by decide, by simp⟩
  · obtain ⟨i, hi⟩ := card_eq_one.mp o
    obtain ⟨x, hx, _⟩ := not_disjoint_iff.mp (h.hits i (by simp [hi]) i (by simp [hi]))
    exact ⟨x, (mem.mp hx).1, by simpa [hi]⟩
  obtain ⟨i, j, _, he⟩ := card_eq_two.mp t
  obtain ⟨x, hi, hj⟩ := not_disjoint_iff.mp (h.hits i (by simp [he]) j (by simp [he]))
  exact ⟨x, (mem.mp hi).1, by simp [he, hi, hj]⟩

lemma Family.extend {A : Finset ℕ} (h : Family A) (hc : A.card < 3) :
    ∃ j ∉ A, Family (insert j A) := by
  obtain ⟨x, hx, ha⟩ := h.point hc
  have bad : ¬ parents x ⊆ A.image label := by
    intro hs
    have e : (parents x).card = 3 := three_labels ⟨_, mem_range.mp hx⟩
    exact (not_le.mpr hc) (e ▸ (card_le_card hs).trans card_image_le)
  obtain ⟨j, hj, hout⟩ := not_subset.mp bad
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
  rw [← point_eq hx, traceCol] at hr
  have hm : x ∈ R (label r) := par (mem.mpr ⟨hx, (mem_filter.mp hr).2⟩)
  have he : label (label r) = label r := label_id _
  have hh (i : ℕ) (hi : i ∈ insert (label r) A) : x ∈ R i := by
    rcases mem_insert.mp hi with rfl | h1
    · exact hm
    · exact ha i h1
  have hn (i) (hi : i ∈ A) (eq : label i = label r) : False :=
    hout (mem_image.mpr ⟨i, hi, eq⟩)
  refine ⟨label r, fun h1 => hn _ h1 he, insert_subset (parent_in r) h.rows,
    fun i hi j hj => not_disjoint_iff.mpr ⟨x, hh _ hi, hh _ hj⟩, ?_⟩
  intro i hi j hj heq
  rcases mem_insert.mp hi with rfl | ha1 <;> rcases mem_insert.mp hj with rfl | hb1
  · rfl
  · exact (hn _ hb1 (heq.symm.trans he)).elim
  · exact (hn _ ha1 (heq.trans he)).elim
  · exact h.sep ha1 hb1 heq

lemma Family.fill {A : Finset ℕ} (h : Family A) :
    ∃ W, A ⊆ W ∧ Family W ∧ W.card = 3 := by
  generalize he : 3 - A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases h.bound.eq_or_lt with hh | hh
    · exact ⟨A, Subset.rfl, h, hh⟩
    obtain ⟨j, hj, hf⟩ := h.extend hh
    obtain ⟨W, ha, hw, h3⟩ := ih (3 - (insert j A).card)
      (by rw [card_insert_of_notMem hj]; omega) hf rfl
    exact ⟨W, (subset_insert ..).trans ha, hw, h3⟩

lemma Family.triangle {A : Finset ℕ} (h : Family A) (hc : A.card = 3) :
    ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A,
      label i < label j ∧ label j < label k ∧ A = {i, j, k} := by
  obtain ⟨a, b, c, ab, ac, bc, eq⟩ := card_eq_three.mp hc
  have ha : a ∈ A := by simp [eq]
  have hb : b ∈ A := by simp [eq]
  have hc' : c ∈ A := by simp [eq]
  have ne1 : label a ≠ label b := fun e => ab (h.sep ha hb e)
  have ne2 : label a ≠ label c := fun e => ac (h.sep ha hc' e)
  have ne3 : label b ≠ label c := fun e => bc (h.sep hb hc' e)
  have tri (u v w : ℕ) (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
      (h1 : label u < label v) (h2 : label v < label w) (hs : A = {u, v, w}) :
      ∃ i ∈ A, ∃ j ∈ A, ∃ k ∈ A, label i < label j ∧ label j < label k ∧ A = {i, j, k} :=
    ⟨u, hu, v, hv, w, hw, h1, h2, hs⟩
  rcases lt_or_gt_of_ne ne1 with h1 | h1 <;>
  rcases lt_or_gt_of_ne ne2 with h2 | h2 <;>
  rcases lt_or_gt_of_ne ne3 with h3 | h3
  · exact tri a b c ha hb hc' h1 h3 eq
  · exact tri a c b ha hc' hb h2 h3 (by rw [eq]; ext; simp; tauto)
  · omega
  · exact tri c a b hc' ha hb h2 h1 (by rw [eq]; ext; simp; tauto)
  · exact tri b a c hb ha hc' h1 h2 (by rw [eq]; ext; simp; tauto)
  · omega
  · exact tri b c a hb hc' ha h3 h2 (by rw [eq]; ext; simp; tauto)
  · exact tri c b a hc' hb ha h3 h1 (by rw [eq]; ext; simp; tauto)

noncomputable section
open scoped Classical

def live (m : ℕ → ℝ) : Finset ℕ := D.filter fun x => 0 < m x
def diff (d : ℕ → ℝ) : Finset ℕ := D.filter fun x => d x ≠ 0
def Half (m : ℕ → ℝ) (B : Finset ℕ) : Prop := 2 * ∑ x ∈ B, m x = ∑ x ∈ D, m x
def active (e : ℕ) (d : ℕ → ℝ) : Finset ℕ := (I.erase e).filter fun i => score d i ≠ 0

structure Scene (e : ℕ) (m d : ℕ → ℝ) : Prop where
  nn : ∀ x ∈ D, 0 ≤ m x
  incl : diff d ⊆ live m
  size : 3 ≤ (live m).card
  bal : ∀ i ∈ active e d, Half m (R i)

lemma act_in (e d) : active e d ⊆ I := (filter_subset ..).trans (erase_subset ..)
lemma pos_in (m) : live m ⊆ D := filter_subset _ _
lemma supp_in (d) : diff d ⊆ D := filter_subset _ _

variable {e p q : ℕ} {m d : ℕ → ℝ}

lemma vanish (h : Scene e m d) {A B : Finset ℕ} (ab : A ⊆ B) (hb : B ⊆ D)
    (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x) {z : ℕ} (hz : z ∈ live m)
    (bz : z ∈ B) : z ∈ A := by
  by_contra out
  have hh := sum_sdiff_eq_sub (f := m) ab
  rw [eq, sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => h.nn x (hb (mem_sdiff.mp hx).1))).mp hh
  exact (mem_filter.mp hz).2.ne' (h0 z (mem_sdiff.mpr ⟨bz, out⟩))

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
  refine ⟨fun hd => full h (inside i) (inside j) hi hj hd hx, ?_⟩
  intro hs
  apply or_iff_not_imp_left.mpr
  intro hxj
  apply vanish h hs (inside j) _ hx (not_not.mp hxj)
  unfold Half at hi hj
  linarith

lemma tied_sub (h : Scene e m d) {a b : ℕ} (sub : R a ⊆ R b)
    (ha : Half m (R a)) (hb : Half m (R b)) : score d b = score d a := by
  have eq : (∑ x ∈ R a, d x) = ∑ x ∈ R b, d x := by
    apply sum_subset sub
    intro x hx hn
    by_contra hh
    have hl := h.incl (mem_filter.mpr ⟨inside _ hx, hh⟩)
    exact hn (((bind h ha hb hl).2 sub).resolve_left (not_not.mpr hx))
  rw [score, score, eq]

lemma diff_zero_on_sdiff (h : Scene e m d) {a b : ℕ} (sub : R a ⊆ R b)
    (ha : Half m (R a)) (hb : Half m (R b)) {x : ℕ} (hxb : x ∈ R b) (hxa : x ∉ R a) :
    d x = 0 := by
  by_contra hh
  have hl := h.incl (mem_filter.mpr ⟨inside _ hxb, hh⟩)
  exact hxa (((bind h ha hb hl).2 sub).resolve_left (not_not.mpr hxb))

set_option maxRecDepth 4096 in
lemma mass_pos (h : Scene e m d) : 0 < ∑ x ∈ D, m x := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (live m).card by have := h.size; omega)
  exact sum_pos' (s := D) (f := m) h.nn ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

set_option maxRecDepth 4096 in
lemma total_zero (h : Scene e m d) (hp : p < 28) (hq : q < 28)
    (hs : live m ⊆ R p ∪ R q) : (∑ x ∈ D, d x) = 0 := by
  obtain ⟨r, hr, hne, hd⟩ := away hp hq e
  have dz : ∑ x ∈ R r, d x = 0 := by
    refine sum_eq_zero (fun x hx => by_contra fun hn => ?_)
    exact disjoint_left.mp hd hx (hs (h.incl (mem_filter.mpr ⟨inside r hx, hn⟩)))
  have mz : ∑ x ∈ R r, m x = 0 := by
    refine sum_eq_zero (fun x hx => le_antisymm (le_of_not_gt fun hn => ?_) (h.nn x (inside r hx)))
    exact disjoint_left.mp hd hx (hs (mem_filter.mpr ⟨inside r hx, hn⟩))
  by_contra hn
  have hh := h.bal r (mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hr⟩, by simpa [score, dz] using hn⟩)
  rw [Half, mz, mul_zero] at hh
  exact (mass_pos h).ne hh

lemma restrict_sum {B C : Finset ℕ} (hb : B ⊆ D) (hc : diff d ⊆ C) :
    ∑ x ∈ B ∩ C, d x = ∑ x ∈ B, d x :=
  sum_subset inter_subset_left fun _ hx hout => by_contra fun hn =>
    hout (mem_inter.mpr ⟨hx, hc (mem_filter.mpr ⟨hb hx, hn⟩)⟩)

lemma one_nonzero {B : Finset ℕ} (hb : B ⊆ D) (hc : (B ∩ diff d).card = 1) :
    ∑ x ∈ B, d x ≠ 0 := by
  obtain ⟨x, hx⟩ := card_eq_one.mp hc
  have h : x ∈ diff d := (mem_inter.mp (show x ∈ B ∩ diff d by rw [hx]; simp)).2
  rw [← restrict_sum hb (Subset.rfl : diff d ⊆ diff d), hx, sum_singleton]
  exact (mem_filter.mp h).2

lemma iso_bal (h : Scene e m d) (hz : (∑ x ∈ D, d x) = 0) {i} (hi : i ∈ I)
    (hne : i ≠ e) (hc : (R i ∩ diff d).card = 1) : Half m (R i) := by
  apply h.bal
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hi⟩, ?_⟩
  have hn := one_nonzero (inside i) hc
  simp [score, hz, hn]

lemma pair_bad (h : Scene e m d) (hz : (∑ x ∈ D, d x) = 0)
    {x y : ℕ} (hxy : diff d = {x, y}) (ne : x ≠ y) (lt : x ≤ y) : False := by
  have hsub : live m ⊆ diff d := by
    have hx : x ∈ D := supp_in d (by simp [hxy])
    have hy : y ∈ D := supp_in d (by simp [hxy])
    intro z hpos
    rw [hxy]
    apply pair_core (e := e) hx hy (pos_in m hpos) ne lt
    have one (i) (hi : Single x y e i) : Half m (R i) :=
      iso_bal h hz hi.1 hi.2.1 (by rw [hxy]; exact hi.2.2)
    exact fun i hi j hj => bind h (one i hi) (one j hj) hpos
  have le := h.size.trans (card_le_card hsub)
  rw [hxy, card_pair ne] at le
  omega

lemma many (h : Scene e m d) (hz : (∑ x ∈ D, d x) = 0) (ex : (diff d).Nonempty) :
    3 ≤ (diff d).card := by
  have lo := card_pos.mpr ex
  have neq : (diff d).card ≠ 1 := by
    intro one
    exact one_nonzero (Subset.rfl : D ⊆ D)
      (by rw [inter_eq_right.mpr (supp_in d), one]) hz
  by_contra lt
  obtain ⟨x, y, hn, hxy⟩ := card_eq_two.mp (show (diff d).card = 2 by omega)
  rcases le_total x y with hle | hle
  · exact pair_bad h hz hxy hn hle
  · rw [pair_comm] at hxy
    exact pair_bad h hz hxy (Ne.symm hn) hle

def light (m d : ℕ → ℝ) : Finset ℕ := (diff d).filter fun x => ¬ Half m {x}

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
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    obtain ⟨hy, hm⟩ := mem_sdiff.mp hy
    exact bright_unique h hx hy (by_contra fun e1 => hn (mem_filter.mpr ⟨hx, e1⟩))
      (by_contra fun e1 => hm (mem_filter.mpr ⟨hy, e1⟩))
  have := card_sdiff_add_card_eq_card hsub
  omega

lemma expose_light (h : Scene e m d) (hz : (∑ x ∈ D, d x) = 0)
    {B : Finset ℕ} (hs : live m ⊆ B) (x) (hx : x ∈ light m d)
    (i) (hi : i ∈ I) (he : R i ∩ B = {x}) : i = e := by
  by_contra ne
  obtain ⟨hx, hl⟩ := mem_filter.mp hx
  have hr : x ∈ R i := (mem_inter.mp (show x ∈ R i ∩ B by rw [he]; simp)).1
  have hh : R i ∩ diff d = {x} := by
    apply Subset.antisymm
    · rw [← he]
      exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hr, hx⟩)
  have bal := iso_bal h hz hi ne (by rw [hh, card_singleton])
  have hsum : ∑ y ∈ R i ∩ B, m y = ∑ y ∈ R i, m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside i hy))
    exact hout (mem_inter.mpr ⟨hy, hs (mem_filter.mpr ⟨inside i hy, hpos⟩)⟩)
  unfold Half at bal
  rw [← hsum, he] at bal
  exact hl bal

lemma no_bright (h : Scene e m d) (hz : (∑ x ∈ D, d x) = 0) (hc : 1 < (light m d).card)
    {i} (hi : i ∈ I) (hne : i ≠ e) (one : (R i ∩ light m d).card = 1)
    {y} (hy : y ∈ diff d) (hy' : Half m {y}) (out : y ∉ R i) : False := by
  have eq : R i ∩ diff d = R i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz1
    obtain ⟨hr, hd⟩ := mem_inter.mp hz1
    exact mem_inter.mpr ⟨hr, mem_filter.mpr ⟨hd, fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hz hi hne (by rw [eq, one])
  have sub := full h (inside i) (singleton_subset_iff.mpr (supp_in d hy)) hh hy' (by simpa using out)
  have inc : light m d ⊆ R i := by
    intro z hz1
    obtain ⟨hd, hn⟩ := mem_filter.mp hz1
    rcases mem_union.mp (sub (h.incl hd)) with hr | hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn
      exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one
  omega

lemma restrict_bal (h : Scene e m d) {B : Finset ℕ} (hs : live m ⊆ B)
    {i} (hi : Half m (R i)) : Half m (R i ∩ B) := by
  have eq : ∑ y ∈ R i ∩ B, m y = ∑ y ∈ R i, m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (inside i hy))
    exact hout (mem_inter.mpr ⟨hy, hs (mem_filter.mpr ⟨inside i hy, hpos⟩)⟩)
  rw [Half, eq]; exact hi

lemma recover_bucket (h : Scene e m d) (hp : p < 28) (hq : q < 28)
    (hs : live m ⊆ R p ∪ R q) : ∀ x ∈ D, d x = 0 := by
  intro x hx
  by_contra hn
  have hz := total_zero h hp hq hs
  have hc := many h hz ⟨x, mem_filter.mpr ⟨hx, hn⟩⟩
  have ha := light_size h hc
  have sub := h.incl.trans hs
  obtain ⟨i, hi, ie, j, hj, je, oi, oj, ds⟩ :=
    clash (A := light m d) hp hq ((filter_subset ..).trans sub) ha e (expose_light h hz hs)
  have hd : diff d = light m d := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro y hy
    refine mem_filter.mpr ⟨hy, fun u => ?_⟩
    by_cases iy : y ∈ R i
    · apply no_bright h hz ha hj je oj hy u
      exact fun jy => disjoint_left.mp ds (mem_inter.mpr ⟨iy, sub hy⟩) (mem_inter.mpr ⟨jy, sub hy⟩)
    exact no_bright h hz ha hi ie oi hy u iy
  rw [← hd] at oi oj
  have hh := full h (inter_subset_left.trans (inside i)) (inter_subset_left.trans (inside j))
    (restrict_bal h hs (iso_bal h hz hi ie oi)) (restrict_bal h hs (iso_bal h hz hj je oj)) ds
  have le : diff d ⊆ (R i ∩ diff d) ∪ (R j ∩ diff d) := by
    intro z hz1
    rcases mem_union.mp (hh (h.incl hz1)) with hi1 | hj1
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi1).1, hz1⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hj1).1, hz1⟩)
  have le' := (hc.trans (card_le_card le)).trans (card_union_le _ _)
  omega

lemma make_scene {w v : ℕ → ℝ} {e : ℕ}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (he : ∀ i ∈ I.erase e, score w i ^ 2 = score v i ^ 2) :
    Scene e (w + v) (w - v) := by
  constructor
  · exact fun x hx => add_nonneg (hw _ hx) (hv _ hx)
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, ?_⟩
    change 0 < w x + v x
    change w x - v x ≠ 0 at hd
    rcases hd.lt_or_gt with a | a <;> linarith [hw x hx, hv x hx]
  · apply hc.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, add_pos_of_pos_of_nonneg hp (hv _ hx)⟩
  · intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi)
    simp only [score, Half, Pi.sub_apply, Pi.add_apply, sum_add_distrib, sum_sub_distrib] at eq hn ⊢
    rcases eq with eq | eq
    · exact (hn (by linarith only [eq])).elim
    · linarith only [eq]

end

end OF01Proof
