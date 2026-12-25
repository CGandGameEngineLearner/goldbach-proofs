import Conjectures.TriangleLogSaving.Oa06.Scene
import Conjectures.TriangleLogSaving.Oa06.Screen0
import Conjectures.TriangleLogSaving.Oa06.Screen1
import Conjectures.TriangleLogSaving.Oa06.Screen2
import Conjectures.TriangleLogSaving.Oa06.Screen3
import Conjectures.TriangleLogSaving.Oa06.Pairs0
import Conjectures.TriangleLogSaving.Oa06.Pairs1
import Conjectures.TriangleLogSaving.Oa06.Pairs2
import Conjectures.TriangleLogSaving.Oa06.Pairs3
import Conjectures.TriangleLogSaving.Oa06.HardPairs

namespace OA06Proof

open OA04Proof Finset

lemma safe_all (p : ℕ) (hp : p < 28) : safeRow p = true := by
  interval_cases p
  · exact safe0
  · exact safe1
  · exact safe2
  · exact safe3
  · exact safe4
  · exact safe5
  · exact safe6
  · exact safe7
  · exact safe8
  · exact safe9
  · exact safe10
  · exact safe11
  · exact safe12
  · exact safe13
  · exact safe14
  · exact safe15
  · exact safe16
  · exact safe17
  · exact safe18
  · exact safe19
  · exact safe20
  · exact safe21
  · exact safe22
  · exact safe23
  · exact safe24
  · exact safe25
  · exact safe26
  · exact safe27

lemma clash_bucket (t : Fin 64) {p q : ℕ} {A : Finset ℕ} (hp : p < 28) (hq : q < 28)
    (ha : A ⊆ tabOf (tableOfIdx t) p ∪ tabOf (tableOfIdx t) q)
    (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, tabOf (tableOfIdx t) i ∩ (tabOf (tableOfIdx t) p ∪ tabOf (tableOfIdx t) q) = {x} → i = e) :
    Clash t (tabOf (tableOfIdx t) p ∪ tabOf (tableOfIdx t) q) A e := by
  rcases le_total p q with hle | hle
  · have hq1 := List.all_eq_true.mp (safe_all p hp) q (List.mem_range.mpr hq)
    have hlt : ¬ q < p := by omega
    simp only [hlt, decide_false, Bool.false_or] at hq1
    have hbe := board_eq t hp hq
    rw [← hbe] at ha light ⊢
    exact screenFix_ok t hq1 ha hc e light
  · have hp1 := List.all_eq_true.mp (safe_all q hq) p (List.mem_range.mpr hp)
    have hlt : ¬ p < q := by omega
    simp only [hlt, decide_false, Bool.false_or] at hp1
    have hbe : (board q p).toFinset = tabOf (tableOfIdx t) p ∪ tabOf (tableOfIdx t) q := by
      rw [board_eq t hq hp, union_comm]
    rw [← hbe] at ha light ⊢
    exact screenFix_ok t hp1 ha hc e light

lemma passRow_all {x : ℕ} (hx : x < 171) : pairRow x = true := by
  by_cases h0 : x < 25
  · exact passRowSlice0 (by omega) h0
  by_cases h1 : x < 60
  · exact passRowSlice1 (by omega) h1
  by_cases h2 : x < 105
  · exact passRowSlice2 (by omega) h2
  exact passRowSlice3 (by omega) hx

lemma pair_core (t : Fin 64) (ht : t ∈ strongFin) {x y z e : ℕ}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : x ≠ y) (hle : x ≤ y)
    (hf : ∀ i, Single t x y e i → ∀ j, Single t x y e j →
      fits z (tabOf (tableOfIdx t) i) (tabOf (tableOfIdx t) j)) :
    z ∈ ({x, y} : Finset ℕ) := by
  have hx' : x < 171 := mem_range.mp hx
  have hy' : y < 171 := mem_range.mp hy
  have hlt : x < y := lt_of_le_of_ne hle hxy
  by_cases hh : hint x y = 255
  · obtain ⟨c, hc⟩ := hardPair_quick t ht (hardPair_mem hx' hy' hlt hh)
    exact quickTab_ok t hz hc hf
  · have h := List.all_eq_true.mp (passRow_all hx') y (List.mem_range.mpr hy')
    have hle' : ¬ y ≤ x := by omega
    simp only [hle', decide_false, Bool.false_or] at h
    exact quickFix_ok t hz hh h hf

noncomputable section
open scoped Classical

variable {t : Fin 64} {e p q : ℕ} {m d : ℕ → ℝ}

lemma bind (h : Scene t e m d) {i j : ℕ}
    (hi : Half m (tabOf (tableOfIdx t) i)) (hj : Half m (tabOf (tableOfIdx t) j))
    {x : ℕ} (hx : x ∈ live m) :
    fits x (tabOf (tableOfIdx t) i) (tabOf (tableOfIdx t) j) := by
  refine ⟨fun hd => full h (tabOfIdx_sub_D t i) (tabOfIdx_sub_D t j) hi hj hd hx, ?_⟩
  intro hs
  apply or_iff_not_imp_left.mpr
  intro hxj
  apply vanish h hs (tabOfIdx_sub_D t j) _ hx (not_not.mp hxj)
  unfold Half at hi hj
  linarith

set_option maxRecDepth 4096 in
lemma mass_pos (h : Scene t e m d) : 0 < ∑ x ∈ D, m x := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (live m).card by have := h.size; omega)
  exact sum_pos' (s := D) (f := m) h.nn ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

set_option maxRecDepth 4096 in
lemma total_zero (h : Scene t e m d) (hp : p < 28) (hq : q < 28)
    (hs : live m ⊆ tabOf (tableOfIdx t) p ∪ tabOf (tableOfIdx t) q) :
    (∑ x ∈ D, d x) = 0 := by
  obtain ⟨r, hr, hne, hd⟩ := away t hp hq e
  have dz : ∑ x ∈ tabOf (tableOfIdx t) r, d x = 0 := by
    refine sum_eq_zero (fun x hx => by_contra fun hn => ?_)
    exact disjoint_left.mp hd hx (hs (h.incl (mem_filter.mpr ⟨tabOfIdx_sub_D t r hx, hn⟩)))
  have mz : ∑ x ∈ tabOf (tableOfIdx t) r, m x = 0 := by
    refine sum_eq_zero (fun x hx => le_antisymm (le_of_not_gt fun hn => ?_) (h.nn x (tabOfIdx_sub_D t r hx)))
    exact disjoint_left.mp hd hx (hs (mem_filter.mpr ⟨tabOfIdx_sub_D t r hx, hn⟩))
  by_contra hn
  have hh := h.bal r (mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hr⟩, by
    rw [linOf_eq_sub (tabOfIdx_sub_D t r), dz]; simpa using hn⟩)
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

lemma iso_bal (h : Scene t e m d) (hz : (∑ x ∈ D, d x) = 0) {i : ℕ} (hi : i ∈ I)
    (hne : i ≠ e) (hc : (tabOf (tableOfIdx t) i ∩ diff d).card = 1) :
    Half m (tabOf (tableOfIdx t) i) := by
  apply h.bal
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hi⟩, ?_⟩
  have hn := one_nonzero (tabOfIdx_sub_D t i) hc
  rw [linOf_eq_sub (tabOfIdx_sub_D t i), hz]
  simpa using hn

lemma pair_bad (ht : t ∈ strongFin) (h : Scene t e m d) (hz : (∑ x ∈ D, d x) = 0)
    {x y : ℕ} (hxy : diff d = {x, y}) (ne : x ≠ y) (lt : x ≤ y) : False := by
  have hsub : live m ⊆ diff d := by
    have hx : x ∈ D := supp_in d (by simp [hxy])
    have hy : y ∈ D := supp_in d (by simp [hxy])
    intro z hpos
    rw [hxy]
    apply pair_core t ht (e := e) hx hy (pos_in m hpos) ne lt
    have one (i : ℕ) (hi : Single t x y e i) : Half m (tabOf (tableOfIdx t) i) :=
      iso_bal h hz hi.1 hi.2.1 (by rw [hxy]; exact hi.2.2)
    exact fun i hi j hj => bind h (one i hi) (one j hj) hpos
  have le := h.size.trans (card_le_card hsub)
  rw [hxy, card_pair ne] at le
  omega

lemma many (ht : t ∈ strongFin) (h : Scene t e m d) (hz : (∑ x ∈ D, d x) = 0)
    (ex : (diff d).Nonempty) : 3 ≤ (diff d).card := by
  have lo := card_pos.mpr ex
  have neq : (diff d).card ≠ 1 := by
    intro one
    exact one_nonzero (Subset.rfl : D ⊆ D)
      (by rw [inter_eq_right.mpr (supp_in d), one]) hz
  by_contra lt
  obtain ⟨x, y, hn, hxy⟩ := card_eq_two.mp (show (diff d).card = 2 by omega)
  rcases le_total x y with hle | hle
  · exact pair_bad ht h hz hxy hn hle
  · rw [pair_comm] at hxy
    exact pair_bad ht h hz hxy (Ne.symm hn) hle

def light (m d : ℕ → ℝ) : Finset ℕ := (diff d).filter fun x => ¬ Half m {x}

lemma bright_unique (h : Scene t e m d) {x y : ℕ} (hx : x ∈ diff d) (hy : y ∈ diff d)
    (u : Half m {x}) (v : Half m {y}) : x = y := by
  by_contra ne
  have hx' : ({x} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hx)
  have hy' : ({y} : Finset ℕ) ⊆ D := singleton_subset_iff.mpr (supp_in d hy)
  have hc := h.size.trans (card_le_card (full h hx' hy' u v (by simpa using ne)))
  simp [card_pair ne] at hc

lemma light_size (h : Scene t e m d) (hd : 3 ≤ (diff d).card) :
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

lemma expose_light (h : Scene t e m d) (hz : (∑ x ∈ D, d x) = 0)
    {B : Finset ℕ} (hs : live m ⊆ B) (x : ℕ) (hx : x ∈ light m d)
    (i : ℕ) (hi : i ∈ I) (he : tabOf (tableOfIdx t) i ∩ B = {x}) : i = e := by
  by_contra ne
  obtain ⟨hx, hl⟩ := mem_filter.mp hx
  have hr : x ∈ tabOf (tableOfIdx t) i := (mem_inter.mp (show x ∈ tabOf (tableOfIdx t) i ∩ B by rw [he]; simp)).1
  have hh : tabOf (tableOfIdx t) i ∩ diff d = {x} := by
    apply Subset.antisymm
    · rw [← he]
      exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hr, hx⟩)
  have bal := iso_bal h hz hi ne (by rw [hh, card_singleton])
  have hsum : ∑ y ∈ tabOf (tableOfIdx t) i ∩ B, m y = ∑ y ∈ tabOf (tableOfIdx t) i, m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (tabOfIdx_sub_D t i hy))
    exact hout (mem_inter.mpr ⟨hy, hs (mem_filter.mpr ⟨tabOfIdx_sub_D t i hy, hpos⟩)⟩)
  unfold Half at bal
  rw [← hsum, he] at bal
  exact hl bal

lemma no_bright (h : Scene t e m d) (hz : (∑ x ∈ D, d x) = 0) (hc : 1 < (light m d).card)
    {i : ℕ} (hi : i ∈ I) (hne : i ≠ e) (one : (tabOf (tableOfIdx t) i ∩ light m d).card = 1)
    {y : ℕ} (hy : y ∈ diff d) (hy' : Half m {y}) (out : y ∉ tabOf (tableOfIdx t) i) : False := by
  have eq : tabOf (tableOfIdx t) i ∩ diff d = tabOf (tableOfIdx t) i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz1
    obtain ⟨hr, hd⟩ := mem_inter.mp hz1
    exact mem_inter.mpr ⟨hr, mem_filter.mpr ⟨hd, fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hz hi hne (by rw [eq, one])
  have sub := full h (tabOfIdx_sub_D t i) (singleton_subset_iff.mpr (supp_in d hy)) hh hy' (by simpa using out)
  have inc : light m d ⊆ tabOf (tableOfIdx t) i := by
    intro z hz1
    obtain ⟨hd, hn⟩ := mem_filter.mp hz1
    rcases mem_union.mp (sub (h.incl hd)) with hr | hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn
      exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one
  omega

lemma restrict_bal (h : Scene t e m d) {B : Finset ℕ} (hs : live m ⊆ B)
    {i : ℕ} (hi : Half m (tabOf (tableOfIdx t) i)) :
    Half m (tabOf (tableOfIdx t) i ∩ B) := by
  have eq : ∑ y ∈ tabOf (tableOfIdx t) i ∩ B, m y = ∑ y ∈ tabOf (tableOfIdx t) i, m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (tabOfIdx_sub_D t i hy))
    exact hout (mem_inter.mpr ⟨hy, hs (mem_filter.mpr ⟨tabOfIdx_sub_D t i hy, hpos⟩)⟩)
  rw [Half, eq]; exact hi

lemma recover_bucket (ht : t ∈ strongFin) (h : Scene t e m d) (hp : p < 28) (hq : q < 28)
    (hs : live m ⊆ tabOf (tableOfIdx t) p ∪ tabOf (tableOfIdx t) q) :
    ∀ x ∈ D, d x = 0 := by
  intro x hx
  by_contra hn
  have hz := total_zero h hp hq hs
  have hc := many ht h hz ⟨x, mem_filter.mpr ⟨hx, hn⟩⟩
  have ha := light_size h hc
  have sub := h.incl.trans hs
  obtain ⟨i, hi, ie, j, hj, je, oi, oj, ds⟩ :=
    clash_bucket t hp hq ((filter_subset ..).trans sub) ha e (expose_light h hz hs)
  have hd : diff d = light m d := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro y hy
    refine mem_filter.mpr ⟨hy, fun u => ?_⟩
    by_cases iy : y ∈ tabOf (tableOfIdx t) i
    · apply no_bright h hz ha hj je oj hy u
      exact fun jy => disjoint_left.mp ds (mem_inter.mpr ⟨iy, sub hy⟩) (mem_inter.mpr ⟨jy, sub hy⟩)
    exact no_bright h hz ha hi ie oi hy u iy
  change (tabOf (tableOfIdx t) i ∩ light m d).card = 1 at oi
  change (tabOf (tableOfIdx t) j ∩ light m d).card = 1 at oj
  rw [← hd] at oi oj
  have hh := full h (inter_subset_left.trans (tabOfIdx_sub_D t i))
    (inter_subset_left.trans (tabOfIdx_sub_D t j))
    (restrict_bal h hs (iso_bal h hz hi ie oi))
    (restrict_bal h hs (iso_bal h hz hj je oj)) ds
  have le : diff d ⊆ (tabOf (tableOfIdx t) i ∩ diff d) ∪ (tabOf (tableOfIdx t) j ∩ diff d) := by
    intro z hz1
    rcases mem_union.mp (hh (h.incl hz1)) with hi1 | hj1
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi1).1, hz1⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hj1).1, hz1⟩)
  have le' := (hc.trans (card_le_card le)).trans (card_union_le _ _)
  omega

end

end OA06Proof
