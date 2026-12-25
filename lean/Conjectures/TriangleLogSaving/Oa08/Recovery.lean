import Conjectures.TriangleLogSaving.Oa08.Dense
import Conjectures.TriangleLogSaving.Oa08.ScreenB
import Conjectures.TriangleLogSaving.Oa08.Pairs

namespace OA08Frame
open Finset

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

lemma Family.triangle {W : Finset ℕ} (h : Family W) (hc : W.card = 3) :
    ∃ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, label i < label j ∧ label j < label k ∧ W = {i, j, k} := by
  let B := W.image label
  have hb : B.card = 3 := (card_image_of_injOn h.sep).trans hc
  let f := B.orderEmbOfFin hb
  obtain ⟨i, hi, ei⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 0)
  obtain ⟨j, hj, ej⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 1)
  obtain ⟨k, hk, ek⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 2)
  have ij : label i < label j := by rw [ei, ej]; exact f.strictMono (by decide)
  have jk : label j < label k := by rw [ej, ek]; exact f.strictMono (by decide)
  refine ⟨i, hi, j, hj, k, hk, ij, jk, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [insert_subset_iff, hi, hj, hk]
  · have h1 : i ≠ j := fun h => ij.ne (congrArg _ h)
    have h2 : i ≠ k := fun h => (ij.trans jk).ne (congrArg _ h)
    have h3 : j ≠ k := fun h => jk.ne (congrArg _ h)
    rw [hc, (card_eq_three.mpr ⟨i, j, k, h1, h2, h3, rfl⟩)]

-- Maximum index per parent!
def reps (A : Finset ℕ) : Finset ℕ :=
  A.filter fun i => ∀ j ∈ A, label j = label i → j ≤ i

lemma rep_fam {A : Finset ℕ} (sub : A ⊆ I) (pairs : ∀ i ∈ A, ∀ j ∈ A, touch i j) :
    Family (reps A) := by
  have h : reps A ⊆ A := filter_subset _ _
  refine ⟨h.trans sub, fun i hi j hj => pairs i (h hi) j (h hj), ?_⟩
  intro i hi j hj eq
  obtain ⟨ai, bi⟩ := mem_filter.mp hi
  obtain ⟨aj, bj⟩ := mem_filter.mp hj
  exact le_antisymm (bj i ai eq) (bi j aj eq.symm)

def paired (A : Finset ℕ) (i : ℕ) : Fin 4 :=
  if i ∈ A then
    if 28 ≤ i ∧ label i ∈ A then
      if 179 ≤ i ∧ i < 181 ∧ mid i ∈ A then 3 else 1
    else
      if 179 ≤ i ∧ i < 181 ∧ mid i ∈ A then 2 else 0
  else 0

lemma paired_valid (A : Finset ℕ) (i : ℕ) : validChoice i (paired A i) := by
  unfold paired validChoice
  split_ifs with h1 h2 h3 h4 <;> simp_all

lemma mem_bundle_self (x : ℕ) (u : Fin 4) : x ∈ bundle x u := by
  rcases u with ⟨u, hlt⟩
  interval_cases u <;> simp [bundle]

lemma label_parent {k : ℕ} (hk : k < 28) : label k = k := by
  have h : ∀ j : Fin 28, label j.val = j.val := by decide +kernel
  exact h ⟨k, hk⟩

lemma bundle_0 (i : ℕ) : bundle i 0 = {i} := rfl
lemma bundle_1 (i : ℕ) : bundle i 1 = {i, label i} := rfl
lemma bundle_2 (i : ℕ) : bundle i 2 = {i, mid i} := rfl
lemma bundle_3 (i : ℕ) : bundle i 3 = {i, mid i, label i} := rfl

lemma cover {A : Finset ℕ} (sub : A ⊆ I) (pairs : ∀ i ∈ A, ∀ j ∈ A, touch i j)
    {r : ℕ} (hr : r ∈ A) :
    ∃ i ∈ reps A, r ∈ bundle i (paired A i) := by
  let S := A.filter fun j => label j = label r
  have hSne : S.Nonempty := ⟨r, mem_filter.mpr ⟨hr, rfl⟩⟩
  let i := S.max' hSne
  have hiS : i ∈ S := max'_mem S hSne
  obtain ⟨hiA, hil⟩ := mem_filter.mp hiS
  have hiRep : i ∈ reps A := by
    refine mem_filter.mpr ⟨hiA, fun j hj hjl => ?_⟩
    exact le_max' S j (mem_filter.mpr ⟨hj, hjl.trans hil⟩)
  refine ⟨i, hiRep, ?_⟩
  have hrle : r ≤ i := le_max' S r (mem_filter.mpr ⟨hr, rfl⟩)
  rcases hrle.eq_or_lt with heq | hrlt
  · rw [heq]; exact mem_bundle_self i _
  have hri : r < 181 := mem_range.mp (sub hr)
  have hii : i < 181 := mem_range.mp (sub hiA)
  have htouch := touched (sub hr) (sub hiA) (pairs r hr i hiA)
  have hrel : r = label i ∨ r = mid i := chain_rel ⟨r, hri⟩ ⟨i, hii⟩ hil.symm htouch hrlt
  rcases hrel with hlab | hmid
  · have h28 : 28 ≤ i := by
      by_contra hlt
      have heq := label_parent (show i < 28 by omega)
      omega
    have hlabA : label i ∈ A := hlab ▸ hr
    unfold paired
    simp only [hiA, h28, hlabA, and_self, ↓reduceIte]
    split_ifs
    · rw [bundle_3, hlab]; simp
    · rw [bundle_1, hlab]; simp
  · by_cases h179 : 179 ≤ i
    · have hmidA : mid i ∈ A := hmid ▸ hr
      unfold paired
      simp only [hiA, ↓reduceIte]
      split_ifs with h1 h2 h3
      · rw [bundle_3, hmid]; simp
      · exfalso; exact h2 ⟨h179, hii, hmidA⟩
      · rw [bundle_2, hmid]; simp
      · exfalso; exact h3 ⟨h179, hii, hmidA⟩
    · have hmid_eq : mid i = label i := by unfold mid; split_ifs <;> omega
      rw [hmid_eq] at hmid
      have h28 : 28 ≤ i := by
        by_contra hlt
        have heq := label_parent (show i < 28 by omega)
        omega
      have hlabA : label i ∈ A := hmid ▸ hr
      unfold paired
      simp only [hiA, h28, hlabA, and_self, ↓reduceIte]
      split_ifs
      · rw [bundle_3, hmid]; simp
      · rw [bundle_1, hmid]; simp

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

variable {e : ℕ} {m d : ℕ → ℝ}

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
end

lemma bsize (i : ℕ) (u : Fin 4) : (bundle i u).card ≤ 3 := by
  fin_cases u
  · simp [bundle]
  · exact (card_insert_le ..).trans (by simp)
  · exact (card_insert_le ..).trans (by simp)
  · exact (card_insert_le ..).trans (by
      have := card_insert_le (mid i) {label i}
      simp only [card_singleton] at this
      omega)

lemma bsub {i : ℕ} (hi : i ∈ I) (u : Fin 4) : bundle i u ⊆ I := by
  fin_cases u <;> simp [bundle, insert_subset_iff, hi, parent_in i, mid_in i]

lemma bgroup {i r : ℕ} {u : Fin 4} (hr : r ∈ bundle i u) : label r = label i := by
  fin_cases u <;> simp only [bundle, mem_insert, mem_singleton] at hr
  · rw [hr]
  · rcases hr with rfl | rfl
    · rfl
    · exact label_id i
  · rcases hr with rfl | rfl
    · rfl
    · exact label_mid i
  · rcases hr with rfl | rfl | rfl
    · rfl
    · exact label_mid i
    · exact label_id i

lemma bdisj {i j : ℕ} (h : label i < label j) (u v : Fin 4) :
    Disjoint (bundle i u) (bundle j v) :=
  disjoint_left.mpr fun _ ha hb => h.ne ((bgroup ha).symm.trans (bgroup hb))

lemma bweight {i : ℕ} {u : Fin 4} (hu : validChoice i u) (l : Fin 4) :
    ∑ r ∈ bundle i u, (vec r l : ℝ) = (bv i u l : ℝ) := by
  rcases u with ⟨u, hlt⟩
  interval_cases u
  · simp [bundle, bv]
  · have h28 : 28 ≤ i := hu
    have ne : i ≠ label i := by have := label_lt i; omega
    simp [bundle, bv, ne, Pi.add_apply]
  · have h179 : 179 ≤ i ∧ i < 181 := hu
    have hcase : i = 179 ∨ i = 180 := by omega
    rcases hcase with rfl | rfl
    · have hm : mid 179 = 140 := rfl
      simp only [bundle, bv, hm, Pi.add_apply]
      rw [sum_insert (by decide), sum_singleton]
      push_cast; ring
    · have hm : mid 180 = 103 := rfl
      simp only [bundle, bv, hm, Pi.add_apply]
      rw [sum_insert (by decide), sum_singleton]
      push_cast; ring
  · have h179 : 179 ≤ i ∧ i < 181 := hu
    have hcase : i = 179 ∨ i = 180 := by omega
    rcases hcase with rfl | rfl
    · have hm : mid 179 = 140 := rfl
      have hl : label 179 = 17 := by decide +kernel
      simp only [bundle, bv, hm, hl, Pi.add_apply]
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      push_cast; ring
    · have hm : mid 180 = 103 := rfl
      have hl : label 180 = 6 := by decide +kernel
      simp only [bundle, bv, hm, hl, Pi.add_apply]
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      push_cast; ring

noncomputable section
variable {d m : ℕ → ℝ} {e : ℕ}

lemma bconst (h : Scene e m d) {i r : ℕ} (hr : r ∈ bundle i (paired (active e d) i)) :
    score d r = score d i := by
  unfold paired at hr
  split_ifs at hr with h1 h2 h3 h4
  · rw [bundle_3] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · rfl
    · exact tied_sub h (fun _ hx => par_mid hx) (h.bal i h1) (h.bal _ h3.2.2)
    · exact tied_sub h (fun _ hx => par hx) (h.bal i h1) (h.bal _ h2.2)
  · rw [bundle_1] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · rfl
    · exact tied_sub h (fun _ hx => par hx) (h.bal i h1) (h.bal _ h2.2)
  · rw [bundle_2] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · rfl
    · exact tied_sub h (fun _ hx => par_mid hx) (h.bal i h1) (h.bal _ h4.2.2)
  · rw [bundle_0, mem_singleton] at hr; rw [hr]
  · rw [bundle_0, mem_singleton] at hr; rw [hr]

lemma bsum (h : Scene e m d) (i : ℕ) (l : Fin 4) :
    ∑ r ∈ bundle i (paired (active e d) i), ((vec r l : ℝ) * score d r) =
    (bv i (paired (active e d) i) l : ℝ) * score d i := by
  rw [← bweight (paired_valid (active e d) i) l, sum_mul]
  exact sum_congr rfl fun r hr => by rw [bconst h hr]

lemma outside {U : Finset ℕ} (hU : U.card ≤ 9) (he : e ∈ I) :
    ∃ r ∈ I, r ∉ U ∧ ∀ j ∈ I, j ∉ U → j ≠ r → j ≠ e := by
  by_cases h : e ∈ U
  · have hs : ¬ I ⊆ U := by intro he1; have := card_le_card he1; rw [I, card_range] at this; omega
    obtain ⟨r, hr, hn⟩ := not_subset.mp hs
    exact ⟨r, hr, hn, fun _ _ hj _ he1 => hj (he1.symm ▸ h)⟩
  exact ⟨e, he, h, fun _ _ _ hn => hn⟩

lemma recover_clique (tested : ∀ {a : ℕ}, a < 181 → rootTest a = true)
    (he : e ∈ I) (h : Scene e m d)
    (pairs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j) :
    ∀ x ∈ D, d x = 0 := by
  obtain ⟨W, hW, fam, h3⟩ := (rep_fam (act_in e d) pairs).fill
  obtain ⟨i, hi, j, hj, k, hk, ij, jk, eq⟩ := fam.triangle h3
  let b := paired (active e d)
  let X := bundle i (b i)
  let Y := bundle j (b j)
  let Z := bundle k (b k)
  let U := X ∪ Y ∪ Z
  have sub : U ⊆ I := union_subset (union_subset (bsub (fam.rows hi) _) (bsub (fam.rows hj) _))
    (bsub (fam.rows hk) _)
  have cov : active e d ⊆ U := by
    intro r hr
    obtain ⟨v, hv, ha⟩ := cover (act_in e d) pairs hr
    have hv' := hW hv
    rw [eq] at hv'
    simp only [mem_insert, mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ ha)
    · exact mem_union_left _ (mem_union_right _ ha)
    · exact mem_union_right _ ha
  have size : U.card ≤ 9 := by
    exact (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add (bsize ..) (bsize ..))) (bsize ..))
  obtain ⟨r, hr, out, only⟩ := outside size he
  have off (a) (ha : a ∈ I) (hu : a ∉ U) (hne : a ≠ r) : score d a = 0 :=
    by_contra fun hz => hu (cov (mem_filter.mpr ⟨mem_erase.mpr ⟨only a ha hu hne, ha⟩, hz⟩))
  have rk := nonsing tested (fam.rows hi) (fam.rows hj) (fam.rows hk) ij jk
    (fam.hits _ hi _ hj) (fam.hits _ hi _ hk) (fam.hits _ hj _ hk)
    (paired_valid _ i) (paired_valid _ j) (paired_valid _ k) hr out
  have zero : equation (bv i (b i)) (bv j (b j)) (bv k (b k)) (vec r)
      (score d i) (score d j) (score d k) (score d r) := by
    intro l
    have ht : ∑ a ∈ insert r U, (vec a l : ℝ) * score d a = 0 := by
      rw [sum_subset (insert_subset hr sub) (by
        intro a ha hn
        rw [off a ha (fun hu => hn (mem_insert_of_mem hu)) (fun e1 => hn (mem_insert.mpr (.inl e1))),
          mul_zero])]
      exact annihilate d l
    have xy : Disjoint X Y := bdisj ij _ _
    have yz : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr
      ⟨bdisj (ij.trans jk) _ _, bdisj jk _ _⟩
    rw [sum_insert out, sum_union yz, sum_union xy] at ht
    unfold X Y Z b at ht
    rw [bsum h, bsum h, bsum h] at ht
    rw [add_comm]
    exact ht
  obtain ⟨a1, a2, a3, a4⟩ := independent rk zero
  apply from_zero
  intro a ha
  by_cases hq : a ∈ U
  · rcases mem_union.mp hq with hu | hu
    · rcases mem_union.mp hu with hf | hf
      · exact (bconst h hf).trans a1
      · exact (bconst h hf).trans a2
    · exact (bconst h hu).trans a3
  rcases eq_or_ne a r with rfl | ne
  · exact a4
  exact off a ha hq ne

end

noncomputable section
variable {e p q : ℕ} {m d : ℕ → ℝ}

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

end

noncomputable section
open scoped Classical
variable {e p q : ℕ} {m d : ℕ → ℝ}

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

lemma recover (tested : ∀ {a : ℕ}, a < 181 → rootTest a = true) (he : e ∈ I) (h : Scene e m d) :
    ∀ x ∈ D, d x = 0 := by
  by_cases hs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j
  · exact recover_clique tested he h hs
  push Not at hs
  obtain ⟨i, hi, j, hj, hno⟩ := hs
  have sub := full h (inside i) (inside j) (h.bal i hi) (h.bal j hj) (not_not.mp hno)
  exact recover_bucket h (label_lt i) (label_lt j)
    (sub.trans (union_subset_union (fun _ hx => par hx) (fun _ hx => par hx)))

lemma readout (w : ℕ → ℝ) (i : ℕ) :
    (∑ x ∈ D, if x ∈ R i then -w x else w x) = score w i := by
  have e (x : ℕ) : (if x ∈ R i then -w x else w x) =
      w x - 2 * (if x ∈ R i then w x else 0) := by split <;> ring
  simp_rw [e]
  rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr (inside i)]
  rfl

lemma make_scene {w v : ℕ → ℝ} {e : ℕ}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (he : ∀ i ∈ I, i ≠ e → score w i ^ 2 = score v i ^ 2) :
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
    obtain ⟨ne, hi⟩ := mem_erase.mp hi
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi ne)
    simp only [score, Half, Pi.sub_apply, Pi.add_apply, sum_add_distrib, sum_sub_distrib] at eq hn ⊢
    rcases eq with eq | eq
    · exact (hn (by linarith only [eq])).elim
    · linarith only [eq]

end

end OA08Frame
