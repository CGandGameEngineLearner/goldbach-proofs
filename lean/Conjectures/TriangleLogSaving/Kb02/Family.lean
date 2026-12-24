import Conjectures.TriangleLogSaving.Kb02.Frame
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)

def fresh : List ℕ := [28, 29, 30, 31, 33, 35, 52, 75, 78, 175]
def label (i : ℕ) := if i ∈ fresh then i else i % 28
lemma fresh_range : ∀ i ∈ fresh, 28 ≤ i ∧ i < 176 := by decide +kernel
lemma base_eq {i : ℕ} (h : i < 28) : label i = i := by
  have hn : i ∉ fresh := fun hf => (Nat.not_le.mpr h) (fresh_range i hf).1
  exact (ite_eq_right hn).trans (Nat.mod_eq_of_lt h)
lemma label_idem (i) : label (label i) = label i := by
  unfold label
  split
  · rfl
  · exact base_eq (Nat.mod_lt i (by decide))
lemma parent_in (i : ℕ) : label i ∈ I := by
  apply mem_range.mpr
  unfold label
  split
  · next e => exact (fresh_range i e).2
  · omega
lemma fresh_iff (i) : 28 ≤ label i ↔ i ∈ fresh := by
  unfold label
  split
  · next e => exact iff_of_true (fresh_range i e).1 e
  · next e => exact iff_of_false (by omega) e
set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in

lemma row_label : ∀ i : Fin 176, label i = block (group i) := by decide +kernel
lemma par {i : ℕ} (hi : i ∈ I) : R i ⊆ R (label i) := by
  rw [show label i = block (group i) from row_label ⟨i,mem_range.mp hi⟩]
  exact (grouped hi).2
def parents (x : ℕ) := (points x).image label
set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in

lemma three_labels : ∀ x : Fin 171, 3 ≤ (parents x).card := by decide +kernel
def touch (i j : ℕ) := ¬ Disjoint (R i) (R j)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in

lemma fresh_pair : ∀ i ∈ fresh, ∀ j ∈ fresh, rb i &&& rb j ≠ 0 → i = j := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in

lemma brothers : ∀ a : Fin 28, ∀ b c : Fin 6,
    let i := a.val+28*(b.val+1)
    let j := a.val+28*(c.val+1)
    i < 176 → j < 176 → i ∉ fresh → j ∉ fresh → rb i &&& rb j ≠ 0 → i = j := by decide +kernel
def joined (a b : ℕ) : Prop := a ≠ b ∧ rb a &&& rb b ≠ 0
instance (a b : ℕ) : Decidable (joined a b) := by unfold joined; infer_instance

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
lemma noFour : ∀ a b : Fin 28, joined a b →
    ∀ c : Fin 28, joined a c → joined b c →
    ∀ d : Fin 28, joined a d → joined b d → ¬ joined c d := by decide +kernel

lemma touched {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (h : touch i j) :
    rb i &&& rb j ≠ 0 := by
  intro e
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  have ht : (rb i &&& rb j).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,bit hi,bit hj]
    exact ⟨hx,hy⟩
  simp [e] at ht


lemma sibling {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (h : touch i j)
    (hs : label i = label j) (bi : 28 ≤ i) (bj : 28 ≤ j) : i = j := by
  have ii : i < 176 := mem_range.mp hi
  have jj : j < 176 := mem_range.mp hj
  by_cases b : 28 ≤ label i
  · exact fresh_pair i ((fresh_iff i).mp b) j ((fresh_iff j).mp (hs ▸ b)) (touched hi hj h)
  have ni := mt (fresh_iff i).mpr b
  have nj := mt (fresh_iff j).mpr (show ¬28 ≤ label j by rwa [← hs])
  rw [label,label,ite_eq_right ni,ite_eq_right nj] at hs
  have hh := brothers ⟨i % 28,by omega⟩ ⟨i/28-1,by omega⟩ ⟨j/28-1,by omega⟩
  dsimp only at hh
  rw [show i % 28+28*(i/28-1+1)=i by omega,show i % 28+28*(j/28-1+1)=j by omega] at hh
  exact hh ii jj ni nj (touched hi hj h)
lemma meeting {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (h : touch i j) : rb (label i) &&& rb (label j) ≠ 0 := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  exact touched (parent_in i) (parent_in j) (not_disjoint_iff.mpr ⟨x,par hi hx,par hj hy⟩)

structure Family (A : Finset ℕ) : Prop where
  rows : A ⊆ I
  hits : ∀ i ∈ A, ∀ j ∈ A, touch i j
  sep : Set.InjOn label (A : Set ℕ)

lemma Family.bound {A : Finset ℕ} (h : Family A) (old : ∀ i ∈ A, label i < 28) : A.card ≤ 3 := by
  by_contra! big
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp big
  have same {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hn : i ≠ j) : joined (label i) (label j) :=
    ⟨fun eq => hn (h.sep hi hj eq),meeting (h.rows hi) (h.rows hj) (h.hits _ hi _ hj)⟩
  let f (i : ℕ) (hi : i ∈ A) : Fin 28 := ⟨label i,old i hi⟩
  exact noFour (f a ha) (f b hb) (same ha hb ab)
    (f c hc) (same ha hc ac) (same hb hc bc)
    (f d hd) (same ha hd ad) (same hb hd bd) (same hc hd cd)

lemma Family.point {A : Finset ℕ} (h : Family A) (hc : A.card < 3) :
    ∃ x ∈ D, ∀ i ∈ A, x ∈ R i := by
  have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases this with z|o|t
  · rw [card_eq_zero.mp z]
    exact ⟨0,by decide,by simp⟩
  · obtain ⟨i,hi⟩ := card_eq_one.mp o
    obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp (h.hits i (by simp [hi]) i (by simp [hi]))
    exact ⟨x,(mem.mp hx).1,by simpa [hi]⟩
  obtain ⟨i,j,_,he⟩ := card_eq_two.mp t
  obtain ⟨x,hi,hj⟩ := not_disjoint_iff.mp (h.hits i (by simp [he]) j (by simp [he]))
  exact ⟨x,(mem.mp hi).1,by simp [he,hi,hj]⟩

lemma Family.extend {A : Finset ℕ} (h : Family A) (hc : A.card < 3) :
    ∃ j ∉ A, Family (insert j A) := by
  obtain ⟨x,hx,ha⟩ := h.point hc
  have bad : ¬ parents x ⊆ A.image label := by
    intro hs
    have e : 3 ≤ (parents x).card := three_labels ⟨_,mem_range.mp hx⟩
    exact (not_le.mpr hc) (e.trans ((card_le_card hs).trans card_image_le))
  obtain ⟨j,hj,hout⟩ := not_subset.mp bad
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
  rw [← point_eq hx,traceCol] at hr
  have hm : x ∈ R (label r) := par (mem_filter.mp hr).1 (mem.mpr ⟨hx,(mem_filter.mp hr).2⟩)
  have he : label (label r) = label r := label_idem r
  have hh (i : ℕ) (hi : i ∈ insert (label r) A) : x ∈ R i := by
    rcases mem_insert.mp hi with rfl|h
    · exact hm
    · exact ha i h
  have hn (i) (hi : i ∈ A) (eq : label i = label r) : False :=
    hout (mem_image.mpr ⟨i,hi,eq⟩)
  refine ⟨label r,fun h => hn _ h he,insert_subset (parent_in r) h.rows,
    fun i hi j hj => not_disjoint_iff.mpr ⟨x,hh _ hi,hh _ hj⟩,?_⟩
  intro i hi j hj heq
  rcases mem_insert.mp hi with rfl|ha <;> rcases mem_insert.mp hj with rfl|hb
  · rfl
  · exact (hn _ hb (heq.symm.trans he)).elim
  · exact (hn _ ha (heq.trans he)).elim
  · exact h.sep ha hb heq

lemma Family.fill {A : Finset ℕ} (h : Family A) :
    ∃ W, A ⊆ W ∧ Family W ∧ 3 ≤ W.card := by
  generalize he : 3-A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases le_or_gt 3 A.card with hh|hh
    · exact ⟨A,Subset.rfl,h,hh⟩
    obtain ⟨j,hj,hf⟩ := h.extend hh
    obtain ⟨W,ha,hw,h3⟩ := ih (3-(insert j A).card)
      (by rw [card_insert_of_notMem hj];omega) hf rfl
    exact ⟨W,(subset_insert ..).trans ha,hw,h3⟩

lemma Family.triangle {W : Finset ℕ} (h : Family W) (hc : W.card = 3) :
    ∃ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, label i < label j ∧ label j < label k ∧ W = {i,j,k} := by
  let B := W.image label
  have hb : B.card = 3 := (card_image_of_injOn h.sep).trans hc
  let f := B.orderEmbOfFin hb
  obtain ⟨i,hi,ei⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 0)
  obtain ⟨j,hj,ej⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 1)
  obtain ⟨k,hk,ek⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 2)
  have ij : label i < label j := by rw [ei,ej];exact f.strictMono (by decide)
  have jk : label j < label k := by rw [ej,ek];exact f.strictMono (by decide)
  refine ⟨i,hi,j,hj,k,hk,ij,jk,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [insert_subset_iff,hi,hj,hk]
  · have h1 : i ≠ j := fun h => ij.ne (congrArg _ h)
    have h2 : i ≠ k := fun h => (ij.trans jk).ne (congrArg _ h)
    have h3 : j ≠ k := fun h => jk.ne (congrArg _ h)
    rw [hc,(card_eq_three.mpr ⟨i,j,k,h1,h2,h3,rfl⟩)]

def reps (A : Finset ℕ) := A.filter fun i =>
  28 ≤ i ∨ ¬ ∃ j ∈ A, 28 ≤ j ∧ label j = label i

lemma rep_fam {A : Finset ℕ} (sub : A ⊆ I) (pairs : ∀ i ∈ A, ∀ j ∈ A, touch i j) :
    Family (reps A) := by
  have h : reps A ⊆ A := filter_subset _ _
  refine ⟨h.trans sub,fun i hi j hj => pairs i (h hi) j (h hj),?_⟩
  intro i hi j hj eq
  obtain ⟨ai,bi⟩ := mem_filter.mp hi
  obtain ⟨aj,bj⟩ := mem_filter.mp hj
  by_cases li : 28 ≤ i
  · exact sibling (sub ai) (sub aj) (pairs i ai j aj) eq li
      (bj.resolve_right fun hn => hn ⟨i,ai,li,eq⟩)
  by_cases lj : 28 ≤ j
  · exact (bi.resolve_left li ⟨j,aj,lj,eq.symm⟩).elim
  rw [base_eq (by omega : i < 28),base_eq (by omega : j < 28)] at eq
  exact eq


def bundle (i : ℕ) (u : Bool) : Finset ℕ := if u then {i,label i} else {i}
def paired (A : Finset ℕ) (i : ℕ) := decide (i ∈ A ∧ 28 ≤ i ∧ label i < 28 ∧ label i ∈ A)
lemma cover {A : Finset ℕ} {r : ℕ} (hr : r ∈ A) :
    ∃ i ∈ reps A, r ∈ bundle i (paired A i) := by
  by_cases h : r ∈ reps A
  · exact ⟨r,h,by unfold bundle;split <;> simp⟩
  have bad : ¬ (28 ≤ r ∨ ¬ ∃ j ∈ A, 28 ≤ j ∧ label j = label r) :=
    fun e => h (mem_filter.mpr ⟨hr,e⟩)
  push Not at bad
  obtain ⟨lt,j,hj,lj,eq⟩ := bad
  rw [show label r = r by exact base_eq lt] at eq
  have hp : paired A j = true := decide_eq_true ⟨hj,lj,by omega,eq.symm ▸ hr⟩
  exact ⟨j,mem_filter.mpr ⟨hj,.inl lj⟩,by simp [bundle,hp,eq]⟩

end Extra
