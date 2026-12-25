import Conjectures.TriangleLogSaving.Oa06.FixedScreen

namespace OA06Proof

open OA04Proof Finset

noncomputable section
open scoped Classical

def live (m : ℕ → ℝ) : Finset ℕ := D.filter fun x => 0 < m x
def diff (d : ℕ → ℝ) : Finset ℕ := D.filter fun x => d x ≠ 0
def Half (m : ℕ → ℝ) (B : Finset ℕ) : Prop := 2 * ∑ x ∈ B, m x = ∑ x ∈ D, m x
def active (t : Fin 64) (e : ℕ) (d : ℕ → ℝ) : Finset ℕ :=
  (I.erase e).filter fun i => linOf (tabOf (tableOfIdx t) i) d ≠ 0

structure Scene (t : Fin 64) (e : ℕ) (m d : ℕ → ℝ) : Prop where
  nn : ∀ x ∈ D, 0 ≤ m x
  incl : diff d ⊆ live m
  size : 3 ≤ (live m).card
  bal : ∀ i ∈ active t e d, Half m (tabOf (tableOfIdx t) i)

lemma act_in (t : Fin 64) (e : ℕ) (d : ℕ → ℝ) : active t e d ⊆ I :=
  (filter_subset ..).trans (erase_subset ..)

lemma pos_in (m : ℕ → ℝ) : live m ⊆ D := filter_subset _ _
lemma supp_in (d : ℕ → ℝ) : diff d ⊆ D := filter_subset _ _

lemma tabOfIdx_sub_D (t : Fin 64) (i : ℕ) : tabOf (tableOfIdx t) i ⊆ D := by
  let i0 : Fin 2 := ⟨t.val / 32, by omega⟩
  let i1 : Fin 8 := ⟨(t.val / 4) % 8, by omega⟩
  let i2 : Fin 4 := ⟨t.val % 4, by omega⟩
  exact tabOf_sub_D i0 i1 i2

lemma linOf_eq_sub {U : Finset ℕ} (hU : U ⊆ D) (w : ℕ → ℝ) :
    linOf U w = (∑ x ∈ D, w x) - 2 * ∑ x ∈ U, w x := by
  have he (x : ℕ) : (if x ∈ U then -w x else w x) = w x - 2 * (if x ∈ U then w x else 0) := by
    split_ifs <;> ring
  rw [linOf]
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr hU]

lemma linOf_sub (U : Finset ℕ) (w v : ℕ → ℝ) :
    linOf U (fun x => w x - v x) = linOf U w - linOf U v := by
  simp only [linOf, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

lemma linOf_add (U : Finset ℕ) (w v : ℕ → ℝ) :
    linOf U (fun x => w x + v x) = linOf U w + linOf U v := by
  simp only [linOf, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

lemma make_scene (t : Fin 64) {w v : ℕ → ℝ} {e : ℕ}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (he : ∀ i ∈ I.erase e, (linOf (tabOf (tableOfIdx t) i) w) ^ 2 = (linOf (tabOf (tableOfIdx t) i) v) ^ 2) :
    Scene t e (fun x => w x + v x) (fun x => w x - v x) := by
  constructor
  · exact fun x hx => add_nonneg (hw _ hx) (hv _ hx)
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, ?_⟩
    rcases hd.lt_or_gt with a | a <;> linarith [hw x hx, hv x hx]
  · apply hc.trans
    apply card_le_card
    intro x hx
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, add_pos_of_pos_of_nonneg hp (hv _ hx)⟩
  · intro i hi
    obtain ⟨hi_er, hdnz⟩ := mem_filter.mp hi
    have hsq := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi_er)
    have hadd : linOf (tabOf (tableOfIdx t) i) (fun x => w x + v x) = 0 := by
      rw [linOf_add]
      rcases hsq with h1 | h1
      · exfalso; exact hdnz (by rw [linOf_sub, h1, sub_self])
      · linarith
    rw [linOf_eq_sub (tabOfIdx_sub_D t i)] at hadd
    unfold Half
    linarith

variable {t : Fin 64} {e : ℕ} {m d : ℕ → ℝ}

lemma vanish (h : Scene t e m d) {A B : Finset ℕ} (ab : A ⊆ B) (hb : B ⊆ D)
    (eq : ∑ x ∈ A, m x = ∑ x ∈ B, m x) {z : ℕ} (hz : z ∈ live m)
    (bz : z ∈ B) : z ∈ A := by
  by_contra out
  have hh := sum_sdiff_eq_sub (f := m) ab
  rw [eq, sub_self] at hh
  have h0 := (sum_eq_zero_iff_of_nonneg (fun x hx => h.nn x (hb (mem_sdiff.mp hx).1))).mp hh
  exact (mem_filter.mp hz).2.ne' (h0 z (mem_sdiff.mpr ⟨bz, out⟩))

lemma full (h : Scene t e m d) {A B : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D)
    (u : Half m A) (v : Half m B) (hd : Disjoint A B) : live m ⊆ A ∪ B := by
  intro x hx
  apply vanish h (union_subset ha hb) Subset.rfl _ hx (pos_in _ hx)
  rw [sum_union hd]
  unfold Half at u v
  linarith

lemma zero_on_sdiff (h : Scene t e m d) {A B : Finset ℕ} (ab : A ⊆ B) (hb : B ⊆ D)
    (ha : Half m A) (hb' : Half m B) {x : ℕ} (hxB : x ∈ B) (hxA : x ∉ A) : d x = 0 := by
  by_contra hdnz
  have hl : x ∈ live m := h.incl (mem_filter.mpr ⟨hb hxB, hdnz⟩)
  have heq : ∑ y ∈ A, m y = ∑ y ∈ B, m y := by unfold Half at ha hb'; linarith
  exact hxA (vanish h ab hb heq hl hxB)

lemma tied_sub (h : Scene t e m d) {a b : ℕ}
    (sub : tabOf (tableOfIdx t) a ⊆ tabOf (tableOfIdx t) b)
    (ha : Half m (tabOf (tableOfIdx t) a)) (hb : Half m (tabOf (tableOfIdx t) b)) :
    linOf (tabOf (tableOfIdx t) b) d = linOf (tabOf (tableOfIdx t) a) d := by
  have heq : ∑ x ∈ tabOf (tableOfIdx t) a, d x = ∑ x ∈ tabOf (tableOfIdx t) b, d x := by
    refine sum_subset sub fun x hx hn => zero_on_sdiff h sub (tabOfIdx_sub_D t b) ha hb hx hn
  rw [linOf_eq_sub (tabOfIdx_sub_D t b), linOf_eq_sub (tabOfIdx_sub_D t a), heq]

lemma tab_sub_owner (t : Fin 64) {i : ℕ} (hi : i < 179) :
    tabOf (tableOfIdx t) i ⊆ tabOf (tableOfIdx t) (owner i) := by
  intro x hx
  have hgp := (tabGeom_props t).1 ⟨i, hi⟩
  have h1 : (tabMask t.val i).testBit x = true := (tabMask_testBit_iff t hi x).mpr hx
  have h2 : (tabMask t.val i &&& om (owner i)).testBit x = true := by rw [hgp.1]; exact h1
  rw [Nat.testBit_and, Bool.and_eq_true] at h2
  exact (om_testBit_iff_tab t (parent_isFix (owner_lt ⟨i, hi⟩)) x).mp h2.2

end

end OA06Proof
