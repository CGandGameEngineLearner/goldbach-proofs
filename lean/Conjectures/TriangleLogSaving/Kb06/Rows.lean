import Conjectures.TriangleLogSaving.Jr06

/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's JR06 (goldbach-proofs, 8be4850a7), in turn
based on JE02 and carl-joseph-lee's JE01. Row 175 includes row 28.
The other eight replacements are disjoint from both and from one another. -/

namespace KB06
open Finset
open Puncture (mask mark fits)

def D := range 171
def I := range 176
def special : List ℕ := [28, 29, 30, 31, 33, 35, 52, 75, 78, 175]
-- Case 10 uses the sum of the two nested coefficients, with the same
-- representative as case 9. Cases 0 to 9 each omit a single row.
def skip (t : Fin 11) := special.getD t.val 175
def K := Puncture.I \ special.toFinset

-- Keep the parent table fixed. Each replacement has zero parity on
-- both relations of the 169-column system, so it admits a mask.
def rows (i : ℕ) : List ℕ :=
  match i with
    | 28 => [42, 60, 37, 22]
    | 29 => [25, 63, 36, 170]
    | 30 => [28, 64, 38, 125]
    | 31 => [30, 69, 33, 11]
    | 33 => [32, 73, 78, 82]
    | 35 => [8, 77, 14, 18]
    | 52 => [49, 108, 46, 65]
    | 75 => [31, 140, 97, 19]
    | 78 => [23, 150, 56, 12]
    | 175 => [162, 131, 47, 34, 42, 60, 37, 22]
    | _ => C28.rows i

def columnTable : List (List ℕ) :=
  [[0, 2, 8, 36, 58],
   [1, 3, 9, 37, 59],
   [2, 4, 10, 38, 60],
   [3, 5, 11, 39, 61],
   [4, 6, 12, 40, 62],
   [5, 6, 11, 123, 145, 174],
   [0, 6, 22, 134, 140, 174],
   [0, 5, 13, 41, 56],
   [1, 6, 7, 35, 57],
   [7, 15, 23, 43, 79],
   [8, 16, 24, 44, 80],
   [0, 1, 23, 31, 84, 107, 141],
   [1, 2, 24, 78, 136, 142, 169],
   [9, 17, 25, 45, 81],
   [2, 3, 25, 35, 114, 115, 137],
   [10, 18, 26, 46, 82],
   [11, 24, 26, 110, 136, 151],
   [11, 19, 27, 47, 83],
   [4, 5, 27, 35, 89, 116, 139],
   [0, 9, 15, 75, 99, 149, 168],
   [1, 10, 16, 85, 100, 150],
   [12, 20, 21, 48, 77],
   [2, 17, 22, 28, 129, 162, 170, 175],
   [13, 14, 22, 42, 78],
   [3, 12, 18, 102, 124, 143],
   [1, 14, 16, 29, 72],
   [4, 13, 19, 125, 131, 172],
   [5, 7, 20, 117, 132, 147],
   [2, 15, 17, 30, 73],
   [6, 8, 14, 90, 92, 98],
   [3, 16, 18, 31, 74],
   [4, 17, 19, 32, 75],
   [5, 18, 20, 33, 76],
   [6, 14, 15, 31, 118, 126, 127],
   [0, 15, 16, 112, 128, 155, 175],
   [1, 16, 17, 101, 113, 156],
   [2, 17, 18, 29, 86, 130, 157],
   [3, 18, 19, 28, 87, 158, 159, 175],
   [4, 19, 20, 30, 103, 144, 160],
   [5, 14, 20, 98, 104, 173],
   [6, 14, 19, 34, 70],
   [0, 16, 22, 100, 106, 168],
   [0, 15, 20, 28, 71, 175],
   [1, 17, 23, 85, 157, 163],
   [9, 21, 22, 50, 65],
   [2, 18, 24, 102, 164, 170],
   [3, 19, 25, 52, 109, 131, 143],
   [4, 20, 26, 132, 138, 172, 175],
   [10, 22, 23, 51, 66],
   [11, 23, 24, 52, 67],
   [5, 14, 27, 111, 117, 126],
   [12, 24, 25, 53, 68],
   [6, 15, 21, 99, 105, 146],
   [7, 8, 13, 92, 119, 153],
   [3, 18, 23, 115, 130, 135],
   [8, 9, 10, 121, 148, 150],
   [9, 10, 11, 78, 93, 122, 123],
   [13, 25, 26, 54, 69],
   [7, 26, 27, 55, 63],
   [8, 21, 27, 49, 64],
   [0, 6, 12, 28, 124, 146, 175],
   [10, 11, 12, 94, 95, 124],
   [13, 21, 26, 125, 133, 166],
   [0, 1, 13, 29, 97, 140],
   [1, 2, 7, 30, 141, 147],
   [12, 13, 18, 52, 97, 130, 152],
   [7, 22, 27, 111, 119, 134],
   [8, 14, 23, 107, 126, 148],
   [9, 15, 24, 93, 127, 164],
   [2, 3, 8, 31, 120, 142],
   [10, 16, 25, 94, 109, 128],
   [3, 4, 26, 32, 87, 166],
   [11, 12, 17, 96, 101, 151],
   [5, 6, 11, 33, 146, 151],
   [12, 25, 27, 96, 109, 167],
   [13, 19, 21, 105, 153, 159],
   [5, 6, 21, 34, 89, 161],
   [7, 8, 13, 35, 97, 148],
   [2, 14, 22, 33, 106, 142, 154],
   [3, 15, 23, 87, 99, 163],
   [7, 8, 9, 36, 93, 147],
   [8, 9, 10, 37, 92, 94],
   [4, 16, 24, 33, 136, 144, 156],
   [5, 17, 25, 129, 137, 173],
   [9, 10, 11, 38, 149, 151],
   [10, 11, 12, 39, 150, 152],
   [11, 12, 13, 40, 123, 153],
   [6, 18, 26, 102, 110, 118],
   [7, 12, 13, 41, 91, 124],
   [0, 19, 27, 84, 103, 139],
   [6, 8, 14, 42, 120, 174],
   [0, 9, 15, 43, 84, 121],
   [1, 10, 16, 44, 122, 141],
   [1, 20, 21, 105, 113, 132],
   [1, 20, 21, 104, 141, 161],
   [2, 11, 17, 45, 95, 142],
   [3, 12, 18, 46, 96, 171],
   [2, 14, 22, 75, 86, 98, 134],
   [4, 13, 19, 47, 97, 116],
   [3, 15, 23, 107, 155, 171],
   [4, 16, 24, 100, 116, 164],
   [5, 7, 20, 48, 89, 119],
   [5, 17, 25, 89, 109, 157],
   [1, 20, 21, 49, 85, 160],
   [2, 14, 22, 50, 114, 126],
   [3, 15, 23, 51, 127, 143],
   [6, 18, 26, 90, 138, 158],
   [0, 19, 27, 111, 112, 131],
   [4, 16, 24, 52, 128, 172],
   [5, 17, 25, 53, 101, 117],
   [6, 18, 26, 54, 130, 174],
   [0, 19, 27, 55, 159, 168],
   [0, 6, 12, 56, 90, 152],
   [0, 1, 13, 57, 125, 168],
   [0, 15, 27, 127, 140, 167],
   [1, 2, 7, 58, 85, 119],
   [2, 3, 8, 59, 148, 170],
   [15, 16, 21, 100, 127, 161],
   [2, 8, 17, 92, 101, 114],
   [3, 4, 9, 60, 121, 143],
   [4, 5, 10, 61, 122, 172],
   [3, 4, 26, 88, 110, 171],
   [4, 19, 24, 88, 108, 159],
   [5, 6, 11, 62, 95, 117],
   [7, 19, 20, 63, 104, 131],
   [5, 20, 25, 30, 145, 160, 165],
   [8, 14, 20, 64, 132, 154],
   [9, 14, 15, 65, 154, 155],
   [10, 15, 16, 66, 99, 156],
   [11, 16, 17, 67, 100, 129],
   [12, 17, 18, 68, 129, 158],
   [6, 14, 26, 146, 154, 166, 175],
   [7, 22, 27, 139, 147, 162],
   [13, 18, 19, 69, 102, 103],
   [5, 14, 27, 70, 145, 167],
   [8, 21, 23, 92, 105, 135],
   [6, 15, 21, 71, 133, 174],
   [0, 16, 22, 72, 84, 162],
   [1, 17, 23, 73, 135, 169],
   [2, 18, 24, 74, 108, 114],
   [3, 19, 25, 75, 165, 171],
   [9, 22, 24, 106, 108, 121],
   [10, 23, 25, 122, 163, 165],
   [11, 24, 26, 95, 138, 164],
   [12, 25, 27, 111, 137, 152],
   [13, 21, 26, 97, 138, 161],
   [7, 20, 22, 91, 106, 160],
   [11, 20, 26, 76, 123, 166],
   [8, 21, 23, 120, 161, 163],
   [5, 6, 21, 77, 118, 173],
   [0, 6, 22, 78, 112, 118],
   [0, 1, 23, 79, 112, 113],
   [1, 2, 24, 80, 86, 113],
   [7, 8, 9, 91, 120, 149],
   [2, 3, 25, 81, 86, 87],
   [3, 4, 26, 82, 115, 116],
   [14, 20, 26, 110, 126, 160],
   [14, 15, 27, 98, 99, 139],
   [4, 5, 27, 83, 144, 173],
   [7, 12, 13, 96, 125, 147],
   [1, 7, 27, 91, 167, 169],
   [3, 9, 22, 93, 162, 171],
   [1, 16, 21, 128, 133, 169, 175],
   [12, 25, 27, 124, 139, 165],
   [16, 17, 22, 128, 134, 157],
   [17, 18, 23, 101, 102, 107],
   [3, 9, 22, 115, 134, 149],
   [4, 10, 23, 88, 135, 150],
   [18, 19, 24, 130, 131, 136],
   [4, 10, 23, 94, 107, 144],
   [19, 20, 25, 29, 132, 137, 159]]

def cols (x : ℕ) := columnTable.getD x []
def rb (i : ℕ) := mask (rows i)
def hit (x i : ℕ) := (rb i).testBit x = true
instance (x i : ℕ) : Decidable (hit x i) := by unfold hit; infer_instance

def R (i : ℕ) := D.filter (fun x => hit x i)
def traceCol (x : ℕ) := I.filter (fun i => hit x i)
def points (x : ℕ) := (cols x).toFinset

lemma mem {x i : ℕ} : x ∈ R i ↔ x ∈ D ∧ hit x i := mem_filter
lemma inside (i : ℕ) : R i ⊆ D := filter_subset _ _

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma row_bound : ∀ i : Fin 176, (rows i).toFinset ⊆ D := by decide +kernel

lemma tab {i : ℕ} (hi : i ∈ I) : (rows i).toFinset = R i := by
  have hb : (rows i).toFinset ⊆ D := row_bound ⟨_,mem_range.mp hi⟩
  ext x
  rw [mem,hit,rb,mark,← List.mem_toFinset]
  exact ⟨fun h => ⟨hb h,h⟩,fun h => h.2⟩

lemma bit {i : ℕ} (hi : i ∈ I) (x : ℕ) : (rb i).testBit x = true ↔ x ∈ R i := by
  rw [rb,mark,← List.mem_toFinset,tab hi]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
lemma col_check : ∀ x : Fin 171, traceCol x = points x := by decide +kernel

lemma point_eq {x : ℕ} (hx : x ∈ D) : traceCol x = points x :=
  col_check ⟨_,mem_range.mp hx⟩


lemma in_I {i} (hi : i ∈ K) : i ∈ I :=
  mem_range.mpr (lt_trans (mem_range.mp (mem_sdiff.mp hi).1) (by decide))

lemma parent {i : ℕ} (hi : i < 28) : i ∈ K :=
  (show ∀ i : Fin 28, i.val ∈ K by decide +kernel) ⟨i,hi⟩

lemma skipped (t : Fin 11) : skip t ∈ I ∧ skip t ∉ K :=
  (show ∀ t : Fin 11, skip t ∈ I ∧ skip t ∉ K by decide +kernel) t

lemma classify {i : ℕ} (hi : i ∈ I) : i ∈ K ∨ ∃ t : Fin 11, t ≠ 10 ∧ skip t = i :=
  (show ∀ i : Fin 176, i.val ∈ K ∨ ∃ t : Fin 11, t ≠ 10 ∧ skip t = i.val by decide +kernel)
    ⟨_,mem_range.mp hi⟩

set_option maxRecDepth 8192 in
lemma apart : ∀ a b : Fin 11, skip a ≠ skip b →
    (skip a = 28 ∧ skip b = 175) ∨ (skip a = 175 ∧ skip b = 28) ∨
    rb (skip a) &&& rb (skip b) = 0 := by
  decide +kernel

lemma nested : R 28 ⊆ R 175 := by
  rw [← tab (by decide : 28 ∈ I), ← tab (by decide : 175 ∈ I)]
  decide +kernel

lemma preserved {i : ℕ} (hi : i ∈ K) : R i = C28.R i := by
  have eq : rows i = C28.rows i :=
    (show ∀ j ∈ K, rows j = C28.rows j by decide +kernel) _ hi
  rw [← tab (in_I hi),← C28.tab (mem_sdiff.mp hi).1,eq]

-- For the sparse case it suffices to test unions of two of these
-- 38 sets. Every unmodified child lies in its original parent.
def group (p : ℕ) := if p < 28 then p else special.getD (p-28) 175

lemma group_in {p : ℕ} (hp : p < 38) : group p ∈ I :=
  (show ∀ p : Fin 38, group p ∈ I by decide +kernel) ⟨_,hp⟩

lemma enclose {i : ℕ} (hi : i ∈ I) : ∃ p < 38, R i ⊆ R (group p) := by
  rcases classify hi with hk|⟨t,ht,rfl⟩
  · have h := Nat.mod_lt i (by decide : 0 < 28)
    refine ⟨i % 28, by omega, ?_⟩
    rw [group,ite_eq_left h,preserved hk,preserved (parent h)]
    exact fun _ hx => C28.par hx
  · refine ⟨28 + t.val,by omega,?_⟩
    rw [group,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    exact Subset.rfl

noncomputable def score (w : ℕ → ℝ) (i : ℕ) :=
  (∑ x ∈ D, w x) - 2 * ∑ x ∈ R i, w x

def touch (i j : ℕ) := ¬ Disjoint (R i) (R j)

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

end

noncomputable section
open scoped Classical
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

end KB06
