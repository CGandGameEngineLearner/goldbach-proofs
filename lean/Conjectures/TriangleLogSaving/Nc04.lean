import Mathlib
import Conjectures.TriangleLogSaving.Ks03
import Conjectures.TriangleLogSaving.J12.Columns

/- SPDX-License-Identifier: Apache-2.0
Proof of Conjectures.TriangleLogSaving.Nc04.
Uses the single-erasure collision classification from Ks03 (Balance, LiftGraph,
LiftFrame), the quadratic-nonresidue column bitmasks from J12.Columns, and the
linear-algebra/midpoint technique adapted from Nc01, Nc02, and Nc06 in
goldbach-proofs.
-/

namespace Nc04Proof
open Finset Extra
open JRSeven (D)
open OnePoint (read moving val bounded mv)
open scoped Classical

def permute : ℕ :=
  3686971445213100271328382669024180343273744491036150715614693374862655643492191974580678704944878495034267280746136930036367726046600311789135058517613437531434234860173294905845731306606956055350396168186365259328947616933318904785604771080516863276897326862553254472786160015538408324811893588973574889695362994677185442671128672033919763708735999146578278328525479192003023703692341715670664021852562303988656563749423938439297537026680045557731316849895032208510199286809770522707164819579473092104106649722920152153568526277838049754558747400345635690759681604642375726352881664192174052949933801157017155766715056825252556719178175568640544622252968702021995141035636665897455397286268787952401137660811670373123324097930250485510710830475443304323985086089334341905

def f (x : ℕ) : ℕ := (permute / 2 ^ (15 * x)) % 32768

def qbitList : List ℕ :=
  [167, 161, 160, 159, 169, 165, 164, 158, 166, 155, 163, 170, 168, 154, 162, 151, 153, 149,
   157, 156, 148, 147, 144, 140, 146, 139, 141, 135, 138, 145, 134, 130, 129, 143, 125, 142,
   132, 131, 121, 114, 152, 122, 127, 118, 126, 106, 100, 117, 150, 124, 99, 137, 97, 107,
   102, 94, 89, 120, 116, 115, 136, 93, 79, 133, 128, 87, 78, 74, 72, 123, 83, 113, 67, 119,
   82, 75, 112, 111, 65, 61, 109, 104, 70, 55, 103, 101, 110, 68, 96, 54, 108, 92, 105, 66,
   46, 98, 95, 45, 90, 62, 56, 85, 41, 84, 81, 91, 53, 52, 88, 86, 77, 76, 80, 73, 50, 71,
   63, 39, 38, 60, 59, 47, 36, 69, 64, 43, 51, 49, 58, 48, 57, 33, 27, 40, 44, 26, 32, 31,
   28, 25, 42, 19, 37, 35, 34, 29, 24, 17, 16, 8, 30, 23, 3, 22, 2, 1, 14, 12, 0, 21, 15,
   13, 11, 10, 20, 18, 9, 7, 5, 4, 6]

def qbit (x : ℕ) : ℕ := qbitList.getD x 0

def cols169 : List (ℕ × ℕ) := J12.cols.take 169

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma qbit_ok : ∀ x : Fin 171,
    J12.QQlist.contains (f x.val) = true ∧
    J12.QQlist.idxOf (f x.val) = qbit x.val ∧
    qbit x.val < 171 := by decide +kernel

set_option maxRecDepth 4096 in
lemma cols169_keys : cols169.map Prod.fst = List.range 169 := by decide +kernel

lemma cols169_len : cols169.length = 169 := by
  have h := congrArg List.length cols169_keys
  rw [List.length_map, List.length_range] at h
  exact h

lemma f_mem_QQ {x : ℕ} (hx : x ∈ D) : f x ∈ J12.QQ := by
  have h := (qbit_ok ⟨x, mem_range.mp hx⟩).1
  rw [J12.qq_eq, List.mem_toFinset]
  exact List.contains_iff_mem.mp h

lemma idxOf_f {x : ℕ} (hx : x ∈ D) : J12.QQlist.idxOf (f x) = qbit x :=
  (qbit_ok ⟨x, mem_range.mp hx⟩).2.1

lemma qbit_lt {x : ℕ} (hx : x ∈ D) : qbit x < 171 :=
  (qbit_ok ⟨x, mem_range.mp hx⟩).2.2

lemma cols169_fst {k : ℕ} (hk : k < 169) :
    (cols169[k]'(cols169_len ▸ hk)).1 = k := by
  have h1 : (cols169.map Prod.fst)[k]'(by rw [cols169_keys, List.length_range]; exact hk) =
      (List.range 169)[k]'(by rw [List.length_range]; exact hk) := by
    simp only [cols169_keys]
  rw [List.getElem_map, List.getElem_range] at h1
  exact h1

lemma cols169_mem {k : ℕ} (hk : k < 169) :
    (k, (cols169[k]'(cols169_len ▸ hk)).2) ∈ J12.cols := by
  have hmem : cols169[k]'(cols169_len ▸ hk) ∈ cols169 := List.getElem_mem _
  have hmem' : cols169[k]'(cols169_len ▸ hk) ∈ J12.cols := List.mem_of_mem_take hmem
  have hfst := cols169_fst hk
  have heq : (k, (cols169[k]'(cols169_len ▸ hk)).2) = cols169[k]'(cols169_len ▸ hk) :=
    Prod.ext hfst.symm rfl
  rw [heq]
  exact hmem'

lemma col_testBit {k : ℕ} (hk : k < 169) {x : ℕ} (hx : x ∈ D) :
    (cols169[k]'(cols169_len ▸ hk)).2.testBit (qbit x) = true ↔ Odd (J12.bit (f x) k) := by
  rw [← idxOf_f hx]
  exact J12.cols_spec k _ (cols169_mem hk) (f x) (f_mem_QQ hx)

noncomputable def cutOf (V : Finset ℕ) : Finset ℕ :=
  D.filter fun x => f x ∈ J12.C V

lemma mem_cutOf_single {k : ℕ} (hk : k < 169) {x : ℕ} (hx : x ∈ D) :
    x ∈ cutOf {k} ↔ (cols169[k]'(cols169_len ▸ hk)).2.testBit (qbit x) = true := by
  simp only [cutOf, J12.C, mem_filter, hx, true_and, f_mem_QQ hx, sum_singleton]
  exact (col_testBit hk hx).symm

lemma mem_cutOf_pair {j1 j2 : ℕ} (h1 : j1 < 169) (h2 : j2 < 169) (hne : j1 ≠ j2)
    {x : ℕ} (hx : x ∈ D) :
    x ∈ cutOf {j1, j2} ↔
      ((cols169[j1]'(cols169_len ▸ h1)).2 ^^^ (cols169[j2]'(cols169_len ▸ h2)).2).testBit
        (qbit x) = true := by
  simp only [cutOf, J12.C, mem_filter, hx, true_and, f_mem_QQ hx, sum_pair hne]
  rw [Nat.testBit_xor, J12.xor_true_iff, col_testBit h1 hx, col_testBit h2 hx,
    Nat.not_odd_iff_even, Nat.odd_add]

def lin (U : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ x ∈ D, if x ∈ U then -w x else w x

lemma lin_eq {U : Finset ℕ} (hU : U ⊆ D) (w : ℕ → ℝ) :
    lin U w = (∑ x ∈ D, w x) - 2 * ∑ x ∈ U, w x := by
  have h (x : ℕ) : (if x ∈ U then -w x else w x) = w x - 2 * if x ∈ U then w x else 0 := by
    split <;> ring
  unfold lin
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr hU]

lemma lin_sdiff {U : Finset ℕ} (hU : U ⊆ D) (w : ℕ → ℝ) :
    lin (D \ U) w = -lin U w := by
  rw [lin_eq sdiff_subset, lin_eq hU, sum_sdiff_eq_sub hU]
  ring

lemma lin_add (U : Finset ℕ) (w v : ℕ → ℝ) :
    lin U (w + v) = lin U w + lin U v := by
  unfold lin
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.add_apply]
  split <;> ring

lemma lin_sub (U : Finset ℕ) (w v : ℕ → ℝ) :
    lin U (w - v) = lin U w - lin U v := by
  unfold lin
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply]
  split <;> ring

lemma read_eq_lin_sq (U : Finset ℕ) (w : ℕ → ℝ) :
    read U w = lin U w ^ 2 := rfl

lemma lin_R (i : ℕ) (w : ℕ → ℝ) : lin (R i) w = score w i :=
  Extra.readout w i

def Pos (w : ℕ → ℝ) : Prop := ∀ x ∈ D, 0 < w x

def Works (e : ℕ) (V : Finset ℕ) : Prop :=
  ∀ w v : ℕ → ℝ, Pos w → Pos v → LiftFrame.Agree e w v →
    read (cutOf V) w = read (cutOf V) v → ∀ x ∈ D, w x = v x

-- =========================================================================
-- Part 1: Positive certification that (52, {81, 116}) works
-- =========================================================================

def uTargetD : ℕ := 1422843139595630567892755132216001483168910086434133

def uTargetQ : ℕ :=
  (cols169[81]'(by rw [cols169_len]; decide)).2 ^^^
  (cols169[116]'(by rw [cols169_len]; decide)).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma uTarget_bits : ∀ x : Fin 171,
    uTargetD.testBit x.val = uTargetQ.testBit (qbit x.val) := by decide +kernel

lemma mem_uTarget {x : ℕ} (hx : x ∈ D) :
    x ∈ cutOf {81, 116} ↔ uTargetD.testBit x = true := by
  rw [mem_cutOf_pair (by decide) (by decide) (by decide) hx]
  change uTargetQ.testBit (qbit x) = true ↔ _
  rw [uTarget_bits ⟨x, mem_range.mp hx⟩]

def cScale : ℤ := 993278
def cTotal : ℤ := -36687538

def cList : List ℤ :=
  [-14917435, 1563645, -8479245, -6321463, -5159159, -8669303, -8417205, -412087,
   -9785704, -12020046, -1816446, -1028087, -18289518, -10080603, -3027249, -4600249,
   -6975578, -4681770, -3076661, -11988135, -8327302, -5867449, -14787030, -11165764,
   -2787185, -5134288, -2496213, -11489428, 6832683, -4013394, 3322605, 883685,
   -2606879, 702889, 7332578, -3174303, 3178230, -951995, -6218663, -8333512,
   13665113, 1530859, -814957, -2619551, 4665474, 118448, -2493172, 3690731,
   6682643, 534259, 9165794, 8136106, -1535193, -487685, -4770106, 5076170,
   12412389, -7407180, 1294315, -1110549, 7839777, 2189352, 353639, -8525572,
   7767914, 4668323, -4802809, -2324179, 12025849, 4634080, -211926, 2171895,
   -5394554, -4401749, -3350391, 5595535, 529969, 6961218, 10862709, -745646,
   -2964137, 3870526, -7964638, 2967789, 14081210, -7032509, -1332056, -450604,
   -1045715, -2339832, -818125, -6016109, 5600419, 5135152, -6699319, -5434088,
   11340406, 503833, -2392544, -962049, -2030633, -3228720, -171358, 2835547,
   4569268, 475805, 11406450, 3483865, -2881538, 4168516, -2824580, 3438226,
   11266222, -4841430, 1734612, -1091860, 5186203, 4354636, -1854391, -5774527,
   4197985, 2228941, -4391574, -4719407, 14427050, 3537347, -2454012, 1512698,
   -2383293, -1800161, 913055, 5843420, -850399, -1134122, 11177716, 2895563,
   -6751624, 1445114, -1014057, 3631111, 9096824, -10892651, 664334, -5408458,
   3509693, 3993594, 1524017, -3942675, 5101734, 5195553, -1555609, -2952719,
   12182764, 2605372, -3624390, -236797, 316723, -1190453, -3018147, 6014602,
   288948, 114081, 9152979, 4659721, -6080778, -992057, -1806090, 1557182,
   9457096, -3050333, 1754819, 0, 0, 0, 0]

def cVal (i : ℕ) : ℤ := cList.getD i 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 28000000 in
lemma cProbe_ok :
    (∑ i ∈ Extra.I, cVal i) = cTotal ∧
    cVal 175 = 0 ∧
    ∀ x : Fin 171,
      cTotal - 2 * (∑ i ∈ Extra.points x.val, cVal i) =
        if uTargetD.testBit x.val then -cScale else cScale := by decide +kernel

lemma eval_cProbe (d : ℕ → ℝ) :
    ∑ i ∈ Extra.I, (cVal i : ℝ) * val d i = (cScale : ℝ) * lin (cutOf {81, 116}) d := by
  have heq : ∑ i ∈ Extra.I, (cVal i : ℝ) * val d i =
      ∑ i ∈ Extra.I, (cVal i : ℝ) * score d i := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h175 : i = 175
    · subst i; simp [cProbe_ok.2.1]
    · simp [OnePoint.val, h175]
  rw [heq]
  have aux (i : ℕ) : (cVal i : ℝ) * score d i =
      ∑ x ∈ D, ((cVal i : ℝ) - 2 * if hit x i then (cVal i : ℝ) else 0) * d x := by
    rw [score, R, sum_filter]
    simp only [sub_mul, mul_assoc, ite_mul, zero_mul, sum_sub_distrib, ← mul_sum]
    rw [mul_sub, mul_left_comm _ 2]
    simp only [mul_sum, mul_ite, mul_zero]
  simp_rw [aux]
  rw [sum_comm]
  unfold lin
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, ← sum_filter]
  have hcol := cProbe_ok.2.2 ⟨x, mem_range.mp hx⟩
  rw [← cProbe_ok.1, ← Extra.point_eq hx, Extra.traceCol] at hcol
  have hcast : (∑ i ∈ Extra.I, (cVal i : ℝ)) -
      2 * (∑ i ∈ Extra.I.filter (fun i => hit x i), (cVal i : ℝ)) =
      ((if uTargetD.testBit x then -cScale else cScale : ℤ) : ℝ) := by
    exact_mod_cast hcol
  rw [hcast]
  have hmem := mem_uTarget hx
  by_cases hu : x ∈ cutOf {81, 116}
  · rw [ite_eq_left (hmem.mp hu), ite_eq_left hu]
    push_cast; ring
  · have hf : uTargetD.testBit x = false := Bool.eq_false_iff.mpr fun ht => hu (hmem.mpr ht)
    rw [hf, ite_eq_right hu]
    simp

def col5 (i : ℕ) : GVec :=
  ![vec i 0, vec i 1, vec i 2, vec i 3, cVal i]

lemma orthogonal5 {d : ℕ → ℝ} (hz : lin (cutOf {81, 116}) d = 0) (p : Fin 5) :
    ∑ i ∈ Extra.I, (col5 i p : ℝ) * val d i = 0 := by
  by_cases h4 : p = 4
  · subst p
    change ∑ i ∈ Extra.I, (cVal i : ℝ) * val d i = 0
    rw [eval_cProbe, hz, mul_zero]
  have hcol (i : ℕ) : col5 i p = vec i p := by fin_cases p <;> simp [col5] at *
  simp_rw [hcol]
  exact OnePoint.earlier d p h4

def subOv : List ℕ := [29, 35, 78]
def disOv : List ℕ := [28, 30, 31, 33, 75]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma ov_geom :
    uTargetD.testBit 4 = true ∧ uTargetD.testBit 1 = false ∧
    (∀ r ∈ subOv, r < 176 ∧ (rb r &&& uTargetD) = rb r ∧ (rb r).testBit 4 = false) ∧
    (∀ r ∈ disOv, r < 176 ∧ (rb r &&& uTargetD) = 0 ∧ (rb r).testBit 1 = false) := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma no_half_uTarget_gen {m : ℕ → ℝ} {U : Finset ℕ} (hm : Pos m)
    (hUsub : U ⊆ D) (hUmem : ∀ x ∈ D, x ∈ U ↔ uTargetD.testBit x = true)
    {r : ℕ} (hr : r ∈ subOv ∨ r ∈ disOv) (hR : Half m (R r)) : ¬ Half m U := by
  intro hU
  rcases hr with hs | hd
  · obtain ⟨hrI, hsubBit, h4out⟩ := ov_geom.2.2.1 r hs
    have hsub : R r ⊆ U := by
      intro x hx
      have hxD : x ∈ D := Extra.inside r hx
      have hrb : (rb r).testBit x = true := (Extra.bit (mem_range.mpr hrI) x).mpr hx
      have hand : (rb r &&& uTargetD).testBit x = true := by rw [hsubBit]; exact hrb
      rw [Nat.testBit_and, Bool.and_eq_true] at hand
      exact (hUmem x hxD).mpr hand.2
    have h4D : 4 ∈ D := mem_range.mpr (by decide)
    have h4in : 4 ∈ U := (hUmem 4 h4D).mpr ov_geom.1
    have h4no : 4 ∉ R r := fun h => by
      have ht := (Extra.bit (mem_range.mpr hrI) 4).mpr h
      rw [h4out] at ht; cases ht
    have hlt := sum_lt_sum_of_subset (f := m) hsub h4in h4no (hm 4 h4D)
      (fun y hy _ => (hm y (hUsub hy)).le)
    unfold Half at hR hU
    linarith
  · obtain ⟨hrI, hdisBit, h1out⟩ := ov_geom.2.2.2 r hd
    have hdis : Disjoint (R r) U := by
      refine disjoint_left.mpr fun x hxr hxu => ?_
      have hxD : x ∈ D := Extra.inside r hxr
      have hrb : (rb r).testBit x = true := (Extra.bit (mem_range.mpr hrI) x).mpr hxr
      have hu : uTargetD.testBit x = true := (hUmem x hxD).mp hxu
      have hand : (rb r &&& uTargetD).testBit x = true := by
        rw [Nat.testBit_and, hrb, hu]; rfl
      rw [hdisBit, Nat.zero_testBit] at hand; cases hand
    have hsub : R r ∪ U ⊆ D := union_subset (Extra.inside r) hUsub
    have h1D : 1 ∈ D := mem_range.mpr (by decide)
    have h1no : 1 ∉ R r ∪ U := by
      rw [mem_union, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have ht := (Extra.bit (mem_range.mpr hrI) 1).mpr h
        rw [h1out] at ht; cases ht
      · have ht := (hUmem 1 h1D).mp h
        rw [ov_geom.2.1] at ht; cases ht
    have hlt := sum_lt_sum_of_subset (f := m) hsub h1D h1no (hm 1 h1D)
      (fun y hy _ => (hm y hy).le)
    rw [sum_union hdis] at hlt
    unfold Half at hR hU
    linarith

lemma no_half_uTarget {m : ℕ → ℝ} (hm : Pos m) {r : ℕ}
    (hr : r ∈ subOv ∨ r ∈ disOv) (hR : Half m (R r)) : ¬ Half m (cutOf {81, 116}) :=
  no_half_uTarget_gen hm (filter_subset _ _) (fun _ hx => mem_uTarget hx) hr hR

def quad52OK (n : ℕ) : Bool :=
  let i := n / 16777216
  let j := n / 65536 % 256
  let k := n / 256 % 256
  let l := n % 256
  (i == 52 || j == 52 || k == 52 || l == 52) ||
  (([i, j, k, l].any fun r => subOv.contains r || disOv.contains r) &&
    decide (vol (col5 i) (col5 j) (col5 k) (col5 l) (col5 52) ≠ 0))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma quads52_all : Balance.table.all (fun a => quad52OK a.1) = true := by decide +kernel

lemma quad52_verified {i j k l : ℕ} (hi : i < 175) (hj : j < 175) (hk : k < 175) (hl : l < 175)
    (valid : 0 < (Balance.ticket i j k l).1)
    (n52 : i ≠ 52 ∧ j ≠ 52 ∧ k ≠ 52 ∧ l ≠ 52) :
    (∃ r ∈ ({i, j, k, l} : Finset ℕ), r ∈ subOv ∨ r ∈ disOv) ∧
    vol (col5 i) (col5 j) (col5 k) (col5 l) (col5 52) ≠ 0 := by
  let n := ((i * 256 + j) * 256 + k) * 256 + l
  have vis : ∃ a ∈ Balance.table, a.1 = n := by
    by_contra! bad
    have h : Balance.table.lookup n = none := List.lookup_eq_none_iff.mpr
      fun a ha => bne_iff_ne.mpr (bad a ha).symm
    change 0 < ((Balance.table.lookup n).getD (0, [])).1 at valid
    rw [h] at valid
    exact Nat.lt_irrefl 0 valid
  obtain ⟨a, ha, eq⟩ := vis
  have ok := List.all_eq_true.mp quads52_all a ha
  rw [eq] at ok
  have hi' : n / 16777216 = i := by unfold n; omega
  have hj' : n / 65536 % 256 = j := by unfold n; omega
  have hk' : n / 256 % 256 = k := by unfold n; omega
  have hl' : n % 256 = l := by unfold n; omega
  unfold quad52OK at ok
  rw [hi', hj', hk', hl'] at ok
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  rcases ok with (((rfl | rfl) | rfl) | rfl) | ⟨hOv, hVol⟩
  · exact (n52.1 rfl).elim
  · exact (n52.2.1 rfl).elim
  · exact (n52.2.2.1 rfl).elim
  · exact (n52.2.2.2 rfl).elim
  refine ⟨?_, hVol⟩
  obtain ⟨r, hr, hhit⟩ := List.any_eq_true.mp hOv
  rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at hhit
  refine ⟨r, ?_, hhit⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [mem_insert, mem_singleton]
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem works_52 : Works 52 {81, 116} := by
  intro w v hw hv ag hU
  by_contra ns
  have hn : LiftFrame.Distinct (w - v) := fun h => ns (fun x hx => sub_eq_zero.mp (h x hx))
  have hw3 : 3 ≤ (Extra.live w).card := by
    rw [Extra.live, filter_true_of_mem hw, JRSeven.D, card_range]
    decide
  have h : LiftFrame.Data 52 (w + v) (w - v) :=
    LiftFrame.measurements (by decide) (fun x hx => (hw x hx).le) (fun x hx => (hv x hx).le) hw3 ag
  by_cases small : (moving 52 (w - v)).card ≤ 3
  · rw [LiftFrame.erase_eq] at small
    obtain ⟨he, _⟩ := PrefixRank.winner PrefixRank.certified (LiftFrame.original h)
      (LiftFrame.nonempty hn) small
    exact (by decide : (52 : ℕ) ≠ 85) he
  have fam := LiftFrame.representative h hn (LiftFrame.untied h hn)
  have sub : moving 52 (w - v) ⊆ range PrefixRank.N := by
    rw [LiftFrame.erase_eq]
    exact (erase_subset ..).trans (filter_subset ..)
  have graph (i) (hi : i ∈ moving 52 (w - v)) (j) (hj : j ∈ moving 52 (w - v)) (lt : i < j) :
      LiftGraph.adjacent i j = true := by
    obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp (fam.hits i hi j hj)
    exact decide_eq_true ⟨lt, fun eq => lt.ne (fam.sep hi hj eq), PrefixRank.by_common hx hy⟩
  have size : 4 ≤ (moving 52 (w - v)).card := by omega
  obtain ⟨i, j, k, l, ij, jk, kl, shape, res⟩ := LiftGraph.four_rows sub graph size
  unfold LiftGraph.cert at res
  rcases Bool.or_eq_true_iff.mp res with ok | bad
  · have hvalid : 0 < (Balance.ticket i j k l).1 :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2 :
        Balance.valid (Balance.ticket i j k l) {i, j, k, l}).1
    have h52out : 52 ∉ moving 52 (w - v) := fun a => (mv a).2.1 rfl
    have hl : l < 175 := by
      obtain ⟨hi', _, ne, _⟩ := mv (show l ∈ moving 52 (w - v) by rw [shape]; simp)
      have : l < 176 := mem_range.mp hi'
      omega
    have n52 : i ≠ 52 ∧ j ≠ 52 ∧ k ≠ 52 ∧ l ≠ 52 := by
      rw [shape] at h52out
      simp only [mem_insert, mem_singleton, not_or] at h52out
      exact ⟨Ne.symm h52out.1, Ne.symm h52out.2.1, Ne.symm h52out.2.2.1, Ne.symm h52out.2.2.2⟩
    obtain ⟨⟨r, hrQ, hrOv⟩, hVol⟩ :=
      quad52_verified (by omega) (by omega) (by omega) hl hvalid n52
    have hPosM : Pos (w + v) := fun x hx => add_pos (hw x hx) (hv x hx)
    have hnoHalf : ¬ Half (w + v) (cutOf {81, 116}) :=
      no_half_uTarget hPosM hrOv (h.halves r (shape ▸ hrQ))
    have hlin0 : lin (cutOf {81, 116}) (w - v) = 0 := by
      rw [read_eq_lin_sq, read_eq_lin_sq] at hU
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hU with same | opp
      · rw [lin_sub]; linarith
      · exfalso
        apply hnoHalf
        have hs : lin (cutOf {81, 116}) (w + v) = 0 := by rw [lin_add]; linarith
        have hsubU : cutOf {81, 116} ⊆ D := filter_subset _ _
        rw [lin_eq hsubU] at hs
        unfold Half; linarith
    have nz : val (w - v) i ≠ 0 :=
      (mem_filter.mp (show i ∈ moving 52 (w - v) by rw [shape]; simp)).2
    have h52I : (52 : ℕ) ∈ Extra.I := by decide
    apply nz
    refine (independent hVol (x := val (w - v) i) (y := val (w - v) j) (z := val (w - v) k)
      (t := val (w - v) l) (u := val (w - v) 52) ?_).1
    intro p
    have eq : ∑ a ∈ insert 52 (moving 52 (w - v)), (col5 a p : ℝ) * val (w - v) a = 0 := by
      refine Eq.trans (sum_subset (insert_subset h52I (bounded 52 (w - v))) ?_)
        (orthogonal5 hlin0 p)
      intro a ha off
      have z : val (w - v) a = 0 := by
        by_contra z
        have ne : a ≠ 52 := fun r => off (mem_insert.mpr (.inl r))
        exact off (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨ne, ha⟩, z⟩))
      rw [z, mul_zero]
    rw [sum_insert h52out, shape, sum_insert (by simp; omega), sum_insert (by simp; omega),
      sum_insert (by simp; omega), sum_singleton] at eq
    linear_combination eq
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp bad
    exact (LiftFrame.exclude h size ij jk kl shape (by rw [shape]; exact of_decide_eq_true a) b).elim

-- =========================================================================
-- Part 2: 5-set midpoint + nullspace refutation for all other (e, V)
-- =========================================================================

lemma null_lin {J : Finset ℕ} (small : J.card < D.card) :
    ∃ d : ℕ → ℝ, (∃ z ∈ D, d z ≠ 0) ∧ ∀ i ∈ J, lin (R i) d = 0 := by
  let extend (w : D → ℝ) (x : ℕ) : ℝ := if h : x ∈ D then w ⟨x, h⟩ else 0
  let T : (D → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun w i := lin (R i) (extend w)
      map_add' := by
        intro u v
        funext i
        simp only [Pi.add_apply]
        unfold lin
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x hx => ?_
        simp only [extend, hx, dite_true, Pi.add_apply]
        split <;> ring
      map_smul' := by
        intro c u
        funext i
        unfold lin
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        refine sum_congr rfl fun x hx => ?_
        simp only [extend, hx, dite_true, Pi.smul_apply, smul_eq_mul]
        split <;> ring }
  have ne : ¬ Function.Injective T := by
    intro inj
    have card := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at card
    exact small.not_ge card
  unfold Function.Injective at ne
  push Not at ne
  obtain ⟨u, v, h, n⟩ := ne
  refine ⟨extend (u - v), ?_, ?_⟩
  · by_contra! zero
    apply n
    funext x
    exact sub_eq_zero.mp (by simpa [extend, x.property] using zero x x.property)
  · have t : T (u - v) = 0 := by rw [map_sub, h, sub_self]
    intro i hi
    exact congrFun t ⟨i, hi⟩

lemma midpoint5 {x : ℕ} {S : Fin 5 → Finset ℕ}
    (hx : x ∈ D) (inD : ∀ a, S a ⊆ D) (hub : ∀ a, x ∈ S a)
    (priv : ∀ a, ∃ y ∈ S a, ∀ b, b ≠ a → y ∉ S b)
    (d : ℕ → ℝ) :
    ∃ m : ℕ → ℝ, (∀ z ∈ D, |d z| < m z) ∧
      ∀ a, (∑ z ∈ D, m z) = 2 * ∑ z ∈ S a, m z := by
  choose! y hy uniq using priv
  let b := fun z => |d z| + 1
  let B := ∑ z ∈ D, b z
  let c := fun a => 2 * B - ∑ z ∈ S a, b z
  have pos (a : Fin 5) : B ≤ c a := by
    have le : (∑ z ∈ S a, b z) ≤ B :=
      sum_le_sum_of_subset_of_nonneg (inD a) (fun z _ _ => by unfold b; positivity)
    unfold c
    linarith
  have nn : 0 ≤ B := sum_nonneg fun _ _ => by unfold b; positivity
  let a := fun z => b z + ∑ k : Fin 5, if y k = z then c k else 0
  have mass (U : Finset ℕ) : (∑ z ∈ U, a z) =
      (∑ z ∈ U, b z) + ∑ k : Fin 5, if y k ∈ U then c k else 0 := by
    unfold a
    rw [sum_add_distrib, sum_comm]
    simp
  have eq (k : Fin 5) : (∑ z ∈ S k, a z) = 2 * B := by
    rw [mass, sum_eq_single_of_mem k (mem_univ k), ite_eq_left (hy k)]
    · unfold c; ring
    · intro j _ ne
      exact ite_eq_right (uniq j k ne.symm)
  let s := (∑ z ∈ D, a z) - 4 * B
  have ns : 0 ≤ s := by
    have ub : (∑ _ : Fin 5, B) ≤ ∑ k : Fin 5, if y k ∈ D then c k else 0 :=
      sum_le_sum fun k _ => by rw [ite_eq_left (inD k (hy k))]; exact pos k
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ub
    norm_num at ub
    unfold s
    rw [mass]
    change 0 ≤ B + _ - 4 * B
    linarith
  refine ⟨fun z => a z + if x = z then s else 0, ?_, ?_⟩
  · intro z _
    have hs : 0 ≤ ∑ k : Fin 5, if y k = z then c k else 0 :=
      sum_nonneg fun k _ => by split; exact nn.trans (pos k); exact le_rfl
    have add : 0 ≤ if x = z then s else 0 := by split; exact ns; exact le_rfl
    simp only [a, b]
    linarith only [hs, add]
  intro k
  have each (U : Finset ℕ) (hu : x ∈ U) :
      (∑ z ∈ U, (a z + if x = z then s else 0)) = (∑ z ∈ U, a z) + s := by
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hu]
  rw [each D hx, each _ (hub k), eq k]
  unfold s
  ring

lemma star_refute {e : ℕ} {V : Finset ℕ} {r0 r1 r2 r3 : ℕ} {U' : Finset ℕ}
    (he : e < 175) (hr0 : r0 < r1) (hr1 : r1 < r2) (hr2 : r2 < r3) (hr3 : r3 < 175)
    (he0 : e ≠ r0) (he1 : e ≠ r1) (he2 : e ≠ r2) (he3 : e ≠ r3)
    (hU' : U' = cutOf V ∨ U' = D \ cutOf V)
    {x : ℕ} (hx : x ∈ D)
    (hx0 : x ∈ R r0) (hx1 : x ∈ R r1) (hx2 : x ∈ R r2) (hx3 : x ∈ R r3) (hx4 : x ∈ U')
    (hp0 : ∃ y ∈ R r0, y ∉ R r1 ∧ y ∉ R r2 ∧ y ∉ R r3 ∧ y ∉ U')
    (hp1 : ∃ y ∈ R r1, y ∉ R r0 ∧ y ∉ R r2 ∧ y ∉ R r3 ∧ y ∉ U')
    (hp2 : ∃ y ∈ R r2, y ∉ R r0 ∧ y ∉ R r1 ∧ y ∉ R r3 ∧ y ∉ U')
    (hp3 : ∃ y ∈ R r3, y ∉ R r0 ∧ y ∉ R r1 ∧ y ∉ R r2 ∧ y ∉ U')
    (hp4 : ∃ y ∈ U', y ∉ R r0 ∧ y ∉ R r1 ∧ y ∉ R r2 ∧ y ∉ R r3) :
    ¬ Works e V := by
  intro hw
  let Q5 : Finset ℕ := {e, r0, r1, r2, r3}
  have hQsub : Q5 ⊆ range 175 := by
    intro a ha
    simp only [Q5, mem_insert, mem_singleton] at ha
    rw [mem_range]
    omega
  have hQcard : Q5.card = 5 := by
    simp only [Q5]
    rw [card_insert_of_notMem (by simp; omega),
      card_insert_of_notMem (by simp; omega),
      card_insert_of_notMem (by simp; omega),
      card_insert_of_notMem (by simp; omega),
      card_singleton]
  let J := range 175 \ Q5
  have hJsmall : J.card < D.card := by
    rw [card_sdiff_of_subset hQsub, card_range, hQcard, JRSeven.D, card_range]
    omega
  obtain ⟨d, ⟨z0, hz0, hdz0⟩, hd0⟩ := null_lin hJsmall
  let S : Fin 5 → Finset ℕ := ![R r0, R r1, R r2, R r3, U']
  have hUsub : U' ⊆ D := by
    rcases hU' with rfl | rfl
    · exact filter_subset _ _
    · exact sdiff_subset
  have hinD : ∀ a : Fin 5, S a ⊆ D := by
    intro a; fin_cases a <;> simp [S, Extra.inside, hUsub]
  have hhub : ∀ a : Fin 5, x ∈ S a := by
    intro a; fin_cases a <;> simpa [S]
  have hpriv : ∀ a : Fin 5, ∃ y ∈ S a, ∀ b, b ≠ a → y ∉ S b := by
    intro a; fin_cases a
    · obtain ⟨y, h0, h1, h2, h3, h4⟩ := hp0
      exact ⟨y, h0, fun b hb => by fin_cases b <;> simp_all [S]⟩
    · obtain ⟨y, h1, h0, h2, h3, h4⟩ := hp1
      exact ⟨y, h1, fun b hb => by fin_cases b <;> simp_all [S]⟩
    · obtain ⟨y, h2, h0, h1, h3, h4⟩ := hp2
      exact ⟨y, h2, fun b hb => by fin_cases b <;> simp_all [S]⟩
    · obtain ⟨y, h3, h0, h1, h2, h4⟩ := hp3
      exact ⟨y, h3, fun b hb => by fin_cases b <;> simp_all [S]⟩
    · obtain ⟨y, h4, h0, h1, h2, h3⟩ := hp4
      exact ⟨y, h4, fun b hb => by fin_cases b <;> simp_all [S]⟩
  obtain ⟨m, hdom, hhalf⟩ := midpoint5 hx hinD hhub hpriv d
  have hlinM (a : Fin 5) : lin (S a) m = 0 := by
    rw [lin_eq (hinD a)]
    linarith [hhalf a]
  let w := m + d
  let v := m - d
  have hpw : Pos w := fun z hz => by
    obtain ⟨h1, _⟩ := abs_lt.mp (hdom z hz)
    change 0 < m z + d z; linarith
  have hpv : Pos v := fun z hz => by
    obtain ⟨_, h2⟩ := abs_lt.mp (hdom z hz)
    change 0 < m z - d z; linarith
  have hag : LiftFrame.Agree e w v := by
    intro i hi hne
    rw [read_eq_lin_sq, read_eq_lin_sq]
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    by_cases hQ : i ∈ Q5
    · simp only [Q5, mem_insert, mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · right; have hm0 : lin (R i) m = 0 := by simpa [S] using hlinM 0
        rw [lin_add, lin_sub]; linarith
      · right; have hm1 : lin (R i) m = 0 := by simpa [S] using hlinM 1
        rw [lin_add, lin_sub]; linarith
      · right; have hm2 : lin (R i) m = 0 := by simpa [S] using hlinM 2
        rw [lin_add, lin_sub]; linarith
      · right; have hm3 : lin (R i) m = 0 := by simpa [S] using hlinM 3
        rw [lin_add, lin_sub]; linarith
    · left
      have hJ : i ∈ J := mem_sdiff.mpr ⟨hi, hQ⟩
      rw [lin_add, lin_sub]
      linarith [hd0 i hJ]
  have hUeq : read (cutOf V) w = read (cutOf V) v := by
    rw [read_eq_lin_sq, read_eq_lin_sq]
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    right
    have hmU : lin (cutOf V) m = 0 := by
      have hm4 : lin U' m = 0 := by simpa [S] using hlinM 4
      rcases hU' with rfl | rfl
      · exact hm4
      · have hsubV : cutOf V ⊆ D := filter_subset _ _
        rw [lin_sdiff hsubV] at hm4; linarith
    rw [lin_add, lin_sub]; linarith
  have hsame := hw w v hpw hpv hag hUeq z0 hz0
  change m z0 + d z0 = m z0 - d z0 at hsame
  exact hdz0 (by linarith)

-- =========================================================================
-- Part 3: 14-star bitmask engine covering all 14,365 masks in Nc04
-- =========================================================================

def full171 : ℕ := 2 ^ 171 - 1
def full175 : ℕ := 2 ^ 175 - 1

def toQMask (xs : List ℕ) : ℕ :=
  xs.foldr (fun x m => m ||| 2 ^ (qbit x)) 0

lemma toQMask_and_ne_zero {xs : List ℕ} {u : ℕ} (h : toQMask xs &&& u ≠ 0) :
    ∃ x ∈ xs, u.testBit (qbit x) = true := by
  induction xs with
  | nil => simp [toQMask] at h
  | cons a l ih =>
    change ((toQMask l ||| 2 ^ qbit a) &&& u) ≠ 0 at h
    by_cases ha : u.testBit (qbit a) = true
    · exact ⟨a, List.mem_cons_self, ha⟩
    have hl : toQMask l &&& u ≠ 0 := by
      intro hz
      apply h
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.zero_testBit]
      have hzk := congrArg (fun n => n.testBit k) hz
      rw [Nat.testBit_and, Nat.zero_testBit] at hzk
      by_cases hk : qbit a = k
      · subst hk
        have hfa : u.testBit (qbit a) = false := Bool.eq_false_iff.mpr ha
        simp [hfa]
      · simp only [hk, decide_false, Bool.or_false]
        exact hzk
    obtain ⟨x, hx, hu⟩ := ih hl
    exact ⟨x, List.mem_cons_of_mem _ hx, hu⟩

structure Star where
  r0 : ℕ
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  comm : ℕ
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  comp : ℕ

def Star.rowMask (st : Star) : ℕ :=
  2 ^ st.r0 ||| 2 ^ st.r1 ||| 2 ^ st.r2 ||| 2 ^ st.r3

def dList : List ℕ := List.range 171

def Star.valid (st : Star) : Bool :=
  decide (st.r0 < st.r1 ∧ st.r1 < st.r2 ∧ st.r2 < st.r3 ∧ st.r3 < 175) &&
  (st.comm == toQMask (dList.filter fun x =>
    (rb st.r0).testBit x && (rb st.r1).testBit x && (rb st.r2).testBit x && (rb st.r3).testBit x)) &&
  (st.p0 == toQMask (dList.filter fun x =>
    (rb st.r0).testBit x && !(rb st.r1).testBit x && !(rb st.r2).testBit x && !(rb st.r3).testBit x)) &&
  (st.p1 == toQMask (dList.filter fun x =>
    !(rb st.r0).testBit x && (rb st.r1).testBit x && !(rb st.r2).testBit x && !(rb st.r3).testBit x)) &&
  (st.p2 == toQMask (dList.filter fun x =>
    !(rb st.r0).testBit x && !(rb st.r1).testBit x && (rb st.r2).testBit x && !(rb st.r3).testBit x)) &&
  (st.p3 == toQMask (dList.filter fun x =>
    !(rb st.r0).testBit x && !(rb st.r1).testBit x && !(rb st.r2).testBit x && (rb st.r3).testBit x)) &&
  (st.comp == toQMask (dList.filter fun x =>
    !(rb st.r0).testBit x && !(rb st.r1).testBit x && !(rb st.r2).testBit x && !(rb st.r3).testBit x))

def killsDir (u nu : ℕ) (st : Star) : Bool :=
  (st.comm &&& u != 0) &&
  (st.p0 &&& nu != 0) &&
  (st.p1 &&& nu != 0) &&
  (st.p2 &&& nu != 0) &&
  (st.p3 &&& nu != 0) &&
  (st.comp &&& u != 0)

def kills (u : ℕ) (st : Star) : Bool :=
  let nu := full171 ^^^ u
  killsDir u nu st || killsDir nu u st

def stars : List Star := [
  ⟨7, 15, 23, 33, 45671926166590716193865151022383844364247891968, 93536104833074298582110708204091702222650383302656, 91355351367600904229282285972437751621144809472, 1496579103874558894160456434290180332025144039243920, 681229347839769384863201118393676595200, 1402903117267840562770314002206732079003598916841327⟩,
  ⟨0, 5, 13, 31, 365375409332725729550921208179070754913983135744, 1707125256342158069217365540809084307012820712554496, 47681490962158105982233344407265733072060906733825, 4181391058009050166171454466779852925042688, 21788705306906340988639205332115408289792, 1237983226325971476494570192978052120900030039064318⟩,
  ⟨8, 9, 10, 28, 20282409603651670423947251286016, 198764267278503872382214827700407890665955104194560, 3037183090163353218627218923735030790504229380608, 1466140192332197330927157861598498180235570184336, 87282427115220715878355586806248546238464, 2789887762605407325754675469305871449835637640191343⟩,
  ⟨12, 24, 25, 35, 174224571863520493293247799005065324265472, 748289106009476963720262996975807571185856484999168, 385847850236921285813883768684340307265363676495912, 5868842512408236260175194465136505506991037218884, 93536104789177789361184258561255927523227847360512, 1759613449531480329462119820587456235310311598979987⟩,
  ⟨6, 14, 19, 52, 5708990770823839524233143877797980545530986496, 911977021781596376697312790940304112666248629715200, 2090694883132067181395176218399928234299392, 716415525549656580141881878591370196370325600, 21267647932868138976282258033210294272, 2081171848223217278856652914405012213176329496931999⟩,
  ⟨3, 5, 11, 30, 730750818665451459101842416358141509827966271488, 8769099051477186264962583867666391868478555431430, 548063158235822256166616093638857974268236398849, 12131605409269617999709861234540086024684568576, 348789426093961925049958972617562416742400, 2936327255876522462792438053008642915856309301402872⟩,
  ⟨2, 4, 10, 29, 1461501637330902918203684832716283019655932542976, 567062657939380108663762629906914959480316193931276, 748471528807045771263160048942760825069028356653059, 4638555001294443167513445007353110284046696448, 707787323195552004003819183458077879828480, 1676155025607143775997300656271728443657235134938976⟩,
  ⟨4, 17, 19, 75, 1361129467683753853853498429727072845824, 749933027655419736441359279457874309044200152236179, 22864192908787426467797747494117480603292270592, 6422617339435756099920708153013841107414417504, 1427247692705959881058285969449495136382746624, 2243191608751371573157334026885853358884668119449356⟩,
  ⟨6, 22, 78, 112, 1073741824, 888598760326935750496654474258443790736366541734144, 1449548528291994217576821165168679846686499328, 187072209578355573530071658587684226515959365500928, 42535295865117307932926329528606785536, 1894098906208736003564914806758278591638630058941695⟩,
  ⟨10, 22, 23, 75, 1427247692705959881058285969449495136382746624, 1464712944639491401490139991754763095418460962816, 23384049891926607633759422204638639539728892305920, 1496623348553032778916771717035318754663811904765952, 1361129467683753853853498434125119356928, 1471681814615036463101560446031412519026991648922991⟩,
  ⟨0, 6, 12, 28, 87112285931760246646623899502532662132736, 1684106605477802956881906818446794163435916853510144, 140309921926401170444607592052157165555367242891520, 267783166955531736612898472023468456389116928, 20282409603651670423947251286016, 397065693468318925675846795640393760572450933832447⟩,
  ⟨2, 3, 8, 31, 10633823966279326983230456482242756608, 375605943449021192555113637494089430076595055362056, 3653843299030320744343345964510972595530528465410, 11692057700137665697516213746864900395859445874688, 365375409332725729550921208179070754913983135744, 2408919917246699381244829680082105463133440598531569⟩,
  ⟨1, 14, 16, 29, 696898287454081973172991196020261297061888, 1967181203847735942576079688883241362103986808717320, 5766136430416168585848863785228764280843685888, 11692013120473147036418116452408106539867322712064, 1461501637330902918203684832716283019655932542976, 1012814505416821968423116325204252188985712085772279⟩,
  ⟨4, 16, 24, 52, 309485009821345068724781056, 749933030444376674181363424289287199525987699130515, 363105833687308061170640203824763269960173568, 374155837312477366683841915175700896176768161415208, 5708990770823839524233143877797980545530986496, 1857368400301562133474793447351990695715117656962884⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
lemma stars_valid : stars.all Star.valid = true := by decide +kernel

lemma killsDir_sound {e : ℕ} {V : Finset ℕ} {u nu : ℕ} {U' : Finset ℕ} {st : Star}
    (he : e < 175) (hst : st.valid = true) (hU' : U' = cutOf V ∨ U' = D \ cutOf V)
    (hu : ∀ x ∈ D, x ∈ U' ↔ u.testBit (qbit x) = true)
    (hnu : ∀ x ∈ D, x ∉ U' ↔ nu.testBit (qbit x) = true)
    (hk : killsDir u nu st = true)
    (heout : st.rowMask.testBit e = false) :
    ¬ Works e V := by
  simp only [Star.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
  obtain ⟨⟨⟨⟨⟨⟨⟨hr0, hr1, hr2, hr3⟩, hcomm⟩, hp0⟩, hp1⟩, hp2⟩, hp3⟩, hcomp⟩ := hst
  simp only [killsDir, Bool.and_eq_true, bne_iff_ne] at hk
  obtain ⟨⟨⟨⟨⟨hkc, hk0⟩, hk1⟩, hk2⟩, hk3⟩, hkcomp⟩ := hk
  have hi0 : st.r0 ∈ Extra.I := mem_range.mpr (by omega)
  have hi1 : st.r1 ∈ Extra.I := mem_range.mpr (by omega)
  have hi2 : st.r2 ∈ Extra.I := mem_range.mpr (by omega)
  have hi3 : st.r3 ∈ Extra.I := mem_range.mpr (by omega)
  have hne : e ≠ st.r0 ∧ e ≠ st.r1 ∧ e ≠ st.r2 ∧ e ≠ st.r3 := by
    simp only [Star.rowMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at heout
    exact ⟨Ne.symm heout.1.1.1, Ne.symm heout.1.1.2, Ne.symm heout.1.2, Ne.symm heout.2⟩
  rw [hcomm] at hkc
  obtain ⟨x, hxF, hxu⟩ := toQMask_and_ne_zero hkc
  obtain ⟨hxL, hxB⟩ := List.mem_filter.mp hxF
  have hxD : x ∈ D := mem_range.mpr (List.mem_range.mp hxL)
  simp only [Bool.and_eq_true] at hxB
  obtain ⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩ := hxB
  have fromPriv {p : ℕ} {pred : ℕ → Bool} (hpeq : p = toQMask (dList.filter pred))
      (hpnz : p &&& nu ≠ 0) :
      ∃ y ∈ D, pred y = true ∧ y ∉ U' := by
    rw [hpeq] at hpnz
    obtain ⟨y, hyF, hyu⟩ := toQMask_and_ne_zero hpnz
    obtain ⟨hyL, hyB⟩ := List.mem_filter.mp hyF
    have hyD : y ∈ D := mem_range.mpr (List.mem_range.mp hyL)
    exact ⟨y, hyD, hyB, (hnu y hyD).mpr hyu⟩
  obtain ⟨y0, _, hy0B, hy0U⟩ := fromPriv hp0 hk0
  obtain ⟨y1, _, hy1B, hy1U⟩ := fromPriv hp1 hk1
  obtain ⟨y2, _, hy2B, hy2U⟩ := fromPriv hp2 hk2
  obtain ⟨y3, _, hy3B, hy3U⟩ := fromPriv hp3 hk3
  rw [hcomp] at hkcomp
  obtain ⟨y4, hy4F, hy4u⟩ := toQMask_and_ne_zero hkcomp
  obtain ⟨hy4L, hy4B⟩ := List.mem_filter.mp hy4F
  have hy4D : y4 ∈ D := mem_range.mpr (List.mem_range.mp hy4L)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy0B hy1B hy2B hy3B hy4B
  have notR {r y : ℕ} (hrI : r ∈ Extra.I) (h : (rb r).testBit y = false) : y ∉ R r := by
    intro hm
    have ht := (Extra.bit hrI y).mpr hm
    simp [h] at ht
  exact star_refute he hr0 hr1 hr2 hr3 hne.1 hne.2.1 hne.2.2.1 hne.2.2.2 hU' hxD
    ((Extra.bit hi0 x).mp hx0) ((Extra.bit hi1 x).mp hx1)
    ((Extra.bit hi2 x).mp hx2) ((Extra.bit hi3 x).mp hx3) ((hu x hxD).mpr hxu)
    ⟨y0, (Extra.bit hi0 y0).mp hy0B.1.1.1, notR hi1 hy0B.1.1.2, notR hi2 hy0B.1.2, notR hi3 hy0B.2, hy0U⟩
    ⟨y1, (Extra.bit hi1 y1).mp hy1B.1.1.2, notR hi0 hy1B.1.1.1, notR hi2 hy1B.1.2, notR hi3 hy1B.2, hy1U⟩
    ⟨y2, (Extra.bit hi2 y2).mp hy2B.1.2, notR hi0 hy2B.1.1.1, notR hi1 hy2B.1.1.2, notR hi3 hy2B.2, hy2U⟩
    ⟨y3, (Extra.bit hi3 y3).mp hy3B.2, notR hi0 hy3B.1.1.1, notR hi1 hy3B.1.1.2, notR hi2 hy3B.1.2, hy3U⟩
    ⟨y4, (hu y4 hy4D).mpr hy4u, notR hi0 hy4B.1.1.1, notR hi1 hy4B.1.1.2, notR hi2 hy4B.1.2, notR hi3 hy4B.2⟩

lemma kills_sound {e : ℕ} {V : Finset ℕ} {u : ℕ} {st : Star}
    (he : e < 175) (hst : st.valid = true)
    (hu : ∀ x ∈ D, x ∈ cutOf V ↔ u.testBit (qbit x) = true)
    (hk : kills u st = true)
    (heout : st.rowMask.testBit e = false) :
    ¬ Works e V := by
  have hnu (x : ℕ) (hx : x ∈ D) :
      x ∉ cutOf V ↔ (full171 ^^^ u).testBit (qbit x) = true := by
    rw [full171, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      decide_eq_true (qbit_lt hx), Bool.true_xor, Bool.not_eq_true',
      hu x hx, Bool.not_eq_true]
  have hnu' (x : ℕ) (hx : x ∈ D) :
      x ∈ D \ cutOf V ↔ (full171 ^^^ u).testBit (qbit x) = true := by
    rw [mem_sdiff, and_iff_right hx]
    exact hnu x hx
  have hnu'' (x : ℕ) (hx : x ∈ D) :
      x ∉ D \ cutOf V ↔ u.testBit (qbit x) = true := by
    rw [mem_sdiff, not_and, not_not]
    exact ⟨fun h => (hu x hx).mp (h hx), fun h _ => (hu x hx).mpr h⟩
  rcases Bool.or_eq_true_iff.mp hk with h1 | h2
  · exact killsDir_sound he hst (.inl rfl) hu hnu h1 heout
  · exact killsDir_sound he hst (.inr rfl) hnu' hnu'' h2 heout

def remLoop (u : ℕ) : List Star → ℕ → ℕ
  | [], acc => acc
  | st :: rest, acc =>
    if acc == 0 then 0
    else remLoop u rest (if kills u st then acc &&& st.rowMask else acc)

def remAfter (u : ℕ) : ℕ := remLoop u stars full175

lemma remLoop_sound {u e : ℕ} :
    ∀ (l : List Star) (acc : ℕ),
      (remLoop u l acc).testBit e = false →
      acc.testBit e = false ∨ ∃ st ∈ l, kills u st = true ∧ st.rowMask.testBit e = false
  | [], acc, h => .inl h
  | st :: rest, acc, h => by
    unfold remLoop at h
    by_cases h0 : acc == 0
    · simp only [h0, ite_true] at h
      left
      rw [beq_iff_eq.mp h0, Nat.zero_testBit]
    · simp only [h0] at h
      rcases remLoop_sound rest _ h with h1 | ⟨st', hst', hk, he⟩
      · by_cases hks : kills u st = true
        · simp only [hks, ite_true, Nat.testBit_and, Bool.and_eq_false_iff] at h1
          rcases h1 with hacc | hst
          · exact .inl hacc
          · exact .inr ⟨st, List.mem_cons_self, hks, hst⟩
        · simp only [hks] at h1
          exact .inl h1
      · exact .inr ⟨st', List.mem_cons_of_mem _ hst', hk, he⟩

lemma remAfter_sound {e : ℕ} {V : Finset ℕ} {u : ℕ}
    (he : e < 175)
    (hu : ∀ x ∈ D, x ∈ cutOf V ↔ u.testBit (qbit x) = true)
    (hbit : (remAfter u).testBit e = false) :
    ¬ Works e V := by
  rcases remLoop_sound stars full175 hbit with hinit | ⟨st, hst, hk, heout⟩
  · exfalso
    have ht : full175.testBit e = true := by
      rw [full175, Nat.testBit_two_pow_sub_one, decide_eq_true he]
    simp [ht] at hinit
  · exact kills_sound he (List.all_eq_true.mp stars_valid st hst) hu hk heout

def checkRow (k : ℕ) : Bool :=
  match cols169.drop k with
  | [] => true
  | (j1, c1) :: rest =>
    (remAfter c1 == 0) &&
    rest.all fun p =>
      remAfter (c1 ^^^ p.2) == (if j1 == 81 && p.1 == 116 then 2 ^ 52 else 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma chunk0 : ∀ d : Fin 22, checkRow (0 + d.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma chunk1 : ∀ d : Fin 22, checkRow (22 + d.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma chunk2 : ∀ d : Fin 22, checkRow (44 + d.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma chunk3 : ∀ d : Fin 22, checkRow (66 + d.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma chunk4 : ∀ d : Fin 22, checkRow (88 + d.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma chunk5 : ∀ d : Fin 22, checkRow (110 + d.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma chunk6 : ∀ d : Fin 22, checkRow (132 + d.val) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma chunk7 : ∀ d : Fin 15, checkRow (154 + d.val) = true := by decide +kernel

lemma checkRow_all {k : ℕ} (hk : k < 169) : checkRow k = true := by
  by_cases h0 : k < 22
  · simpa using chunk0 ⟨k, h0⟩
  by_cases h1 : k < 44
  · have h := chunk1 ⟨k - 22, by omega⟩; rwa [show 22 + (k - 22) = k by omega] at h
  by_cases h2 : k < 66
  · have h := chunk2 ⟨k - 44, by omega⟩; rwa [show 44 + (k - 44) = k by omega] at h
  by_cases h3 : k < 88
  · have h := chunk3 ⟨k - 66, by omega⟩; rwa [show 66 + (k - 66) = k by omega] at h
  by_cases h4 : k < 110
  · have h := chunk4 ⟨k - 88, by omega⟩; rwa [show 88 + (k - 88) = k by omega] at h
  by_cases h5 : k < 132
  · have h := chunk5 ⟨k - 110, by omega⟩; rwa [show 110 + (k - 110) = k by omega] at h
  by_cases h6 : k < 154
  · have h := chunk6 ⟨k - 132, by omega⟩; rwa [show 132 + (k - 132) = k by omega] at h
  have h := chunk7 ⟨k - 154, by omega⟩; rwa [show 154 + (k - 154) = k by omega] at h

lemma checkRow_extract {j1 : ℕ} (h1 : j1 < 169) :
    remAfter (cols169[j1]'(cols169_len ▸ h1)).2 = 0 ∧
    ∀ {j2 : ℕ} (h2 : j2 < 169), j1 < j2 →
      remAfter ((cols169[j1]'(cols169_len ▸ h1)).2 ^^^ (cols169[j2]'(cols169_len ▸ h2)).2) =
        if j1 = 81 ∧ j2 = 116 then 2 ^ 52 else 0 := by
  have h := checkRow_all h1
  have hdrop : cols169.drop j1 =
      (cols169[j1]'(cols169_len ▸ h1)) :: cols169.drop (j1 + 1) :=
    List.drop_eq_getElem_cons (cols169_len ▸ h1)
  unfold checkRow at h
  rw [hdrop] at h
  obtain ⟨hsingle, hrest⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨beq_iff_eq.mp hsingle, ?_⟩
  intro j2 h2 hlt
  have hmem : cols169[j2]'(cols169_len ▸ h2) ∈ cols169.drop (j1 + 1) := by
    have hidx : j2 - (j1 + 1) < (cols169.drop (j1 + 1)).length := by
      rw [List.length_drop, cols169_len]; omega
    have hget : (cols169.drop (j1 + 1))[j2 - (j1 + 1)] = cols169[j2]'(cols169_len ▸ h2) := by
      rw [List.getElem_drop]
      congr 1; omega
    rw [← hget]
    exact List.getElem_mem hidx
  have hp := beq_iff_eq.mp (List.all_eq_true.mp hrest _ hmem)
  simp only [List.get_eq_getElem, cols169_fst h1, cols169_fst h2] at hp
  by_cases ht : j1 = 81 ∧ j2 = 116
  · rcases ht with ⟨rfl, rfl⟩
    simpa using hp
  · have hbf : (j1 == 81 && j2 == 116) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      tauto
    rw [hbf] at hp
    simpa [ht] using hp

theorem only_52_81_116 {e : ℕ} {V : Finset ℕ}
    (he : e < 175) (hVsub : V ⊆ range 169) (hVlo : 1 ≤ V.card) (hVhi : V.card ≤ 2)
    (hne : (e, V) ≠ (52, {81, 116})) :
    ¬ Works e V := by
  by_cases h1 : V.card = 1
  · obtain ⟨j, rfl⟩ := card_eq_one.mp h1
    have hj : j < 169 := mem_range.mp (hVsub (mem_singleton_self j))
    have hrem := (checkRow_extract hj).1
    refine remAfter_sound he (fun x hx => mem_cutOf_single hj hx) ?_
    rw [hrem, Nat.zero_testBit]
  · have h2 : V.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    obtain ⟨j1, j2, hlt, heqV⟩ : ∃ j1 j2, j1 < j2 ∧ ({a, b} : Finset ℕ) = {j1, j2} := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, rfl⟩
      · exact ⟨b, a, h, pair_comm a b⟩
    rw [heqV] at hVsub hne ⊢
    have hj1 : j1 < 169 := mem_range.mp (hVsub (by simp))
    have hj2 : j2 < 169 := mem_range.mp (hVsub (by simp))
    have hrem := (checkRow_extract hj1).2 hj2 hlt
    refine remAfter_sound he (fun x hx => mem_cutOf_pair hj1 hj2 hlt.ne hx) ?_
    rw [hrem]
    by_cases ht : j1 = 81 ∧ j2 = 116
    · rcases ht with ⟨rfl, rfl⟩
      have he52 : e ≠ 52 := fun h => hne (by simp [h])
      simp only [and_self, ite_true, Nat.testBit_two_pow, decide_eq_false_iff_not]
      exact Ne.symm he52
    · simp [ht]

end Nc04Proof

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Nc04 : (open scoped Classical in
let D := Finset.range 171
let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let b := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  row i
let I := Finset.range 175
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let permute : ℕ := 3686971445213100271328382669024180343273744491036150715614693374862655643492191974580678704944878495034267280746136930036367726046600311789135058517613437531434234860173294905845731306606956055350396168186365259328947616933318904785604771080516863276897326862553254472786160015538408324811893588973574889695362994677185442671128672033919763708735999146578278328525479192003023703692341715670664021852562303988656563749423938439297537026680045557731316849895032208510199286809770522707164819579473092104106649722920152153568526277838049754558747400345635690759681604642375726352881664192174052949933801157017155766715056825252556719178175568640544622252968702021995141035636665897455397286268787952401137660811670373123324097930250485510710830475443304323985086089334341905
let f := fun x : ℕ => (permute / 2^(15*x)) % 32768
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let same := fun w v : ℕ → ℝ => ∀ i ∈ D, w i = v i
let agree := fun (e : ℕ) (w v : ℕ → ℝ) => ∀ i ∈ I.erase e, sq D (b i) w = sq D (b i) v
let pos := fun w : ℕ → ℝ => ∀ i ∈ D, 0 < w i
let works := fun (e : ℕ) (V : Finset ℕ) =>
  let U := D.filter fun x => f x ∈ cut V
  ∀ w v : ℕ → ℝ, pos w → pos v → agree e w v →
    sq D U w = sq D U v → same w v
let masks := (Finset.range 169).powerset.filter fun V => 1 ≤ V.card ∧ V.card ≤ 2
((I ×ˢ masks).filter fun p => works p.1 p.2) = {(52,{81,116})}) := by
  classical
  intro D tape row b I rows nonres bit Q cut permute f sq same agree pos works masks
  have hb (i : ℕ) (hi : i ∈ I) : b i = Extra.R i := by
    have h : i < 175 := Finset.mem_range.mp hi
    rw [← PrefixRank.match_row hi, PrefixRank.patched, ite_eq_right h.ne]
    rfl
  have qEq : Q = J12.QQ := by
    ext q
    simp only [Q, rows, J12.QQ, Finset.mem_filter]
  have bitEq : bit = J12.bit := by
    funext q j
    unfold bit nonres J12.bit
    exact congrArg (fun d : Decidable (¬ ∃ x : ℕ, x < q ∧ (x * x) % q = (Nat.nth Nat.Prime j) % q) =>
      @ite ℕ _ d 1 0) (Subsingleton.elim _ _)
  have cutEq : cut = J12.C := by
    funext V
    ext q
    simp only [cut, J12.C, Finset.mem_filter, qEq, bitEq]
  have agree_iff (e : ℕ) (w v : ℕ → ℝ) : agree e w v ↔ LiftFrame.Agree e w v := by
    constructor
    · intro a i hi ne
      rw [← hb i hi]
      exact a i (Finset.mem_erase.mpr ⟨ne, hi⟩)
    · intro a i hi
      obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
      rw [hb i hi]
      exact a i hi ne
  have works_iff (e : ℕ) (V : Finset ℕ) : works e V ↔ Nc04Proof.Works e V := by
    dsimp only [works, Nc04Proof.Works, Nc04Proof.cutOf]
    rw [cutEq]
    constructor
    · intro h w v hw hv ag hU
      exact h w v hw hv ((agree_iff e w v).mpr ag) hU
    · intro h w v hw hv ag hU
      exact h w v hw hv ((agree_iff e w v).mp ag) hU
  ext ⟨e, V⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_powerset,
    Finset.mem_range, works_iff, masks, I]
  constructor
  · rintro ⟨⟨he, ⟨hVsub, hVlo, hVhi⟩⟩, hw⟩
    by_contra hne
    exact Nc04Proof.only_52_81_116 he hVsub hVlo hVhi hne hw
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨by decide, ?_, by decide, by decide⟩, Nc04Proof.works_52⟩
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> decide
