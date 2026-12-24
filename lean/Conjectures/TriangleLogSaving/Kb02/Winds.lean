import Conjectures.TriangleLogSaving.Kb02.Wind00
import Conjectures.TriangleLogSaving.Kb02.Wind01
import Conjectures.TriangleLogSaving.Kb02.Wind02
import Conjectures.TriangleLogSaving.Kb02.Wind03
import Conjectures.TriangleLogSaving.Kb02.Wind04
import Conjectures.TriangleLogSaving.Kb02.Wind05
import Conjectures.TriangleLogSaving.Kb02.Wind06
import Conjectures.TriangleLogSaving.Kb02.Wind07
import Conjectures.TriangleLogSaving.Kb02.Wind08
import Conjectures.TriangleLogSaving.Kb02.Wind09
import Conjectures.TriangleLogSaving.Kb02.Wind10
import Conjectures.TriangleLogSaving.Kb02.Wind11
import Conjectures.TriangleLogSaving.Kb02.Wind12
import Conjectures.TriangleLogSaving.Kb02.Wind13
import Conjectures.TriangleLogSaving.Kb02.Wind14
import Conjectures.TriangleLogSaving.Kb02.Wind15
import Conjectures.TriangleLogSaving.Kb02.Wind16
import Conjectures.TriangleLogSaving.Kb02.Wind17
import Conjectures.TriangleLogSaving.Kb02.Wind18
import Conjectures.TriangleLogSaving.Kb02.Wind19
import Conjectures.TriangleLogSaving.Kb02.Wind20
import Conjectures.TriangleLogSaving.Kb02.Wind21
import Conjectures.TriangleLogSaving.Kb02.Wind22
import Conjectures.TriangleLogSaving.Kb02.Wind23
import Conjectures.TriangleLogSaving.Kb02.Wind24
import Conjectures.TriangleLogSaving.Kb02.Wind25
import Conjectures.TriangleLogSaving.Kb02.Wind26
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma rootPass {i : ℕ} (hi : i < 176) : rootTest i = true := by
  by_cases h0 : i < 1
  · have h : rootTest (0 + (i - 0)) = true := rootPass00 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 2
  · have h : rootTest (1 + (i - 1)) = true := rootPass01 ⟨i - 1, by omega⟩
    rwa [show 1 + (i - 1) = i by omega] at h
  by_cases h2 : i < 3
  · have h : rootTest (2 + (i - 2)) = true := rootPass02 ⟨i - 2, by omega⟩
    rwa [show 2 + (i - 2) = i by omega] at h
  by_cases h3 : i < 4
  · have h : rootTest (3 + (i - 3)) = true := rootPass03 ⟨i - 3, by omega⟩
    rwa [show 3 + (i - 3) = i by omega] at h
  by_cases h4 : i < 5
  · have h : rootTest (4 + (i - 4)) = true := rootPass04 ⟨i - 4, by omega⟩
    rwa [show 4 + (i - 4) = i by omega] at h
  by_cases h5 : i < 6
  · have h : rootTest (5 + (i - 5)) = true := rootPass05 ⟨i - 5, by omega⟩
    rwa [show 5 + (i - 5) = i by omega] at h
  by_cases h6 : i < 7
  · have h : rootTest (6 + (i - 6)) = true := rootPass06 ⟨i - 6, by omega⟩
    rwa [show 6 + (i - 6) = i by omega] at h
  by_cases h7 : i < 8
  · have h : rootTest (7 + (i - 7)) = true := rootPass07 ⟨i - 7, by omega⟩
    rwa [show 7 + (i - 7) = i by omega] at h
  by_cases h8 : i < 10
  · have h : rootTest (8 + (i - 8)) = true := rootPass08 ⟨i - 8, by omega⟩
    rwa [show 8 + (i - 8) = i by omega] at h
  by_cases h9 : i < 13
  · have h : rootTest (10 + (i - 10)) = true := rootPass09 ⟨i - 10, by omega⟩
    rwa [show 10 + (i - 10) = i by omega] at h
  by_cases h10 : i < 17
  · have h : rootTest (13 + (i - 13)) = true := rootPass10 ⟨i - 13, by omega⟩
    rwa [show 13 + (i - 13) = i by omega] at h
  by_cases h11 : i < 31
  · have h : rootTest (17 + (i - 17)) = true := rootPass11 ⟨i - 17, by omega⟩
    rwa [show 17 + (i - 17) = i by omega] at h
  by_cases h12 : i < 52
  · have h : rootTest (31 + (i - 31)) = true := rootPass12 ⟨i - 31, by omega⟩
    rwa [show 31 + (i - 31) = i by omega] at h
  by_cases h13 : i < 66
  · have h : rootTest (52 + (i - 52)) = true := rootPass13 ⟨i - 52, by omega⟩
    rwa [show 52 + (i - 52) = i by omega] at h
  by_cases h14 : i < 84
  · have h : rootTest (66 + (i - 66)) = true := rootPass14 ⟨i - 66, by omega⟩
    rwa [show 66 + (i - 66) = i by omega] at h
  by_cases h15 : i < 88
  · have h : rootTest (84 + (i - 84)) = true := rootPass15 ⟨i - 84, by omega⟩
    rwa [show 84 + (i - 84) = i by omega] at h
  by_cases h16 : i < 93
  · have h : rootTest (88 + (i - 88)) = true := rootPass16 ⟨i - 88, by omega⟩
    rwa [show 88 + (i - 88) = i by omega] at h
  by_cases h17 : i < 105
  · have h : rootTest (93 + (i - 93)) = true := rootPass17 ⟨i - 93, by omega⟩
    rwa [show 93 + (i - 93) = i by omega] at h
  by_cases h18 : i < 116
  · have h : rootTest (105 + (i - 105)) = true := rootPass18 ⟨i - 105, by omega⟩
    rwa [show 105 + (i - 105) = i by omega] at h
  by_cases h19 : i < 121
  · have h : rootTest (116 + (i - 116)) = true := rootPass19 ⟨i - 116, by omega⟩
    rwa [show 116 + (i - 116) = i by omega] at h
  by_cases h20 : i < 133
  · have h : rootTest (121 + (i - 121)) = true := rootPass20 ⟨i - 121, by omega⟩
    rwa [show 121 + (i - 121) = i by omega] at h
  by_cases h21 : i < 142
  · have h : rootTest (133 + (i - 133)) = true := rootPass21 ⟨i - 133, by omega⟩
    rwa [show 133 + (i - 133) = i by omega] at h
  by_cases h22 : i < 145
  · have h : rootTest (142 + (i - 142)) = true := rootPass22 ⟨i - 142, by omega⟩
    rwa [show 142 + (i - 142) = i by omega] at h
  by_cases h23 : i < 149
  · have h : rootTest (145 + (i - 145)) = true := rootPass23 ⟨i - 145, by omega⟩
    rwa [show 145 + (i - 145) = i by omega] at h
  by_cases h24 : i < 160
  · have h : rootTest (149 + (i - 149)) = true := rootPass24 ⟨i - 149, by omega⟩
    rwa [show 149 + (i - 149) = i by omega] at h
  by_cases h25 : i < 171
  · have h : rootTest (160 + (i - 160)) = true := rootPass25 ⟨i - 160, by omega⟩
    rwa [show 160 + (i - 160) = i by omega] at h
  have h : rootTest (171 + (i - 171)) = true := rootPass26 ⟨i - 171, by omega⟩
  rwa [show 171 + (i - 171) = i by omega] at h
lemma nonsing {i j k r t : ℕ} {u v w : Bool} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (p : ¬ Disjoint (R i) (R j)) (q : ¬ Disjoint (R i) (R k)) (s : ¬ Disjoint (R j) (R k))
    (hu : u = true → 28 ≤ i ∧ label i < 28) (hv : v = true → 28 ≤ j ∧ label j < 28) (hw : w = true → 28 ≤ k ∧ label k < 28)
    (ht : fitsTail i j k t) (hr : r ∈ I) (ho : r ∉ bundle i u ∪ bundle j v ∪ bundle k w ∪ stub t) :
    vol (bv i u) (bv j v) (bv k w) (fourth t) (vec r) ≠ 0 := by
  have p1 := later_ok hi hj ij p
  have p2 := later_ok hi hk (ij.trans jk) q
  have p3 := later_ok hj hk jk s
  have h : tcheck i j k = true := by
    have ha := rootPass (mem_range.mp hi)
    unfold rootTest at ha
    have e := List.all_eq_true.mp (List.all_eq_true.mp ha j
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),p1⟩)) k
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk),p2⟩)
    simpa [p3] using e
  have e0 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u (choice hu)) v
    (choice hv)) w (choice hw)
  have e := List.all_eq_true.mp e0 t (in_fourths hi hj hk ij jk ht)
  simp only [lineOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  intro he
  have h0 := zero_bit hr e.1 he
  have t := congrArg (fun z : ℕ => z.testBit (pos r) = true) e.2
  simp only [Nat.testBit_or,Bool.or_eq_true,h0,seal_ok,token_ok,true_or] at t
  exact ho (by simpa only [mem_union] using (Iff.of_eq t).mp trivial)

end Extra
