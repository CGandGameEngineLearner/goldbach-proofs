import Conjectures.TriangleLogSaving.Nc05.Packed
/- SPDX-License-Identifier: Apache-2.0
Part of the NC05 proof; see Conjectures/TriangleLogSaving/Nc05.lean for provenance. -/
namespace NC05Cert
open Finset
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def adj (j i : ℕ) : ℤ := ((((packed.getD j 0) >>> (16 * i)) % 65536 : ℕ) : ℤ) - 32768
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def totals : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -6, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -64, 140, 668, 16, -16, -384, -44, -200, 704, 200, 200, -140, 140, 140, 200, -200, -200, 140, -140, -112, -140, -16, 16, 16, 116, 136, 112, -1688, 580, -760, -136, 308, 388, 632, 16, 664, -16, -668, -632, 1216, 80, 256, 40, 250, -250, -250, -94, 94, 94, 94, -94, 94, -94, 250, -22, 22, 22, -250, -380, -250, 250, 380, 250, -250, 250, 250, 380, -358, -44, -94, -1252, 220, -324, 782, 36, -242, 68, -210, -92, 94, -82, 158, 14, -2, -292, -44, 148, -34, 116, 118, -92, -418, 418, 418, 148, -148, -148, -148, 148, 148, 106, -106, -106, 106, -106, 106, 418, -418, -418, -646, 106, -106, -106, -106, -418, 106, 58, -58, 396, 290, -266, -138, 170, 0, 0, 424, 6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def total (j : ℕ) := totals.getD j 0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def scales : List ℤ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 312, 156, 156, 104, 104, 52, 156, 156, 312, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 104, 104, 104, 52, 104, 156, 312, 156, 156, 104, 156, 156, 312, 156, 156, 104, 156, 312, 312, 156, 312, 312, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 52, 52, 52, 156, 104, 156, 156, 104, 156, 156, 156, 156, 104, 52, 312, 156, 312, 104, 104, 156, 8, 156, 24, 52, 104, 156, 52, 156, 4, 52, 312, 312, 104, 156, 312, 156, 312, 156, 156, 156, 104, 104, 104, 104, 104, 104, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 156, 52, 52, 104, 156, 156, 52, 156]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def factor (j : ℕ) := scales.getD j 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
def certCol (j x : ℕ) : Prop :=
  total j - 2 * (∑ i ∈ points x, adj j i) = if x = j then factor j else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
instance (j x : ℕ) : Decidable (certCol j x) := by unfold certCol; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 200000000 in
lemma sums : ∀ j : Fin 175, (∑ i ∈ I, adj j i) = total j := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma factors : ∀ j : Fin 171, factor j ≠ 0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked0 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (0 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked1 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (35 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked2 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (70 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked3 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (105 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked4 : ∀ z : Fin 35, ∀ x : Fin 171, certCol (140 + z.val) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma checked {i : ℕ} (hi : i < 175) : ∀ x : Fin 171, certCol i x := by
  by_cases h0 : i < 35
  · have h : ∀ x : Fin 171, certCol (0 + (i - 0)) x := checked0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 70
  · have h : ∀ x : Fin 171, certCol (35 + (i - 35)) x := checked1 ⟨i - 35, by omega⟩
    rwa [show 35 + (i - 35) = i by omega] at h
  by_cases h2 : i < 105
  · have h : ∀ x : Fin 171, certCol (70 + (i - 70)) x := checked2 ⟨i - 70, by omega⟩
    rwa [show 70 + (i - 70) = i by omega] at h
  by_cases h3 : i < 140
  · have h : ∀ x : Fin 171, certCol (105 + (i - 105)) x := checked3 ⟨i - 105, by omega⟩
    rwa [show 105 + (i - 105) = i by omega] at h
  have h : ∀ x : Fin 171, certCol (140 + (i - 140)) x := checked4 ⟨i - 140, by omega⟩
  rwa [show 140 + (i - 140) = i by omega] at h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 250000000 in
lemma column {j x : ℕ} (hj : j ∈ I) (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2*(∑ i ∈ traceCol x, adj j i) =
    if x = j then factor j else 0 := by
  have hs : (∑ i ∈ I, adj j i) = total j := sums ⟨_,mem_range.mp hj⟩
  rw [hs,point_eq hx]
  exact checked (mem_range.mp hj) ⟨_,mem_range.mp hx⟩

end NC05Cert

-- Inverse
namespace NC05Cert
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
noncomputable def score (w : ℕ → ℝ) (i : ℕ) :=
  (∑ x ∈ D, w x) - 2 * ∑ x ∈ D.filter (fun x => x ∈ r i), w x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma expansion (d : ℕ → ℝ) {j : ℕ} (hj : j ∈ I) :
    (∑ i ∈ I, (adj j i : ℝ) * score d i) =
      ∑ x ∈ D, if j = x then (factor j : ℝ) * d x else 0 := by
  have he (i : ℕ) :
      (adj j i : ℝ) * score d i =
        ∑ x ∈ D, ((adj j i : ℝ) - 2 * if x ∈ r i then (adj j i : ℝ) else 0) * d x := by
    rw [score,sum_filter]
    simp only [sub_mul,mul_assoc,ite_mul,zero_mul,sum_sub_distrib,← mul_sum]
    rw [mul_sub, mul_left_comm _ 2]
    simp only [mul_sum,mul_ite,mul_zero]
  simp_rw [he]
  rw [sum_comm]
  have hx (x) (h : x ∈ D) : (∑ i ∈ I, ((adj j i : ℝ) -
      2 * if x ∈ r i then (adj j i : ℝ) else 0) * d x) =
      if j = x then (factor j:ℝ)*d x else 0 := by
    have hc : (∑ i ∈ I, (adj j i : ℝ)) - 2*(∑ i ∈ traceCol x,(adj j i : ℝ)) =
        if x = j then (factor j:ℝ) else 0 := by exact_mod_cast column hj h
    rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter]
    unfold traceCol at hc
    simp only [hc,ite_mul,zero_mul,eq_comm (a:=x)]
  exact sum_congr rfl hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma from_zero (d : ℕ → ℝ) (h : ∀ i ∈ I, score d i = 0) : ∀ x ∈ D, d x = 0 := by
  intro x hx
  have hx' : x < 171 := mem_range.mp hx
  have eq := expansion d (j:=x) (mem_range.mpr (by omega))
  rw [sum_eq_zero (fun i hi => by rw [h i hi,mul_zero]),sum_ite_eq,ite_eq_left hx] at eq
  have nz : factor x ≠ 0 := factors ⟨x,hx'⟩
  have hn : (factor x : ℝ) ≠ 0 := by exact_mod_cast nz
  exact (mul_eq_zero.mp eq.symm).resolve_left hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
def vec (i : ℕ) (l : Fin 4) := adj (171 + l.val) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma annihilate (d : ℕ → ℝ) (l : Fin 4) :
    ∑ i ∈ I, (vec i l : ℝ) * score d i = 0 := by
  unfold vec
  rw [expansion d (mem_range.mpr (by omega))]
  refine sum_eq_zero fun x hx => ?_
  have : x < 171 := mem_range.mp hx
  rw [ite_eq_right (by omega)]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma cover : ∀ i : Fin 175, ∃ l : Fin 4, vec i l ≠ 0 := by decide +kernel
end NC05Cert

-- Rank
namespace NC05Cert
open Finset
set_option maxHeartbeats 4000000 in
lemma lin_score (d : ℕ → ℝ) (i : ℕ) :
    (∑ x ∈ D, if x ∈ r i then -d x else d x) = score d i := by
  rw [score, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring
set_option maxHeartbeats 4000000 in
lemma erase_rank : ∀ E ∈ I.image r, ∀ d : ℕ → ℝ,
    (∀ U ∈ (I.image r).erase E, (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) →
    ∀ x ∈ D, d x = 0 := by
  intro E hE d h
  obtain ⟨e,he,rfl⟩ := mem_image.mp hE
  have vanish (i) (hi : i ∈ I) (ne : i ≠ e) : score d i = 0 := by
    rw [← lin_score]
    exact h (r i) (mem_erase.mpr ⟨fun eq => ne (distinct hi he eq),mem_image_of_mem r hi⟩)
  obtain ⟨l,hl⟩ := cover ⟨e,mem_range.mp he⟩
  have nz : (vec e l : ℝ) ≠ 0 := by
    have hn : vec e l ≠ 0 := hl
    exact_mod_cast hn
  have eq := annihilate d l
  rw [sum_eq_single_of_mem e he (fun i hi ne => by rw [vanish i hi ne,mul_zero])] at eq
  apply from_zero d
  intro i hi
  by_cases ne : i = e
  · subst i
    exact (mul_eq_zero.mp eq).resolve_left nz
  exact vanish i hi ne
end NC05Cert

-- Passes
namespace NC05Cert
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch10 : ∀ z : Fin 20, rowOK (10+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch30 : ∀ z : Fin 20, rowOK (30+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch50 : ∀ z : Fin 20, rowOK (50+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch70 : ∀ z : Fin 20, rowOK (70+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch90 : ∀ z : Fin 20, rowOK (90+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch110 : ∀ z : Fin 20, rowOK (110+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch130 : ∀ z : Fin 20, rowOK (130+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch150 : ∀ z : Fin 20, rowOK (150+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch170 : ∀ z : Fin 1, rowOK (170+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma passes : ∀ x < 171, rowOK x = true := by
  intro x hx
  by_cases h : x < 10
  · exact sample ⟨x,h⟩
  by_cases h10 : x < 30
  · have t := batch10 ⟨x-10, by omega⟩
    change rowOK (10 + (x-10)) = true at t
    rwa [show 10 + (x-10) = x by omega] at t
  by_cases h30 : x < 50
  · have t := batch30 ⟨x-30, by omega⟩
    change rowOK (30 + (x-30)) = true at t
    rwa [show 30 + (x-30) = x by omega] at t
  by_cases h50 : x < 70
  · have t := batch50 ⟨x-50, by omega⟩
    change rowOK (50 + (x-50)) = true at t
    rwa [show 50 + (x-50) = x by omega] at t
  by_cases h70 : x < 90
  · have t := batch70 ⟨x-70, by omega⟩
    change rowOK (70 + (x-70)) = true at t
    rwa [show 70 + (x-70) = x by omega] at t
  by_cases h90 : x < 110
  · have t := batch90 ⟨x-90, by omega⟩
    change rowOK (90 + (x-90)) = true at t
    rwa [show 90 + (x-90) = x by omega] at t
  by_cases h110 : x < 130
  · have t := batch110 ⟨x-110, by omega⟩
    change rowOK (110 + (x-110)) = true at t
    rwa [show 110 + (x-110) = x by omega] at t
  by_cases h130 : x < 150
  · have t := batch130 ⟨x-130, by omega⟩
    change rowOK (130 + (x-130)) = true at t
    rwa [show 130 + (x-130) = x by omega] at t
  by_cases h150 : x < 170
  · have t := batch150 ⟨x-150, by omega⟩
    change rowOK (150 + (x-150)) = true at t
    rwa [show 150 + (x-150) = x by omega] at t
  by_cases h170 : x < 190
  · have t := batch170 ⟨x-170, by omega⟩
    change rowOK (170 + (x-170)) = true at t
    rwa [show 170 + (x-170) = x by omega] at t
  omega
end NC05Cert
