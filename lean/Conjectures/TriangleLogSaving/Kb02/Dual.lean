import Conjectures.TriangleLogSaving.Kb02.Lanes
import Conjectures.TriangleLogSaving.Kb02.Rank0
import Conjectures.TriangleLogSaving.Kb02.Rank1
import Conjectures.TriangleLogSaving.Kb02.Rank2
import Conjectures.TriangleLogSaving.Kb02.Rank3
import Conjectures.TriangleLogSaving.Kb02.Rank4
import Conjectures.TriangleLogSaving.Kb02.Rank5
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
lemma checked {i : ℕ} (hi : i < 176) : ∀ x : Fin 171, certCol i x := by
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

lemma column {j x : ℕ} (hj : j ∈ I) (hx : x ∈ D) :
    (∑ i ∈ I, adj j i) - 2*(∑ i ∈ traceCol x, adj j i) = entry j x := by
  have hs : (∑ i ∈ I, adj j i) = total j := sums ⟨_,mem_range.mp hj⟩
  rw [hs,point_eq hx,entry]

lemma expansion (d : ℕ → ℝ) {j : ℕ} (hj : j ∈ I) :
    (∑ i ∈ I, (adj j i : ℝ) * score d i) =
      ∑ x ∈ D, (entry j x : ℝ) * d x := by
  have he (i : ℕ) :
      (adj j i : ℝ) * score d i =
        ∑ x ∈ D, ((adj j i : ℝ) - 2 * if hit x i then (adj j i : ℝ) else 0) * d x := by
    rw [score,R,sum_filter]
    simp only [sub_mul,mul_assoc,ite_mul,zero_mul,sum_sub_distrib,← mul_sum]
    rw [mul_sub, mul_left_comm _ 2]
    simp only [mul_sum,mul_ite,mul_zero]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun x h => ?_
  have hc : (∑ i ∈ I, (adj j i : ℝ)) - 2*(∑ i ∈ traceCol x,(adj j i : ℝ)) =
      (entry j x:ℝ) := by exact_mod_cast column hj h
  rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter]
  unfold traceCol at hc
  rw [hc]

lemma from_zero (d : ℕ → ℝ) (h : ∀ i ∈ I, score d i = 0) : ∀ x ∈ D, d x = 0 := by
  let B : Matrix (Fin 171) (Fin 171) ℤ := Matrix.of fun i j => entry i j
  have one (i j : Fin 171) : B i j % 3 = if i = j then 1 else 0 := by
    have q := checked (i:=i.val) (by omega) j
    unfold certCol at q
    rw [ite_eq_left i.isLt] at q
    by_cases hj : i = j
    · subst j
      rw [ite_eq_left rfl] at q
      rw [ite_eq_left rfl]
      exact q
    have hne : i.val ≠ j.val := fun h => hj (Fin.ext h)
    rw [ite_eq_right hne] at q
    rw [ite_eq_right hj]
    exact q
  have zv (i : Fin 171) : ∑ j : Fin 171, (B i j : ℝ) * d j = 0 := by
    have eq := expansion d (j:=i.val) (mem_range.mpr (by omega))
    rw [sum_eq_zero (fun i hi => by rw [h i hi,mul_zero]),D,Finset.sum_range] at eq
    exact eq.symm
  have z := recover_matrix B one (fun j => d j) zv
  intro x hx
  exact congrFun z ⟨x,mem_range.mp hx⟩


lemma annihilate (d : ℕ → ℝ) (l : Fin 5) :
    ∑ i ∈ I, (vec i l : ℝ) * score d i = 0 := by
  unfold vec
  rw [expansion d (mem_range.mpr (by omega))]
  refine sum_eq_zero fun x hx => ?_
  have e : certCol (171 + l.val) x :=
    checked (i:=171 + l.val) (by omega) ⟨x,mem_range.mp hx⟩
  unfold certCol at e
  rw [ite_eq_right (by omega)] at e
  rw [e,Int.cast_zero,zero_mul]

end Extra
