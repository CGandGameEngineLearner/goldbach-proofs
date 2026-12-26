import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Conjectures.TriangleLogSaving.Pa05.OV.Expand

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for the 181-row OV01 design. The first 171 signed measurements
already give a square map, so no auxiliary columns are needed. -/

namespace XFour
open Finset

namespace Completion

abbrev Space := Fin 171 → ℝ

noncomputable def coord (v : Space) (i : ℕ) : ℝ :=
  if h : i < 171 then v ⟨i,h⟩ else 0

lemma sc_add (v w : Space) (u : Finset ℕ) :
    sc (coord (v+w)) u = sc (coord v) u + sc (coord w) u := by
  unfold sc
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < 171 := mem_range.mp hi
  by_cases h : i ∈ u <;> simp [h, coord, hi', add_comm]

lemma sc_smul (a : ℝ) (v : Space) (u : Finset ℕ) :
    sc (coord (a • v)) u = a * sc (coord v) u := by
  unfold sc
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < 171 := mem_range.mp hi
  by_cases h : i ∈ u <;> simp [h, coord, hi']

noncomputable def square : Space →ₗ[ℝ] Space where
  toFun v i := sc (coord v) (r i.val)
  map_add' v w := by
    funext i
    exact sc_add v w _
  map_smul' a v := by
    funext i
    exact sc_smul a v _

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
lemma pivots : ∀ i ∈ I \ D, ∀ j ∈ I, adj j i ≠ 0 ↔ j = i := by
  decide +kernel

lemma off_diag {i j : ℕ} (hi : i ∈ I) (hid : i ∉ D) (hj : j ∈ I) (hne : j ≠ i) :
    adj j i = 0 := by
  by_contra h
  exact hne ((pivots i (mem_sdiff.mpr ⟨hi,hid⟩) j hj).mp h)

lemma onto : Function.Surjective square := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have he (i : ℕ) (hi : i ∈ D) : sc (coord v) (r i) = 0 :=
    congrFun hv ⟨i,mem_range.mp hi⟩
  funext x
  have hx : x.val ∈ D := mem_range.mpr x.isLt
  have xi : x.val ∈ I := mem_range.mpr (lt_trans x.isLt (by decide : 171 < 181))
  have ha := expand_sum adj ptsOK mat (coord v) x.val xi
  have hz : (∑ i ∈ I, (adj x.val i : ℝ) * sc (coord v) (r i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    by_cases hid : i ∈ D
    · rw [he i hid,mul_zero]
    · have hne : x.val ≠ i := fun h => hid (h ▸ hx)
      rw [off_diag hi hid xi hne, Int.cast_zero,zero_mul]
  rw [ite_eq_left hx,hz] at ha
  have hc := (mul_eq_zero.mp ha.symm).resolve_left (by norm_num [denominator])
  simpa only [coord, dite_eq_left x.isLt, Pi.zero_apply] using hc

end Completion

open Completion in
lemma realize (s : ℕ → ℝ)
    (hs : ∀ j ∈ I, j ∉ D → (∑ i ∈ I, (adj j i : ℝ) * s i) = 0) :
    ∃ d : ℕ → ℝ, ∀ i ∈ I, sc d (r i) = s i := by
  obtain ⟨v,hv⟩ := onto (fun i => s i.val)
  have he (i : ℕ) (hi : i ∈ D) : sc (coord v) (r i) = s i :=
    congrFun hv ⟨i,mem_range.mp hi⟩
  refine ⟨coord v, fun j hj => ?_⟩
  by_cases hjd : j ∈ D
  · exact he j hjd
  have ha := expand_sum adj ptsOK mat (coord v) j hj
  rw [ite_eq_right hjd] at ha
  have hz : (∑ i ∈ I, (adj j i : ℝ) * (sc (coord v) (r i) - s i)) = 0 := by
    simp only [mul_sub,sum_sub_distrib,ha,hs j hj hjd,sub_self]
  rw [sum_eq_single_of_mem j hj] at hz
  · have hc : (adj j j : ℝ) ≠ 0 := by
      exact_mod_cast (pivots j (mem_sdiff.mpr ⟨hj,hjd⟩) j hj).mpr rfl
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)
  · intro i hi hne
    by_cases hid : i ∈ D
    · rw [he i hid,sub_self,mul_zero]
    · rw [off_diag hi hid hj (Ne.symm hne),Int.cast_zero,zero_mul]

end XFour

