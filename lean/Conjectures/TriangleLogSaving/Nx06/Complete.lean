import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Conjectures.TriangleLogSaving.Nx06.Expand

namespace XFour
open Finset

/- Complete the signed incidence matrix with the four unit columns used
   in Inv. The last four rows of adj separate these extra coordinates. -/
namespace Completion

abbrev Space := Fin 175 → ℝ

noncomputable def coord (v : Space) (i : ℕ) : ℝ :=
  if h : i < 175 then v ⟨i,h⟩ else 0

noncomputable def full (v : Space) (i : ℕ) : ℝ :=
  sc (coord v) (r i) +
    (if i = 155 then v 171 else 0) +
    (if i = 161 then v 172 else 0) +
    (if i = 164 then v 173 else 0) +
    (if i = 174 then v 174 else 0)

lemma sc_add (v w : Space) (u : Finset ℕ) :
    sc (coord (v+w)) u = sc (coord v) u + sc (coord w) u := by
  unfold sc
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < 175 := lt_trans (mem_range.mp hi) (by decide : 171 < 175)
  by_cases h : i ∈ u <;> simp [h, coord, hi', add_comm]

lemma sc_smul (a : ℝ) (v : Space) (u : Finset ℕ) :
    sc (coord (a • v)) u = a * sc (coord v) u := by
  unfold sc
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < 175 := lt_trans (mem_range.mp hi) (by decide : 171 < 175)
  by_cases h : i ∈ u <;> simp [h, coord, hi']

noncomputable def square : Space →ₗ[ℝ] Space where
  toFun v i := full v i.val
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, full, sc_add, ite_add_zero]
    abel
  map_smul' a v := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, full, sc_smul,
      mul_add, mul_ite, mul_zero]

set_option maxRecDepth 8192 in
lemma pivots :
    (adj 171 155 = -1 ∧ adj 171 161 = 0 ∧ adj 171 164 = 0 ∧ adj 171 174 = 0) ∧
    (adj 172 155 = 0 ∧ adj 172 161 = -22 ∧ adj 172 164 = 0 ∧ adj 172 174 = 0) ∧
    (adj 173 155 = 0 ∧ adj 173 161 = 0 ∧ adj 173 164 = -11 ∧ adj 173 174 = 0) ∧
    (adj 174 155 = 0 ∧ adj 174 161 = 0 ∧ adj 174 164 = 0 ∧ adj 174 174 = -4136) :=
  by decide +kernel

lemma evaluate (v : Space) (j : ℕ) (hj : j ∈ I) (hjd : j ∉ D) :
    (∑ i ∈ I, (adj j i : ℝ) * full v i) =
      (adj j 155 : ℝ) * v 171 + (adj j 161 : ℝ) * v 172 +
      (adj j 164 : ℝ) * v 173 + (adj j 174 : ℝ) * v 174 := by
  have hh := expand_sum adj ptsOK mat (coord v) j hj
  rw [ite_eq_right hjd] at hh
  simp only [full, mul_add, mul_ite, mul_zero, sum_add_distrib, hh, zero_add,
    sum_ite_eq', ite_eq_left (by decide : 155 ∈ I), ite_eq_left (by decide : 161 ∈ I),
    ite_eq_left (by decide : 164 ∈ I), ite_eq_left (by decide : 174 ∈ I)]

lemma tail_zero (v : Space)
    (h : ∀ j ∈ I, j ∉ D → (∑ i ∈ I, (adj j i : ℝ) * full v i) = 0) :
    v 171 = 0 ∧ v 172 = 0 ∧ v 173 = 0 ∧ v 174 = 0 := by
  have hl (j : ℕ) (hj : j ∈ I) (hjd : j ∉ D) :=
    (evaluate v j hj hjd).symm.trans (h j hj hjd)
  obtain ⟨⟨h00,h01,h02,h03⟩,⟨h10,h11,h12,h13⟩,⟨h20,h21,h22,h23⟩,⟨h30,h31,h32,h33⟩⟩ := pivots
  refine ⟨?_,?_,?_,?_⟩
  · have hs := hl 171 (by decide) (by decide)
    norm_num [h00,h01,h02,h03] at hs
    exact hs
  · have hs := hl 172 (by decide) (by decide)
    norm_num [h10,h11,h12,h13] at hs
    exact hs
  · have hs := hl 173 (by decide) (by decide)
    norm_num [h20,h21,h22,h23] at hs
    exact hs
  · have hs := hl 174 (by decide) (by decide)
    norm_num [h30,h31,h32,h33] at hs
    exact hs

lemma reduce_full (v : Space)
    (h : v 171 = 0 ∧ v 172 = 0 ∧ v 173 = 0 ∧ v 174 = 0) (i : ℕ) :
    full v i = sc (coord v) (r i) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  simp only [full,h0,h1,h2,h3,ite_self,add_zero]

lemma onto : Function.Surjective square := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have he (i : ℕ) (hi : i ∈ I) : full v i = 0 :=
    congrFun hv ⟨i,mem_range.mp hi⟩
  have ht := tail_zero v (fun j _ _ => sum_eq_zero (fun i hi => by rw [he i hi, mul_zero]))
  have hd := inject (coord v) (fun i hi => (reduce_full v ht i).symm.trans (he i hi))
  funext i
  by_cases hi : i.val < 171
  · have hz := hd i.val (mem_range.mpr hi)
    simpa only [coord, dite_eq_left i.isLt, Pi.zero_apply] using hz
  · have hc : i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2.1
    · exact ht.2.2.2

end Completion

open Completion in
lemma realize (s : ℕ → ℝ)
    (hs : ∀ j ∈ I, j ∉ D → (∑ i ∈ I, (adj j i : ℝ) * s i) = 0) :
    ∃ d : ℕ → ℝ, ∀ i ∈ I, sc d (r i) = s i := by
  obtain ⟨v,hv⟩ := onto (fun i => s i.val)
  have he (i : ℕ) (hi : i ∈ I) : full v i = s i := congrFun hv ⟨i,mem_range.mp hi⟩
  have ht := tail_zero v (fun j hj hjd =>
    (sum_congr rfl (fun i hi => congrArg (fun t : ℝ => (adj j i : ℝ) * t) (he i hi))).trans
      (hs j hj hjd))
  exact ⟨coord v, fun i hi => (reduce_full v ht i).symm.trans (he i hi)⟩

end XFour
