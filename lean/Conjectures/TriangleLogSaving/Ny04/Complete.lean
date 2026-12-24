import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Conjectures.TriangleLogSaving.Ny04.Expand

namespace XFour
open Finset

/- Complete the signed incidence matrix with the eight unit columns used
   in Inv. The last eight rows of adj separate these extra coordinates. -/
namespace Completion

abbrev Space := Fin 179 → ℝ

noncomputable def coord (v : Space) (i : ℕ) : ℝ :=
  if h : i < 179 then v ⟨i,h⟩ else 0

noncomputable def full (v : Space) (i : ℕ) : ℝ :=
  sc (coord v) (r i) +
    (if i = 117 then v 171 else 0) +
    (if i = 129 then v 172 else 0) +
    (if i = 136 then v 173 else 0) +
    (if i = 153 then v 174 else 0) +
    (if i = 158 then v 175 else 0) +
    (if i = 176 then v 176 else 0) +
    (if i = 177 then v 177 else 0) +
    (if i = 178 then v 178 else 0)

lemma sc_add (v w : Space) (u : Finset ℕ) :
    sc (coord (v+w)) u = sc (coord v) u + sc (coord w) u := by
  unfold sc
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < 179 := lt_trans (mem_range.mp hi) (by decide : 171 < 179)
  by_cases h : i ∈ u <;> simp [h, coord, hi', add_comm]

lemma sc_smul (a : ℝ) (v : Space) (u : Finset ℕ) :
    sc (coord (a • v)) u = a * sc (coord v) u := by
  unfold sc
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < 179 := lt_trans (mem_range.mp hi) (by decide : 171 < 179)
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
    (adj 171 117 = -2 ∧ adj 171 129 = 0 ∧ adj 171 136 = 0 ∧ adj 171 153 = 0 ∧ adj 171 158 = 0 ∧ adj 171 176 = 0 ∧ adj 171 177 = 0 ∧ adj 171 178 = 0) ∧
    (adj 172 117 = 0 ∧ adj 172 129 = -22 ∧ adj 172 136 = 0 ∧ adj 172 153 = 0 ∧ adj 172 158 = 0 ∧ adj 172 176 = 0 ∧ adj 172 177 = 0 ∧ adj 172 178 = 0) ∧
    (adj 173 117 = 0 ∧ adj 173 129 = 0 ∧ adj 173 136 = -22 ∧ adj 173 153 = 0 ∧ adj 173 158 = 0 ∧ adj 173 176 = 0 ∧ adj 173 177 = 0 ∧ adj 173 178 = 0) ∧
    (adj 174 117 = 0 ∧ adj 174 129 = 0 ∧ adj 174 136 = 0 ∧ adj 174 153 = -11 ∧ adj 174 158 = 0 ∧ adj 174 176 = 0 ∧ adj 174 177 = 0 ∧ adj 174 178 = 0) ∧
    (adj 175 117 = 0 ∧ adj 175 129 = 0 ∧ adj 175 136 = 0 ∧ adj 175 153 = 0 ∧ adj 175 158 = -2 ∧ adj 175 176 = 0 ∧ adj 175 177 = 0 ∧ adj 175 178 = 0) ∧
    (adj 176 117 = 0 ∧ adj 176 129 = 0 ∧ adj 176 136 = 0 ∧ adj 176 153 = 0 ∧ adj 176 158 = 0 ∧ adj 176 176 = -836 ∧ adj 176 177 = 0 ∧ adj 176 178 = 0) ∧
    (adj 177 117 = 0 ∧ adj 177 129 = 0 ∧ adj 177 136 = 0 ∧ adj 177 153 = 0 ∧ adj 177 158 = 0 ∧ adj 177 176 = 0 ∧ adj 177 177 = -32604 ∧ adj 177 178 = 0) ∧
    (adj 178 117 = 0 ∧ adj 178 129 = 0 ∧ adj 178 136 = 0 ∧ adj 178 153 = 0 ∧ adj 178 158 = 0 ∧ adj 178 176 = 0 ∧ adj 178 177 = 0 ∧ adj 178 178 = -16302) :=
  by decide +kernel

lemma evaluate (v : Space) (j : ℕ) (hj : j ∈ I) (hjd : j ∉ D) :
    (∑ i ∈ I, (adj j i : ℝ) * full v i) =
      (adj j 117 : ℝ) * v 171 +
      (adj j 129 : ℝ) * v 172 +
      (adj j 136 : ℝ) * v 173 +
      (adj j 153 : ℝ) * v 174 +
      (adj j 158 : ℝ) * v 175 +
      (adj j 176 : ℝ) * v 176 +
      (adj j 177 : ℝ) * v 177 +
      (adj j 178 : ℝ) * v 178 := by
  have hh := expand_sum adj ptsOK mat (coord v) j hj
  rw [ite_eq_right hjd] at hh
  simp only [full, mul_add, mul_ite, mul_zero, sum_add_distrib, hh, zero_add,
    sum_ite_eq', ite_eq_left (by decide : 117 ∈ I),
    ite_eq_left (by decide : 129 ∈ I),
    ite_eq_left (by decide : 136 ∈ I),
    ite_eq_left (by decide : 153 ∈ I),
    ite_eq_left (by decide : 158 ∈ I),
    ite_eq_left (by decide : 176 ∈ I),
    ite_eq_left (by decide : 177 ∈ I),
    ite_eq_left (by decide : 178 ∈ I)]

lemma tail_zero (v : Space)
    (h : ∀ j ∈ I, j ∉ D → (∑ i ∈ I, (adj j i : ℝ) * full v i) = 0) :
    v 171 = 0 ∧ v 172 = 0 ∧ v 173 = 0 ∧ v 174 = 0 ∧ v 175 = 0 ∧ v 176 = 0 ∧ v 177 = 0 ∧ v 178 = 0 := by
  have hl (j : ℕ) (hj : j ∈ I) (hjd : j ∉ D) :=
    (evaluate v j hj hjd).symm.trans (h j hj hjd)
  obtain ⟨⟨h00,h01,h02,h03,h04,h05,h06,h07⟩,⟨h10,h11,h12,h13,h14,h15,h16,h17⟩,⟨h20,h21,h22,h23,h24,h25,h26,h27⟩,⟨h30,h31,h32,h33,h34,h35,h36,h37⟩,⟨h40,h41,h42,h43,h44,h45,h46,h47⟩,⟨h50,h51,h52,h53,h54,h55,h56,h57⟩,⟨h60,h61,h62,h63,h64,h65,h66,h67⟩,⟨h70,h71,h72,h73,h74,h75,h76,h77⟩⟩ := pivots
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have hs := hl 171 (by decide) (by decide)
    norm_num [h00,h01,h02,h03,h04,h05,h06,h07] at hs
    exact hs
  · have hs := hl 172 (by decide) (by decide)
    norm_num [h10,h11,h12,h13,h14,h15,h16,h17] at hs
    exact hs
  · have hs := hl 173 (by decide) (by decide)
    norm_num [h20,h21,h22,h23,h24,h25,h26,h27] at hs
    exact hs
  · have hs := hl 174 (by decide) (by decide)
    norm_num [h30,h31,h32,h33,h34,h35,h36,h37] at hs
    exact hs
  · have hs := hl 175 (by decide) (by decide)
    norm_num [h40,h41,h42,h43,h44,h45,h46,h47] at hs
    exact hs
  · have hs := hl 176 (by decide) (by decide)
    norm_num [h50,h51,h52,h53,h54,h55,h56,h57] at hs
    exact hs
  · have hs := hl 177 (by decide) (by decide)
    norm_num [h60,h61,h62,h63,h64,h65,h66,h67] at hs
    exact hs
  · have hs := hl 178 (by decide) (by decide)
    norm_num [h70,h71,h72,h73,h74,h75,h76,h77] at hs
    exact hs

lemma reduce_full (v : Space)
    (h : v 171 = 0 ∧ v 172 = 0 ∧ v 173 = 0 ∧ v 174 = 0 ∧ v 175 = 0 ∧ v 176 = 0 ∧ v 177 = 0 ∧ v 178 = 0) (i : ℕ) :
    full v i = sc (coord v) (r i) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  simp only [full,h0,h1,h2,h3,h4,h5,h6,h7,ite_self,add_zero]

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
  · have hc : i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2.1
    · exact ht.2.2.2.1
    · exact ht.2.2.2.2.1
    · exact ht.2.2.2.2.2.1
    · exact ht.2.2.2.2.2.2.1
    · exact ht.2.2.2.2.2.2.2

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
