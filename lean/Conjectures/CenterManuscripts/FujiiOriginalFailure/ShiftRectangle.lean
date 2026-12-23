import Conjectures.CenterManuscripts.FujiiOriginalFailure.ZeroSeries
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SimpleRectangleResidues

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Set Filter
open scoped Topology BigOperators
namespace Fujii


def shiftedIntegrand (a r u y : ℝ) (s : ℂ) : ℂ :=
  -logDeriv chi4.LFunction (s + u) * mellinSymbol a r s * Complex.exp (s * y)


def shiftedResidue (a r u y : ℝ) (ρ : StripZero) : ℂ :=
  -(zeroMultiplicity ρ : ℂ) * mellinSymbol a r (ρ.val-u) * Complex.exp ((ρ.val-u)*y)

private lemma expScale_analytic (y : ℝ) (s : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (z*y)) s :=
  ((Complex.differentiable_exp (𝕜 := ℂ)).analyticAt _).fun_comp (analyticAt_id.mul analyticAt_const)

lemma meromorphicAt_shiftedIntegrand {a : ℝ} (ha : 0 < a) (r u y : ℝ) {s : ℂ} (hs : 0 < s.re) :
    MeromorphicAt (shiftedIntegrand a r u y) s := by
  have hβ := analyticAt_beta (s + u)
  have hL : MeromorphicAt (logDeriv chi4.LFunction) (s + u) := hβ.deriv.meromorphicAt.div hβ.meromorphicAt
  have htrans : AnalyticAt ℂ (fun z : ℂ ↦ z + u) s := analyticAt_id.add analyticAt_const
  change MeromorphicAt (logDeriv chi4.LFunction) ((fun z : ℂ ↦ z + u) s) at hL
  exact ((hL.comp_analyticAt (g := fun z : ℂ ↦ z + u) (x := s) htrans).neg.mul ((analyticOnNhd_mellinSymbol ha r) s hs).meromorphicAt).mul
    (expScale_analytic y s).meromorphicAt

lemma analyticAt_shiftedIntegrand {a : ℝ} (ha : 0 < a) (r u y : ℝ) {s : ℂ} (hs : 0 < s.re)
    (hn : chi4.LFunction (s+u) ≠ 0) : AnalyticAt ℂ (shiftedIntegrand a r u y) s := by
  have hβ := analyticAt_beta (s + u)
  have hL : AnalyticAt ℂ (logDeriv chi4.LFunction) (s + u) := hβ.deriv.div hβ hn
  have htrans : AnalyticAt ℂ (fun z : ℂ ↦ z + u) s := analyticAt_id.add analyticAt_const
  change AnalyticAt ℂ (logDeriv chi4.LFunction) ((fun z : ℂ ↦ z + u) s) at hL
  exact (((hL.comp (f := fun z : ℂ ↦ z + u) (x := s) htrans).neg.mul ((analyticOnNhd_mellinSymbol ha r) s hs)).mul (expScale_analytic y s))

lemma residue_shiftedIntegrand {a : ℝ} (ha : 0 < a) (r u y : ℝ) (ρ : StripZero) (hu : u < ρ.val.re) :
    residue (shiftedIntegrand a r u y) (ρ.val-u) = shiftedResidue a r u y ρ :=
  residue_eq_of_tendsto (shifted_mellin_pole_coefficient ρ ha r u y hu)


theorem order_shiftedIntegrand_at_zero {a : ℝ} (ha : 0 < a) (r u y : ℝ) (ρ : StripZero)
    (hu : u < ρ.val.re) : meromorphicOrderAt (shiftedIntegrand a r u y) (ρ.val-u) = (-1 : ℤ) := by
  let p : ℂ := ρ.val - u
  let f := shiftedIntegrand a r u y
  have hp : 0 < p.re := by simpa [p] using sub_pos.mpr hu
  have hf : MeromorphicAt f p := meromorphicAt_shiftedIntegrand ha r u y hp
  have hsub : MeromorphicAt (fun z : ℂ ↦ z - p) p := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hc : shiftedResidue a r u y ρ ≠ 0 := by
    unfold shiftedResidue
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (zeroMultiplicity_pos ρ).ne'))
      (mellinSymbol_ne_zero a r _)) (Complex.exp_ne_zero _)
  have ho := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hsub.mul hf)).mp
    ⟨shiftedResidue a r u y ρ, hc, shifted_mellin_pole_coefficient ρ ha r u y hu⟩
  rw [meromorphicOrderAt_mul hsub hf, meromorphicOrderAt_id_sub_const] at ho
  change meromorphicOrderAt f p = _
  cases h : meromorphicOrderAt f p with
  | top => simp [h] at ho
  | coe n =>
    rw [h, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_eq_zero] at ho
    exact congrArg (fun i : ℤ ↦ (i : WithTop ℤ)) (by omega)

private lemma stripZero_of_shift {u : ℝ} {s : ℂ} (hu : 0 ≤ u) (hs : 0 < s.re)
    (hz : chi4.LFunction (s+u) = 0) : 0 < (s+u).re ∧ (s+u).re < 1 := by
  refine ⟨by simpa using add_pos_of_pos_of_nonneg hs hu, ?_⟩
  exact lt_of_not_ge fun h ↦ DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (Or.inl chi4_ne_one) h hz

private lemma rect_mem {b t T : ℝ} (hb : b ≤ 2) (ht : t ≤ T) {s : ℂ} :
    s ∈ Rectangle (vertical b t) (vertical 2 T) ↔ s.re ∈ Icc b 2 ∧ s.im ∈ Icc t T := by
  simp only [Rectangle, vertical_re, vertical_im, uIcc_of_le hb, uIcc_of_le ht, mem_reProdIm]

private def poleEmbedding (u : ℝ) : StripZero ↪ ℂ where
  toFun := fun ρ ↦ ρ.val-u
  inj' := fun _ _ h ↦ Subtype.ext (sub_left_inj.mp h)



theorem rectangle_shift_crossing (hRH : RH4) {a : ℝ} (ha : 0 < a) (r y : ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1/8) {t T : ℝ} (ht : t ≤ T)
    (hbottom : ∀ ρ : StripZero, ρ.val.im ≠ t) (htop : ∀ ρ : StripZero, ρ.val.im ≠ T) :
    RectangleIntegral' (shiftedIntegrand a r u y) (vertical (1/4) t) (vertical 2 T) =
      ∑ ρ ∈ stripZerosIn t T, shiftedResidue a r u y ρ := by
  classical
  let R := Rectangle (vertical (1/4) t) (vertical 2 T)
  let f := shiftedIntegrand a r u y
  let S := (stripZerosIn t T).map (poleEmbedding u)
  have hmem {s : ℂ} : s ∈ R ↔ s.re ∈ Icc (1/4) 2 ∧ s.im ∈ Icc t T := rect_mem (by norm_num) ht
  have hpos {s : ℂ} (hs : s ∈ R) : 0 < s.re := (show 0 < (1/4:ℝ) by norm_num).trans_le (hmem.mp hs).1.1
  have huρ (ρ : StripZero) : u < ρ.val.re := by rw [re_stripZero hRH]; linarith
  have hpole {s : ℂ} (hs : s ∈ R) (hn : meromorphicOrderAt f s < 0) : chi4.LFunction (s+u) = 0 := by
    by_contra hne
    exact hn.not_ge (analyticAt_shiftedIntegrand ha r u y (hpos hs) hne).meromorphicOrderAt_nonneg
  have hset : R ∩ {s | meromorphicOrderAt f s < 0} = (S : Set ℂ) := by
    ext s
    constructor
    · rintro ⟨hs, hn⟩
      have hz := hpole hs hn
      have hh := stripZero_of_shift hu (hpos hs) hz
      let ρ : StripZero := ⟨s+u, hh.1, hh.2, hz⟩
      exact Finset.mem_map.mpr ⟨ρ, mem_stripZerosIn.mpr (by simpa [ρ] using (hmem.mp hs).2), by change s + (u:ℂ) - u = s; abel⟩
    · intro hs
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp (show _ ∈ S from hs)
      have hreal := re_stripZero hRH ρ
      refine ⟨hmem.mpr ⟨?_, ?_⟩, ?_⟩
      · change 1/4 ≤ (ρ.val-(u:ℂ)).re ∧ (ρ.val-(u:ℂ)).re ≤ 2
        simp only [sub_re, ofReal_re, hreal]; constructor <;> linarith
      · change (ρ.val - (u:ℂ)).im ∈ Icc t T
        simpa using mem_stripZerosIn.mp hρ
      · change meromorphicOrderAt (shiftedIntegrand a r u y) (ρ.val-u) < 0
        rw [order_shiftedIntegrand_at_zero ha r u y ρ (huρ ρ)]
        exact WithTop.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0)
  have hsimple : HasSimplePolesOn f R := by
    intro s hs
    by_cases h : meromorphicOrderAt f s < 0
    · have hsS : s ∈ (S : Set ℂ) := by rw [← hset]; exact ⟨hs,h⟩
      obtain ⟨ρ, _, rfl⟩ := Finset.mem_map.mp hsS
      exact (order_shiftedIntegrand_at_zero ha r u y ρ (huρ ρ)).ge
    · exact (WithTop.coe_le_coe.mpr (by decide : (-1:ℤ) ≤ 0)).trans (le_of_not_gt h)
  have hborder : Disjoint (RectangleBorder (vertical (1/4) t) (vertical 2 T)) {s | meromorphicOrderAt f s < 0} := by
    apply Set.disjoint_left.mpr
    intro s hs hn
    have hs' : s ∈ R := rectangleBorder_subset_rectangle _ _ hs
    have hz := hpole hs' hn
    have hh := stripZero_of_shift hu (hpos hs') hz
    let ρ : StripZero := ⟨s+u, hh.1, hh.2, hz⟩
    have hreal : s.re + u = 1/2 := by simpa [ρ] using re_stripZero hRH ρ
    have hb : s.im ≠ t := by simpa [ρ] using hbottom ρ
    have hT : s.im ≠ T := by simpa [ρ] using htop ρ
    simp only [RectangleBorder, vertical_re, vertical_im, mem_union, mem_reProdIm, mem_singleton_iff] at hs
    rcases hs with (((h | h) | h) | h)
    · exact hb h.2
    · linarith [h.1]
    · exact hT h.2
    · linarith [h.1]
  have he := RectangleIntegral'_eq_sumResiduesIn (f := f) (z := vertical (1/4) t) (w := vertical 2 T)
    (by simp; norm_num) (by simpa) (fun s hs ↦ meromorphicAt_shiftedIntegrand ha r u y (hpos hs)) hborder
    (by change (R ∩ _).Finite; rw [hset]; exact S.finite_toSet) hsimple
  change RectangleIntegral' f _ _ = _
  rw [he]; change sumResiduesIn f (R ∩ _) = _
  rw [hset, sumResiduesIn, Finset.tsum_subtype', Finset.sum_map]
  apply Finset.sum_congr rfl
  exact fun ρ _ ↦ residue_shiftedIntegrand ha r u y ρ (huρ ρ)


theorem rectangle_shift_no_crossing (hRH : RH4) {a : ℝ} (ha : 0 < a) (r y : ℝ) {u : ℝ}
    (hu : 1/8 ≤ u) {t T : ℝ} (ht : t ≤ T) :
    RectangleIntegral' (shiftedIntegrand a r u y) (vertical (7/16) t) (vertical 2 T) = 0 := by
  have hh : HolomorphicOn (shiftedIntegrand a r u y) (Rectangle (vertical (7/16) t) (vertical 2 T)) := by
    intro s hs
    have hs' := (rect_mem (by norm_num) ht).mp hs
    have hpos : 0 < s.re := (show 0 < (7/16:ℝ) by norm_num).trans_le hs'.1.1
    apply (analyticAt_shiftedIntegrand ha r u y hpos ?_).differentiableAt.differentiableWithinAt
    intro hz
    have hh' := stripZero_of_shift (by linarith : 0 ≤ u) hpos hz
    have h := hRH _ hh'.1 hh'.2 hz
    simp only [add_re, ofReal_re] at h; linarith [hs'.1.1]
  simp [RectangleIntegral', hh.vanishesOnRectangle (Subset.rfl)]

end Fujii
