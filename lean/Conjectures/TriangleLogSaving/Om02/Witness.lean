import Mathlib
import Conjectures.TriangleLogSaving.Om02.Cert

namespace OMZero
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

-- The construction follows kanfanle233's OF04.from_mass (Apache-2.0),
-- with an extra strict inequality on every coordinate outside the specified row difference.
def positiveOff (Z : Finset ℕ) (w v : ℕ → ℝ) :=
  ∀ x ∈ D \ Z, 0 < w x ∧ 0 < v x

lemma realize {p : Pattern} (hp : p ∈ patterns) {c : Edge} (hc : Basic c)
    {z : ℕ} (hz : strong p c z = true) :
    ∃ w v, goodS w ∧ goodS v ∧ ¬ eqDS w v ∧ RowsAgree p.er w v ∧
      positiveOff (zeros c) w v ∧ equalSq w v (pairSet c) ∧
      ∀ d : Edge, Basic d → (flat p d = true ∨ tied z c d = true) → equalSq w v (pairSet d) := by
  let m := getS20 z
  let w := realVec m + realVec p.d
  let v := realVec m - realVec p.d
  simp only [strong, Bool.and_eq_true] at hz
  obtain ⟨⟨hcorrect,hfit⟩,hs⟩ := hz
  simp only [correct, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at hcorrect
  obtain ⟨⟨⟨h1,h2⟩,_⟩,h3⟩ := hcorrect
  have hpv := verified_mem hp
  have wgt (x : ℕ) : (m x : ℝ) - |(p.d x : ℝ)| ≤ w x := by
    change _ ≤ (m x : ℝ) + (p.d x : ℝ)
    linarith only [neg_le_abs (p.d x : ℝ)]
  have vgt (x : ℕ) : (m x : ℝ) - |(p.d x : ℝ)| ≤ v x :=
    sub_le_sub_left (le_abs_self _) _
  have sumId (U : Finset ℕ) (hU : U ⊆ D) :
      linS U w + linS U v = 2 * linS U (realVec m) ∧
      linS U w - linS U v = 2 * linS U (realVec p.d) := by
    simp only [linS,lin_eq_score_gen _ hU,w,v,Pi.add_apply,Pi.sub_apply,
      sum_add_distrib,sum_sub_distrib]
    constructor <;> ring
  have eqFrom (U : Finset ℕ) (hU : U ⊆ D)
      (h : linS U (realVec m) = 0 ∨ linS U (realVec p.d) = 0) : equalSq w v U := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    rcases h with h|h
    · right; linarith only [(sumId U hU).1,h]
    · left; linarith only [(sumId U hU).2,h]
  have atEdge (d : Edge) (hd : Basic d) (fit : OF04.fits z d = true) : equalSq w v (pairSet d) := by
    have he : 2 * (m d.1 + m d.2) = total m := beq_iff_eq.mp fit
    have sub := pair_sub hd.1 hd.2.1
    apply eqFrom _ sub
    left
    rw [linS,lin_eq_score_gen _ sub,real_sum,← he,sum_pair hd.2.2.ne]
    simp only [realVec,Int.cast_mul,Int.cast_ofNat,Int.cast_add,sub_self]
  refine ⟨w,v,good_of_mass h1 h2 wgt,good_of_mass h1 h2 vgt,?_,?_,?_,atEdge c hc hfit,?_⟩
  · intro h
    have hz' : ∑ x ∈ R p.pivot, realVec p.d x = 0 := by
      apply sum_eq_zero
      intro x hx
      have he : realVec m x + realVec p.d x = realVec m x - realVec p.d x := h x (inside _ hx)
      linarith
    rw [real_part _ (mem_range.mpr hpv.2.2.2.1.1)] at hz'
    exact hpv.2.2.2.1.2 (Int.cast_injective hz')
  · intro i hi
    obtain ⟨hne,hiI⟩ := mem_erase.mp hi
    rw [← readout,← readout]
    apply eqFrom _ (inside i)
    rcases (hpv.2.2.1 i (mem_range.mp hiI)).resolve_left hne with hf|hd
    · left
      have hm : 2 * part m i = total m := h3 i hf
      rw [linS,readout,score,real_sum,real_part _ hiI,← hm]
      push_cast
      ring
    · right
      rw [linS,readout,score,real_sum,real_part _ hiI,hpv.1,hd]
      norm_num
  · intro x hx
    obtain ⟨hxD,hout⟩ := mem_sdiff.mp hx
    have ht := List.all_eq_true.mp hs x (List.mem_range.mpr (mem_range.mp hxD))
    have hi : src c ∈ I := by unfold src; split <;> decide
    simp only [Bool.or_eq_true,Bool.and_eq_true,bit hi,bne_iff_ne,decide_eq_true_eq] at ht
    have hstrict : |p.d x| < m x := ht.resolve_left (by
      rintro ⟨⟨hmem,hx1⟩,hx2⟩
      exact hout (mem_sdiff.mpr ⟨hmem,by simp [pairSet,hx1,hx2]⟩))
    have hr : |(p.d x : ℝ)| < (m x : ℝ) := by exact_mod_cast hstrict
    exact ⟨(sub_pos.mpr hr).trans_le (wgt x),(sub_pos.mpr hr).trans_le (vgt x)⟩
  · intro d hd h
    rcases h with hf|ht
    · apply flat_eq hp (w := w) (v := v) (r := 2) _ hd hf
      intro x _
      simp only [w,v,Pi.sub_apply,Pi.add_apply]
      ring
    · apply atEdge d hd
      unfold OF04.fits at hfit ⊢
      rw [← show getS20 z c.1 + getS20 z c.2 = getS20 z d.1 + getS20 z d.2 from beq_iff_eq.mp ht]
      exact hfit
end
end OMZero
