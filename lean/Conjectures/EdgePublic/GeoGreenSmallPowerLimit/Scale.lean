import Mathlib

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology

/-- A scalar estimate for two auxiliary functions along the scale parameter. -/
structure Flow (F : ℝ → ℝ) (C E : ℝ) where
  T : ℝ → ℝ
  B : ℝ → ℝ
  fc : ContinuousOn F (Ioi 0)
  bd : ∀ v > 0, 0 ≤ B v ∧ B v ≤ v*C
  diffB : ∀ v > 0, DifferentiableAt ℝ B v
  diffT : ∀ v > 0, DifferentiableAt ℝ T v
  cost : ∀ v > 0, 4*F v / v ≤ deriv T v
  nn : ∀ v > 0, 0 ≤ F v
  err : ∀ v > 0, |T v - deriv B v| ≤ E/v

namespace Flow
variable {F : ℝ → ℝ} {C E a b : ℝ} (h : Flow F C E)

lemma mono : MonotoneOn h.T (Ioi 0) := by
  have hd : DifferentiableOn ℝ h.T (Ioi 0) := fun v hv => (h.diffT v hv).differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ)) hd.continuousOn
    (hd.mono interior_subset)
  intro v hv
  have hp : 0 < v := interior_subset hv
  exact le_trans (div_nonneg (mul_nonneg (by norm_num) (h.nn v hp)) hp.le) (h.cost v hp)

lemma between (ha : 0 < a) (hab : a < b) :
    ∃ t ∈ Ioo a b, |h.T t - (h.B b-h.B a)/(b-a)| ≤ E/t := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope h.B (deriv h.B) hab
    (fun v hv => (h.diffB v (ha.trans_le hv.1)).continuousAt.continuousWithinAt)
    (fun v hv => (h.diffB v (ha.trans hv.1)).hasDerivAt)
  exact ⟨t,ht,he ▸ h.err t (ha.trans ht.1)⟩

lemma lower (hE : 0 ≤ E) {l : ℝ} (hl : 0 < l) (hla : l < a) :
    -(l*C/(a-l)) - E/l ≤ h.T a := by
  obtain ⟨t,ht,he⟩ := h.between hl hla
  have hp := hl.trans ht.1
  have hb := div_le_div_of_nonneg_right (sub_le_sub (h.bd a (hl.trans hla)).1
    (h.bd l hl).2) (sub_nonneg.mpr hla.le)
  have he' := div_le_div_of_nonneg_left hE hl ht.1.le
  rw [zero_sub, neg_div] at hb
  linarith only [hb,he',(abs_le.mp he).1,h.mono (mem_Ioi.mpr hp)
    (mem_Ioi.mpr (hl.trans hla)) ht.2.le]

lemma upper (hE : 0 ≤ E) {r : ℝ} (hb : 0 < b) (hbr : b < r) :
    h.T b ≤ r*C/(r-b) + E/b := by
  obtain ⟨t,ht,he⟩ := h.between hb hbr
  have hp := hb.trans ht.1
  have hu := div_le_div_of_nonneg_right (sub_le_sub (h.bd r (hb.trans hbr)).2
    (h.bd b hb).1) (sub_nonneg.mpr hbr.le)
  have he' := div_le_div_of_nonneg_left hE hb ht.1.le
  rw [sub_zero] at hu
  linarith only [hu,he',(abs_le.mp he).2,h.mono (mem_Ioi.mpr hb) (mem_Ioi.mpr hp) ht.1.le]

include h in
theorem integral (hE : 0 ≤ E) {l r : ℝ} (hl : 0 < l) (hla : l < a) (hab : a ≤ b)
    (hbr : b < r) :
    4 * (∫ v in a..b, F v/v) ≤ r*C/(r-b) + l*C/(a-l) + E/b + E/l := by
  have ha := hl.trans hla
  have hs : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hv => ha.trans_le hv.1
  have hf : ContinuousOn (fun v => 4*F v/v) (Icc a b) :=
    (continuousOn_const.mul (h.fc.mono hs)).div
      continuousOn_id (fun _ hv => (ha.trans_le hv.1).ne')
  have ht := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
    (g := h.T) (g' := deriv h.T)
    (fun v hv => (h.diffT v (ha.trans_le hv.1)).continuousAt.continuousWithinAt)
    (fun v hv => (h.diffT v (ha.trans hv.1)).hasDerivAt.hasDerivWithinAt)
    (hf.integrableOn_Icc) (fun v hv => h.cost v (ha.trans hv.1))
  simp_rw [mul_div_assoc,intervalIntegral.integral_const_mul] at ht
  linarith only [ht,h.upper hE (ha.trans_le hab) hbr,h.lower hE hl hla]

end Flow
end GLim.Heat
end
