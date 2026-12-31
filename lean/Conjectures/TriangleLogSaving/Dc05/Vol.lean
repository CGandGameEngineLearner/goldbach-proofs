import Conjectures.TriangleLogSaving.Dc05.Bounds

open Real
namespace Wdg

variable {Z N D : ℕ} {X V d δ : ℝ}
theorem volume (g : Geo Z N D X V d δ) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) (hc : 0 ≤ c) (hc' : c ≤ δ) :
    let w := (exp (-a) - exp (-b)) * (exp c - 1)
    0 ≤ w ∧ w ≤ 2*δ^2 ∧
    |(pside V a - pside V b)*(qtop D d c - qbot D) - X*w| ≤ 2*V := by
  intro w
  obtain ⟨hbv, hba, hav, hbot, hbot', -, -⟩ := framed g ha hab hb hc hc'
  obtain ⟨h1, h2, -, -⟩ := ex hc (hc'.trans g.tiny)
  have h3 := mul_le_mul_of_nonneg_right (add_one_le_exp (-c)) (exp_pos c).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h3
  have h4 : exp c - 1 ≤ 2*δ := by nlinarith
  have h5 : exp (-a) - exp (-b) ≤ δ := by
    linarith [add_one_le_exp (-b), exp_le_one_iff.mpr (neg_nonpos.mpr ha)]
  have h6 := sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hab))
  refine ⟨mul_nonneg h6 (sub_nonneg.mpr h1), ?_, ?_⟩
  · exact (mul_le_mul h5 h4 (sub_nonneg.mpr h1) g.pos).trans_eq (by ring)
  have hd : 0 ≤ d := by linarith [g.gap, g.vp]
  have hq : |qtop D d c - qbot D - d*(exp c - 1)| ≤ 2 := by
    rw [abs_le]
    unfold qtop
    constructor
    · linarith [le_max_right (qbot D) (d*exp c)]
    · rcases max_choice (qbot D) (d*exp c) with h | h <;> rw [h] <;>
        linarith [mul_nonneg hd (sub_nonneg.mpr h1)]
  rw [show X*w = (pside V a - pside V b)*(d*(exp c - 1)) by
    rw [← g.prod]; unfold w pside; ring, ← mul_sub, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hba), mul_comm (2 : ℝ)]
  exact mul_le_mul (by linarith [g.vp]) hq (abs_nonneg _) g.vp.le

end Wdg
