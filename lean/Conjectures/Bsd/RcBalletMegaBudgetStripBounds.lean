import Mathlib
import Conjectures.Bsd.ClosureExportRcBalletMega

open Conjectures.Bsd.RcBalletMega.Ballet

theorem Conjectures.Bsd.RcBalletMegaBudgetStripBounds : (Conjectures.Bsd.RcBalletMega.Targets.BalletBudgetAndStripBounds) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d q K hK
    have hc := q.clip
    have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have ht : 0 < q.tail := by unfold Strip.tail; positivity
    have he := d.jitter
    have hn : 0 < (d.N : ℝ) := by exact_mod_cast (show 0 < d.N from d.pos)
    have hd : 0 < q.δ d := by unfold Strip.δ; positivity
    have hkd := mul_pos hk hd
    have ht' : 0 ≤ (d.N : ℝ) * q.tail := by positivity
    unfold room
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · exact le_mul_of_one_le_right hkd.le (by linarith)
    · exact mul_le_mul (le_mul_of_one_le_left hd.le hK) (by linarith) hc.le hkd.le
    · rw [mul_comm ((d.N : ℝ) * q.tail)]
      exact mul_le_mul_of_nonneg_left (by linarith) hkd.le
  · intro d q m K hm hK
    have hc := q.clip
    have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have he := d.jitter
    have hn : 0 < (d.N : ℝ) := by exact_mod_cast (show 0 < d.N from d.pos)
    have hd : 0 < q.δ d := by unfold Strip.δ; positivity
    have hr : 0 < rate d q m K := by unfold rate; positivity
    refine ⟨hr, ?_, ?_, ?_, le_max_left _ _⟩
    · intro x y hxy
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hd.le)
    · intro x y hxy
      exact mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hd.le)) hr.le
    · apply mul_le_mul_of_nonneg_left _ hn.le
      unfold radius
      linarith [mul_pos hd hc]
  · intro q d
    have hc := q.clip
    have hw := q.weight
    have hl := q.pos
    have he := d.jitter
    have hn : 0 < (d.N : ℝ) := by exact_mod_cast (show 0 < d.N from d.pos)
    have hb : 1 ≤ q.b := by linarith [q.bank]
    have hbp : 0 < q.b := lt_of_lt_of_le zero_lt_one hb
    have hs : 0 < q.s := Real.exp_pos _
    have ht : 0 < q.tail := by unfold Strip.tail; positivity
    have hd : 0 < q.δ d := by unfold Strip.δ; positivity
    refine ⟨hb, hs, ?_, hd, ?_, ?_, ?_, ?_⟩
    · unfold Strip.amp
      positivity
    · unfold Strip.loss
      positivity
    · unfold Strip.blemish
      positivity
    · unfold Strip.buy
      positivity
    · unfold Recipe.fee
      split <;> positivity
