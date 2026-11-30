import NumericRows
import DiagonalCheck

open Finset
namespace ButheAnchor.Seven

theorem numerical_tick (v i s k : ℕ) : ButheNumeric.tick v i s k=tick v i s k := by
  rfl

theorem row_from_numerical {v i s a n : ℕ} {z : ℤ} (h : ButheNumeric.SumOk v i s a n z) :
    rowSum v i s a n=z := by
  let f := fun b => ∑ k ∈ range b,tick v i s k
  have step (k : ℕ) : f (k+1)=f k+ButheNumeric.tick v i s k := by
    rw [numerical_tick]; exact sum_range_succ _ _
  have checked := h f step
  simp only [f,sum_range_add] at checked
  exact add_left_cancel checked

theorem certified_row {i : ℕ} (h : ButheNumeric.Certified i) : ValidRow i := by
  obtain ⟨s,lo,hi,ok⟩ := h
  have eq : s=(A/i).sqrt := Nat.eq_sqrt.mpr ⟨lo,hi⟩
  unfold ValidRow
  rw [←eq]
  exact row_from_numerical ok

end ButheAnchor.Seven
