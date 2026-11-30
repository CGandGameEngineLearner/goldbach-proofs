import TableResult

open Finset
namespace ButheAnchor.Seven

noncomputable def highLog (c : ℕ→ℤ) :=
  ∑ i ∈ range R, (c i:ℝ)*Real.log (arg i).factorial

theorem high_spec (c : ℕ→ℤ) :
    |highLog c-(blockScore c 0 R:ℝ)/scoreScale| ≤ (blockError c 0 R:ℝ)/errorScale := by
  unfold highLog blockScore blockError
  simp only [Nat.zero_add]
  rw [Int.cast_sum,Nat.cast_sum,sum_div,sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  obtain ⟨hp,hm⟩ := arg_bounds ((mem_range.mp hi).trans (by decide : R < 1999999))
  have ab : ((c i).natAbs:ℝ)=|(c i:ℝ)| := by
    rw [←Int.cast_abs, ←Int.natCast_natAbs, Int.cast_natCast]
  rw [Int.cast_mul]
  conv_rhs => rw [Nat.cast_mul, ab]
  rw [show (c i:ℝ)*Real.log (arg i).factorial - ((c i:ℝ)*score (arg i))/scoreScale =
    (c i:ℝ)*(Real.log (arg i).factorial-(score (arg i):ℝ)/scoreScale) by ring,abs_mul]
  simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left (score_spec hp hm) (abs_nonneg (c i:ℝ))

theorem supplied_high_window : 1002556926560 ≤ highLog Table.t0_32 ∧
    highLog Table.t0_32 ≤ 1002557071649 := by
  have h := abs_le.mp (high_spec Table.t0_32)
  obtain ⟨v,e⟩ := Table.highTotals
  rw [v,e] at h
  norm_num [scoreScale,errorScale,unitQ] at h
  constructor <;> linarith

end ButheAnchor.Seven
