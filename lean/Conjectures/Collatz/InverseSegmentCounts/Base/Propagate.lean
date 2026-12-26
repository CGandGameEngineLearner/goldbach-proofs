import Conjectures.Collatz.InverseSegmentCounts.Base.Series
import Conjectures.Collatz.InverseMixedDifference

/- Apply the mixed difference bound to the last r constrained positions,
pushing the resulting majorant through the earlier positive transitions. -/
noncomputable section
namespace IEB
open Finset

variable {n k z r s : ℕ}

private theorem propagate (hr : 0 < r) (hrs : r ≤ s+1) (hz : z % 3 ≠ 0) (d : ℕ) :
    |MX.E (r-1+d) s n z| ≤ (3:ℤ)^(r*(r+1)/2) * MX.F d s (n-r) z := by
  induction d generalizing n z with
  | zero =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [Nat.add_zero,Nat.succ_sub_one,MX.F]
    exact MX.err_bound r s n z (by omega) hz
  | succ d ih =>
    let g := fun i => MX.step (i+1) (MX.E (r-1+d) s (n-(i+1))) z
    have hshort : ∑ i ∈ range n, g i = ∑ i ∈ range (n-r), g i := by
      symm
      apply sum_subset (range_mono (Nat.sub_le _ _))
      intro i _ hi
      have hi' : n-r ≤ i := not_lt.mp (mt mem_range.mpr hi)
      unfold g MX.step
      split
      · exact MX.err_small _ _ _ _ (by omega)
      · rfl
    rw [Nat.add_succ,MX.err_step,abs_mul,abs_of_pos (by decide : (0:ℤ)<3),hshort,MX.F,
      mul_left_comm ((3:ℤ)^(r*(r+1)/2)),mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by decide)
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    unfold g MX.step
    split
    next he =>
      have hu : MX.nxt (i+1) z % 3 ≠ 0 := by
        simp only [MX.valid,mem_insert,mem_singleton] at he
        unfold MX.nxt
        omega
      rw [show n-r-(i+1) = n-(i+1)-r by omega]
      exact ih hu
    · simp

theorem mixed_error (hr : 0 < r) (hrs : r ≤ s+1) (hrk : r ≤ k+1)
    (hz : z % 3 ≠ 0) :
    |(MX.E k s n z:ℝ)| ≤ coeff r * (MX.F (k+1-r) s (n-r) z:ℝ) := by
  have h := propagate (n:=n) hr hrs hz (k+1-r)
  rw [show r-1+(k+1-r) = k by omega] at h
  unfold coeff
  exact_mod_cast h

theorem choose_shift (hr : r ≤ k) (hk : k ≤ n) :
    ((n-r).choose (k-r) : ℝ) ≤ ((k:ℝ)/n)^r * (n.choose k:ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn' : 0 < ((n-r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-r)
    have step : ((n-(r+1)).choose (k-(r+1)):ℝ) =
        ((k-r:ℕ):ℝ) / ((n-r:ℕ):ℝ) * ((n-r).choose (k-r):ℝ) := by
      rw [div_mul_eq_mul_div,eq_div_iff hn'.ne',mul_comm,mul_comm ((k-r:ℕ):ℝ)]
      have he := Nat.add_one_mul_choose_eq (n-(r+1)) (k-(r+1))
      rw [show n-(r+1)+1=n-r by omega,show k-(r+1)+1=k-r by omega] at he
      exact_mod_cast he
    have ratio : ((k-r:ℕ):ℝ) / ((n-r:ℕ):ℝ) ≤ (k:ℝ) / n := by
      rw [div_le_div_iff₀ hn' hn,Nat.cast_sub (by omega : r ≤ k),Nat.cast_sub (by omega : r ≤ n)]
      have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk
      linarith only [mul_le_mul_of_nonneg_left hkn (Nat.cast_nonneg (α:=ℝ) r)]
    rw [step,pow_succ',mul_assoc]
    exact mul_le_mul ratio (ih (by omega)) (by positivity) (by positivity)

end IEB
end
