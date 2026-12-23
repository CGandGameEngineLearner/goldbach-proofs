import Conjectures.CenterManuscripts.TreeDiameterRatio.Tails
import Mathlib.Analysis.Real.Sqrt

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Finset Filter Topology

namespace TreeRatio
noncomputable section

variable {ρ : ℝ}

def sMass (ρ : ℝ) := ∑' i, S ρ i

theorem sq_limits (h : Critical ρ) (n : ℕ) :
    1 ≤ cv (Q ρ) (Q ρ) n ∧ cv (Q ρ) (Q ρ) n ≤ sMass ρ := by
  rw [q_square]
  refine ⟨?_,(s_summable h).sum_le_tsum _ (fun i _ => s_nonneg h i)⟩
  rw [← s_zero ρ]
  exact single_le_sum (fun i _ => s_nonneg h i) (mem_range.mpr (Nat.succ_pos n))

theorem sMass_ge (h : Critical ρ) : 1 ≤ sMass ρ :=
  (sq_limits h 0).1.trans (sq_limits h 0).2

theorem q_hi (h : Critical ρ) (n : ℕ) :
    Q ρ n * Real.sqrt ((n:ℝ)+1) ≤ sMass ρ := by
  have hu : (∑ _i ∈ range (n+1), Q ρ n * Q ρ n) ≤ cv (Q ρ) (Q ρ) n := by
    apply sum_le_sum
    intro i hi
    exact mul_le_mul (q_dec h (Nat.le_of_lt_succ (mem_range.mp hi)))
      (q_dec h (Nat.sub_le _ _)) (q_pos h _).le (q_pos h _).le
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hu
  have hm := sMass_ge h
  have hs := hu.trans (sq_limits h n).2
  have he : (Q ρ n * Real.sqrt ((n:ℝ)+1))^2 ≤ (sMass ρ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith
  nlinarith

theorem q_sum (h : Critical ρ) (n : ℕ) :
    (∑ i ∈ range n, Q ρ i) ≤ 2 * sMass ρ * Real.sqrt n := by
  have hu (i : ℕ) : Q ρ i ≤ 2 * sMass ρ *
      (Real.sqrt ((i:ℝ)+1) - Real.sqrt i) := by
    have hx : Real.sqrt (i:ℝ) ≤ Real.sqrt ((i:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have hh := mul_le_mul_of_nonneg_left hx (q_pos h i).le
    have he : (Real.sqrt ((i:ℝ)+1) - Real.sqrt i) *
        (Real.sqrt ((i:ℝ)+1) + Real.sqrt i) = 1 := by
      rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      ring
    apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt ((i:ℝ)+1) + Real.sqrt i by positivity)
    rw [mul_assoc (2*sMass ρ),he,mul_one]
    linarith [q_hi h i]
  refine (sum_le_sum (fun i (_ : i ∈ range n) => hu i)).trans ?_
  rw [← mul_sum]
  have e := sum_range_sub (fun k => Real.sqrt (k:ℝ)) n
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Real.sqrt_zero,sub_zero] at e
  rw [e]

theorem q_lo (h : Critical ρ) (n : ℕ) :
    1 ≤ 4 * sMass ρ * (Q ρ n * Real.sqrt ((n:ℝ)+1)) := by
  have hu : cv (Q ρ) (Q ρ) (2*n) ≤
      ∑ i ∈ range (2*n+1),
        ((if i < n+1 then Q ρ i else 0) * Q ρ n +
        (if 2*n-i < n+1 then Q ρ (2*n-i) else 0) * Q ρ n) := by
    apply sum_le_sum
    intro i hi
    split <;> split
    · rw [show 2*n-i = n by omega,show i = n by omega]
      nlinarith [q_pos h n]
    · have := mul_le_mul_of_nonneg_left (q_dec h (show n ≤ 2*n-i by omega)) (q_pos h i).le
      simpa using this
    · have := mul_le_mul_of_nonneg_left (q_dec h (show n ≤ i by omega)) (q_pos h (2*n-i)).le
      simpa [mul_comm] using this
    · omega
  let f := fun i => if i < n+1 then Q ρ i else 0
  have he : (∑ i ∈ range (2*n+1), f (2*n-i)) = ∑ i ∈ range (2*n+1), f i := by
    apply sum_bij (fun i _ => 2*n-i)
    · intro i _; rw [mem_range]; omega
    · intro i hi j hj e; rw [mem_range] at hi hj; omega
    · intro i hi; rw [mem_range] at hi; exact ⟨2*n-i,mem_range.mpr (by omega),by omega⟩
    · exact fun _ _ => rfl
  have hf : (∑ i ∈ range (2*n+1), f i) = ∑ i ∈ range (n+1), Q ρ i := by
    unfold f
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [sum_add_distrib,← sum_mul,← sum_mul] at hu
  change _ ≤ (∑ i ∈ range (2*n+1), f i) * Q ρ n +
    (∑ i ∈ range (2*n+1), f (2*n-i)) * Q ρ n at hu
  rw [he,hf] at hu
  have hb := q_sum h (n+1)
  rw [Nat.cast_add,Nat.cast_one] at hb
  linarith only [(sq_limits h (2*n)).1,hu,mul_le_mul_of_nonneg_right hb (q_pos h n).le]

def control (ρ : ℝ) := 8 * (sMass ρ)^2

theorem control_pos (h : Critical ρ) : 0 < control ρ := by
  unfold control
  nlinarith [sMass_ge h]

theorem q_average (h : Critical ρ) (n : ℕ) :
    (∑ i ∈ range (n+1), Q ρ i) ≤ control ρ * ((n:ℝ)+1) * Q ρ n := by
  have hu := q_sum h (n+1)
  rw [Nat.cast_add,Nat.cast_one] at hu
  have hl := q_lo h n
  have hm : 0 < sMass ρ := by linarith [sMass_ge h]
  refine hu.trans ?_
  calc
    _ ≤ (2*sMass ρ*Real.sqrt ((n:ℝ)+1)) *
      (4*sMass ρ*(Q ρ n*Real.sqrt ((n:ℝ)+1))) := le_mul_of_one_le_right (by positivity) hl
    _ = _ := by
      unfold control
      have he := Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
      linarith only [congrArg (fun x => 8*(sMass ρ)^2*Q ρ n*x) he]

theorem q_near (h : Critical ρ) {n i : ℕ} (hi : 2*i ≤ n) :
    Q ρ (n-i) ≤ 2*control ρ * Q ρ n := by
  have he : ((↑(n-i) : ℝ)+1)*Q ρ (n-i) ≤ control ρ * ((n:ℝ)+1) * Q ρ n := by
    have hu : (∑ _j ∈ range (n-i+1), Q ρ (n-i)) ≤ ∑ j ∈ range (n+1), Q ρ j := by
      refine (sum_le_sum (g := Q ρ) (fun j hj =>
        q_dec h (Nat.le_of_lt_succ (mem_range.mp hj)))).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => (q_pos h j).le)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hu
    exact hu.trans (q_average h n)
  have hb : (n:ℝ)+1 ≤ 2*((↑(n-i) : ℝ)+1) := by
    exact_mod_cast (show n+1 ≤ 2*(n-i+1) by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hb (q_pos h (n-i)).le]

theorem s_identity (ρ : ℝ) : cv (S ρ) (derivSeq (mass ρ)) =
    cv (unitSeq+bonus ρ) (Q ρ - S ρ) := by
  have ha : cv (unitSeq-mass ρ) (derivSeq (mass ρ)) = cv (unitSeq+bonus ρ) (mass ρ) := by
    rw [cv_sub,cv_unit,cv_comm (mass ρ)]
    exact sub_eq_iff_eq_add.mpr ((euler ρ).trans (add_comm _ _))
  have hb : cv (mass ρ) (Q ρ) = Q ρ - S ρ := by
    rw [S,← tails,cv_sub,cv_unit]
    exact (sub_sub_cancel _ _).symm
  have hc : S ρ = cv (unitSeq - mass ρ) (Q ρ) := (tails _).symm
  conv_lhs => rw [hc]
  rw [cv_comm (unitSeq-mass ρ),cv_assoc,ha,cv_comm (Q ρ),cv_assoc,hb]

end
end TreeRatio
