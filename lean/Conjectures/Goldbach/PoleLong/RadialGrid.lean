import Mathlib

/-! Discrete cosine sampling at the Gauss–Chebyshev angles. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Polynomial Polynomial.Chebyshev Real

def node (m j : ℕ) : ℝ := (2*(j:ℝ)+1)/(2*m)*π
def wave (i : ℕ) (t : ℝ) := Real.cos ((i:ℝ)*t)
def series (m : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range m, c i * wave i t
def energy (m : ℕ) (c : ℕ → ℝ) := ∑ i ∈ range m, c i ^ 2

theorem represent {m : ℕ} {g : ℝ[X]} (hg : g.natDegree < m) :
    ∃ c : ℕ → ℝ, ∀ t, eval (cos t) g = series m c t := by
  have hmem : g ∈ degreeLT ℝ m :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hg))
  rw [← Sequence.span_degreeLT (chebyshevTSequence ℝ) (by simp),
    show Set.Iio m = (Finset.range m : Set ℕ) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c,rfl⟩ := hmem
  refine ⟨c,fun t => ?_⟩
  simp [eval_finsetSum,eval_smul,chebyshevTSequence,T_real_cos,series,wave]

theorem orthogonal {i j m : ℕ} (hi : i < m) (hj : j < m) :
    (∑ r ∈ range m, wave i (node m r) * wave j (node m r)) =
      if j = i then (if i = 0 then (m:ℝ) else m/2) else 0 := by
  have hpos : 0 < m := by omega
  let g := T ℝ (i:ℤ) * T ℝ (j:ℤ)
  have hdeg : g.natDegree < 2*m := by
    unfold g
    rw [natDegree_mul (T_ne_zero _ _) (T_ne_zero _ _), natDegree_T,natDegree_T]
    simp only [Int.natAbs_natCast]
    omega
  have hd : g.degree < 2*(m:WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
  have h := integral_eq_sumZeroes hpos.ne' hd
  have he : (π/m) * ∑ r ∈ range m, wave i (node m r) * wave j (node m r) =
      ∫ x, (T ℝ (i:ℤ)).eval x * (T ℝ (j:ℤ)).eval x ∂measureT := by
    simpa only [g,eval_mul,sumZeroes,T_real_cos,Int.cast_natCast,node,wave] using h.symm
  apply mul_left_cancel₀ (by positivity : (π/(m:ℝ)) ≠ 0)
  rw [he]
  split
  · subst j
    split
    · subst i
      rw [Nat.cast_zero,integral_eval_T_real_mul_self_measureT_zero]
      field_simp
    · rename_i hn
      rw [integral_T_real_mul_self_measureT_of_ne_zero hn]
      field_simp
  · rename_i hn
    rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Ne.symm hn),mul_zero]

theorem grid_lower (m : ℕ) (c : ℕ → ℝ) :
    (m:ℝ)/2 * energy m c ≤ ∑ r ∈ range m, series m c (node m r)^2 := by
  have he (t : ℝ) : series m c t ^ 2 =
      ∑ i ∈ range m, ∑ j ∈ range m, c i*c j*(wave i t*wave j t) := by
    rw [series,sq,sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [energy,mul_sum,sum_comm (s:=range m) (t:=range m)
    (f:=fun r i => ∑ j ∈ range m, c i*c j*(wave i (node m r)*wave j (node m r)))]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · rw [← mul_sum,orthogonal (mem_range.mp hi) (mem_range.mp hi),ite_eq_left rfl]
    split
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg (c i))]
    · exact le_of_eq (by ring)
  · intro j hj hne
    rw [← mul_sum,orthogonal (mem_range.mp hi) (mem_range.mp hj),ite_eq_right hne,mul_zero]

end HeckeShadow.Radial
