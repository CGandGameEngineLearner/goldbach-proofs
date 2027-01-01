import Mathlib

noncomputable section
namespace FTOD.Pack
open Matrix NormedSpace Finset
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator

theorem exp_second {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (Q : R) (h : ‖Q‖ ≤ 1) : ‖exp Q - 1 - Q‖ ≤ ‖Q‖^2 := by
  have ht := (hasSum_nat_add_iff' 2).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) Q)
  have hr := (hasSum_nat_add_iff' 2).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) ‖Q‖)
  have he := ht.norm_le_of_bounded hr (by
    intro i
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' Q (by omega)) (by positivity))
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.factorial_one,Nat.factorial_zero,
    Nat.cast_one,inv_one,pow_zero,pow_one,one_smul,← sub_sub,← Real.exp_eq_exp_ℝ] at he
  exact he.trans (le_of_abs_le
    (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg (norm_nonneg _)])))

abbrev Mat (n : Type*) := Matrix n n ℝ

variable {n : Type*} [Fintype n]

def energy (X : Mat n) : ℝ := trace (Xᵀ * X)

def ev (X A : Mat n) : ℝ := trace (Xᵀ * A * X)

def pair (U X Y : Mat n) : ℝ := energy (U*X) * energy (U*Y)

def deriv (X Y D : Mat n) : ℝ :=
  2 * (ev X D * energy Y + energy X * ev Y D)

theorem energy_cols (X : Mat n) : energy X =
    ∑ i, ‖(EuclideanSpace.equiv n ℝ).symm (X.col i)‖^2 := by
  rw [energy,trace]
  refine sum_congr rfl fun i _ => ?_
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp [diag_apply,Matrix.mul_apply,dotProduct]

theorem energy_nn (X : Mat n) : 0 ≤ energy X := by
  rw [energy_cols]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem pair_nn (U X Y : Mat n) : 0 ≤ pair U X Y :=
  mul_nonneg (energy_nn _) (energy_nn _)

variable [DecidableEq n]

theorem ev_cols (X A : Mat n) : ev X A = ∑ i,
    ⟪(EuclideanSpace.equiv n ℝ).symm (X.col i),
      toEuclideanCLM (𝕜 := ℝ) (n := n) A ((EuclideanSpace.equiv n ℝ).symm (X.col i))⟫ := by
  rw [ev,Matrix.mul_assoc,trace]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_toEuclideanCLM,diag_apply,Matrix.mul_apply']
  rfl

theorem ev_le (X A : Mat n) : |ev X A| ≤ ‖A‖ * energy X := by
  rw [ev_cols,energy_cols,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℝ) (n := n) A).le_opNorm _) (norm_nonneg _)).trans_eq ?_
  rw [l2_opNorm_toEuclideanCLM]
  ring

theorem energy_le (X A : Mat n) : energy (A*X) ≤ ‖A‖^2 * energy X := by
  have ht := (le_abs_self _).trans (ev_le X (Aᴴ * A))
  rw [l2_opNorm_conjTranspose_mul_self,conjTranspose_eq_transpose_of_trivial,ev,
    Matrix.mul_assoc Xᵀ] at ht
  rw [energy,Matrix.transpose_mul,Matrix.mul_assoc,pow_two]
  simpa only [Matrix.mul_assoc] using ht

theorem energy_expansion (X D : Mat n) :
    energy ((1+D)*X) = energy X + 2*ev X D + energy (D*X) := by
  have he : trace ((D*X)ᵀ * X) = trace (Xᵀ * (D*X)) := by
    rw [← trace_transpose,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [energy,Matrix.add_mul,Matrix.one_mul,Matrix.transpose_add,
    Matrix.mul_add,trace_add,he,ev,Matrix.mul_assoc]
  ring

theorem energy_variation (X D : Mat n) (hd : ‖D‖ ≤ 1) :
    |energy ((1+D)*X) - energy X| ≤ 3 * ‖D‖ * energy X := by
  rw [energy_expansion,show ∀ a b c : ℝ, a + b + c - a = b+c by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (energy_nn _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (norm_nonneg D) hd (by decide : (2:ℕ) ≠ 0)) (energy_nn X)
  linarith only [ev_le X D,energy_le X D,hh]

theorem deriv_le (X Y D : Mat n) :
    |deriv X Y D| ≤ 4 * ‖D‖ * (energy X * energy Y) := by
  rw [deriv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (energy_nn X),abs_of_nonneg (energy_nn Y)]
  linarith only [mul_le_mul_of_nonneg_right (ev_le X D) (energy_nn Y),
    mul_le_mul_of_nonneg_left (ev_le Y D) (energy_nn X)]

theorem pair_expansion (X Y D : Mat n) (hd : ‖D‖ ≤ 1) :
    |pair (1+D) X Y - energy X * energy Y - deriv X Y D| ≤
      11 * ‖D‖^2 * (energy X * energy Y) := by
  have he : pair (1+D) X Y - energy X * energy Y - deriv X Y D =
      (energy ((1+D)*X) - energy X) * (energy ((1+D)*Y) - energy Y) +
        (energy (D*X) * energy Y + energy X * energy (D*Y)) := by
    simp only [pair,energy_expansion,deriv]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (add_nonneg (mul_nonneg (energy_nn _) (energy_nn _))
    (mul_nonneg (energy_nn _) (energy_nn _)))]
  have hm := mul_le_mul (energy_variation X D hd) (energy_variation Y D hd)
    (abs_nonneg _) (mul_nonneg (by positivity) (energy_nn _))
  linarith only [hm,mul_le_mul_of_nonneg_right (energy_le X D) (energy_nn Y),
    mul_le_mul_of_nonneg_left (energy_le Y D) (energy_nn X)]

end FTOD.Pack
