import Conjectures.TriangleLogSaving.Eg05.GateWave

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05

variable {M P W A F : ℕ} {I J : Segment} {g h : ℕ → ℝ} {c d : ℝ}

def averageRow (I : Segment) (g : ℕ → ℝ) (v : ℕ → ℂ) :=
  ∑ i ∈ I.primes, wt i * (g i:ℂ) * v i
def matrixMean (I J : Segment) (g h : ℕ → ℝ) (v : ℕ → ℕ → ℂ) :=
  ∑ i ∈ I.primes, ∑ j ∈ J.primes, wt i * wt j * ((g i * h j:ℝ):ℂ) * v i j

lemma matrix_rows (I J : Segment) (g h : ℕ → ℝ) (v : ℕ → ℕ → ℂ) :
    matrixMean I J g h v = averageRow I g (fun i => averageRow J h (v i)) := by
  simp only [matrixMean,averageRow,mul_sum,Complex.ofReal_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma matrix_cols (I J : Segment) (g h : ℕ → ℝ) (v : ℕ → ℕ → ℂ) :
    matrixMean I J g h v =
      averageRow J h (fun j => averageRow I g (fun i => v i j)) := by
  simp only [matrixMean,averageRow,mul_sum,Complex.ofReal_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

lemma average_plain (I : Segment) (v : ℕ → ℂ) :
    averageRow I (fun _ => 1) v = ungated I v := by simp [averageRow,ungated]

lemma average_diff (I : Segment) (g : ℕ → ℝ) (c : ℝ) (v w : ℕ → ℂ) :
    averageRow I g v - (c:ℂ)*averageRow I g w =
      averageRow I g (fun i => v i - c*w i) := by
  simp only [averageRow,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma Level.largeP (r : Level M P W) : (10000:ℝ) ≤ P := by
  have hh : (100:ℝ) ≤ W := by exact_mod_cast r.wide
  have hw : (W:ℝ)^2 ≤ P := by exact_mod_cast r.pow_le (by decide)
  exact le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) hh 2).trans hw)

lemma row_estimate (r : Level M P W) (hi : Lane I M W A)
    (hg : ∀ i ∈ I.primes, |g i| ≤ 10000) (v : ℕ → ℂ)
    (hv : ∀ i ∈ I.primes, ‖v i‖ ≤ (P:ℝ)^90) :
    ‖averageRow I g v‖ ≤ (P:ℝ)^192 := by
  have hf (i) (h : i ∈ I.primes) :
      ‖wt i * (g i:ℂ) * v i‖ ≤ ‖wt i‖ * ((P:ℝ)*P^90) := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ((hg i h).trans r.largeP)
      (hv i h) (norm_nonneg _) (by positivity)) (norm_nonneg _)
  apply (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  have hh := (hi.norm_total r).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) (by norm_num))
  rw [r.eq] at hh
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (hh.trans (r.grow (show 100 < 101 by decide) (by norm_num)))
    (by positivity)).trans_eq (by ring)

lemma matrix_estimate (r : Level M P W) (hi : Lane I M W A) (hj : Lane J M W F)
    (hg : ∀ i ∈ I.primes, |g i| ≤ 10000) (hd : |d| ≤ 1)
    (v : ℕ → ℕ → ℂ)
    (hx : ∀ j ∈ J.primes,
      ‖averageRow I g (fun i => v i j) - c * ungated I (fun i => v i j)‖ ≤ (P:ℝ)^90)
    (hy : ∀ i ∈ I.primes,
      ‖averageRow J h (v i) - d * ungated J (v i)‖ ≤ (P:ℝ)^90) :
    ‖matrixMean I J g h v - ((c*d:ℝ):ℂ)*matrixMean I J (fun _ => 1) (fun _ => 1) v‖ ≤
      (P:ℝ)^193 := by
  let m := (d:ℂ)*matrixMean I J g (fun _ => 1) v
  have h1 : ‖matrixMean I J g h v - m‖ ≤ (P:ℝ)^192 := by
    unfold m
    rw [matrix_rows,matrix_rows,average_diff]
    simp_rw [average_plain]
    exact row_estimate r hi hg _ hy
  have h2 : ‖m - ((c*d:ℝ):ℂ)*matrixMean I J (fun _ => 1) (fun _ => 1) v‖ ≤
      (P:ℝ)^192 := by
    unfold m
    rw [Complex.ofReal_mul,mul_comm (c:ℂ) _,mul_assoc,← mul_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs]
    apply le_trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    rw [one_mul,matrix_cols,matrix_cols,average_diff]
    exact row_estimate r hj (fun _ _ => by norm_num) _
      (fun j h => by simpa only [average_plain] using hx j h)
  apply (norm_sub_le_norm_sub_add_norm_sub _ m _).trans ((add_le_add h1 h2).trans ?_)
  rw [← two_mul]
  exact r.grow (by decide) (by norm_num)

end EG05
end
