import Conjectures.TriangleLogSaving.Am81.Bijection
import Conjectures.TriangleLogSaving.Am81.RealZero
noncomputable section
namespace ScaleGap
open Shape Extend BH04 Finset
open scoped Classical
variable {R : ℕ → Bool} {D : ℝ}

lemma floor_bound {n : ℕ} (hn : 2 ≤ n) : 1 ≤ 4*(n:ℝ)*(Real.log n)^2 := by
  have ht : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : 1/2 ≤ Real.log n := by
    have he := Real.log_le_log (show (0:ℝ)<2 by norm_num) ht
    linarith [Real.log_two_gt_d9]
  have hh : (1:ℝ)/4 ≤ (Real.log n)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (Real.log n))]

theorem large (h : Law R D) (hv : value (quotient R) < 0)
    (B : ℝ) (hb : 0 < B) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ B*n*(Real.log n)^2 < |total (generators R) n| := by
  by_contra! hu
  let P := generators R
  let W := ∑ i ∈ Icc 2 N, |total P i|
  have hw : 0 ≤ W := sum_nonneg fun i _ => abs_nonneg _
  apply impossible h hv
  refine ⟨B+4*W,by linarith,?_⟩
  intro n hn
  have he : 0 ≤ (n:ℝ)*(Real.log n)^2 := by positivity
  rw [mul_assoc,add_mul]
  rcases le_or_gt n N with hs|hs
  · have hi : |total P n| ≤ W := single_le_sum (f:=fun i => |total P i|)
      (fun i _ => abs_nonneg _) (mem_Icc.mpr ⟨hn,hs⟩)
    have hl := mul_le_mul_of_nonneg_left (floor_bound hn) hw
    change |total P n| ≤ _
    linarith only [hi,hl,mul_nonneg hb.le he]
  · have hl := hu n hs
    rw [mul_assoc] at hl
    exact hl.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) he))

def triangle (P : ℕ → Bool) (n : ℕ) :=
  ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n-a), (powers P a-1)*(powers P b-1)
lemma triangle_eq (P : ℕ → Bool) (n : ℕ) : triangle P n = total P n := by
  simp only [triangle,total,mul_sum,powers_eq]
lemma count (h : Law R D) (n : ℕ) (hn : 1 ≤ n) :
    |(∑ j ∈ Icc 1 n, (expanded (generators R) j:ℝ))-n| ≤ D*(n:ℝ)^thetaB := by
  have hh := h.count n (by exact_mod_cast hn)
  rw [A,Nat.floor_natCast] at hh
  convert hh using 3
  exact sum_congr rfl fun j hj => by rw [expanded_eq _ (mem_Icc.mp hj).1]
end ScaleGap
