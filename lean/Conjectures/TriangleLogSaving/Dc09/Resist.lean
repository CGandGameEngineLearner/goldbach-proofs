import Mathlib

noncomputable section
namespace Dike
open Finset Real Filter
open scoped Classical Topology

def alpha (K i : ℕ) : ℝ := 2/3 - ((i/2 : ℕ) : ℝ)/(3*K)
def wt (i : ℕ) : ℝ := if i % 2 = 0 then 1 else 1/2
def r (K i : ℕ) : ℝ := alpha K i * (1-alpha K i) / wt i

theorem ar {K i : ℕ} (hk : 1 ≤ K) (hi : i ≤ 2*K) :
    1/3 ≤ alpha K i ∧ alpha K i ≤ 2/3 ∧ 1/5 ≤ r K i ∧ r K i ≤ 1/2 := by
  have hK : (0 : ℝ) < K := by positivity
  have hd : ((i/2 : ℕ) : ℝ) ≤ K := by exact_mod_cast (show i/2 ≤ K by omega)
  have hl : 1/3 ≤ alpha K i := by
    unfold alpha
    field_simp
    linarith
  have hu : alpha K i ≤ 2/3 := sub_le_self _ (by positivity)
  refine ⟨hl, hu, ?_⟩
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have h₂ := sq_nonneg (alpha K i - 1/2)
  unfold r wt
  split <;> constructor <;> nlinarith

theorem re (K : ℕ) (hk : 1 ≤ K) : r K 0 = 2/9 ∧ r K (2*K) = 2/9 := by
  have hK : (0 : ℝ) < K := by positivity
  have hd : 2*K/2 = K := by omega
  have hm : 2*K % 2 = 0 := by omega
  norm_num [r, alpha, wt, hd, hm]
  field_simp
  ring

theorem res (K : ℕ) (hk : 1 ≤ K) :
    (∑ i ∈ range (2*K+1), r K i) = 13*(K:ℝ)/18 + 2/9 - 1/(18*K) := by
  have hK : (0 : ℝ) < K := by positivity
  let F : ℝ → ℝ := fun x =>
    2*x/3 + x*(x-1)/(6*K) - x*(x-1)*(2*x-1)/(18*(K:ℝ)^2)
  have hsum (j : ℕ) : (∑ i ∈ range (2*j), r K i) = F j := by
    induction j with
    | zero => simp [F]
    | succ j ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]
      have h₁ : 2*j/2 = j := by omega
      have h₂ : (2*j+1)/2 = j := by omega
      have h₃ : 2*j % 2 = 0 := by omega
      have h₄ : (2*j+1) % 2 ≠ 0 := by omega
      simp only [r, alpha, wt, h₁, h₂, h₃, h₄, ite_true, ite_false, F, Nat.cast_succ]
      field_simp
      ring
  rw [sum_range_succ, hsum, (re K hk).2]
  unfold F
  field_simp
  ring

end Dike
