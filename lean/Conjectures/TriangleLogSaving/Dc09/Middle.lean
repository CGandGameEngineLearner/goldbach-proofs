import Conjectures.TriangleLogSaving.Dc09.Resist
import Conjectures.TriangleLogSaving.Dc09.Triangle

noncomputable section
namespace Dike
open Finset Real Filter
open scoped Classical Topology

def tri (T m : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range T, ∑ j ∈ range T, if i < j ∧ j ≤ i + m then max (f i - g j) 0 else 0

theorem middle {K : ℕ} (hk : 1000000 ≤ K) {u : ℝ} (hu : 0 ≤ u)
    (f : ℕ → ℕ → ℝ) (hf : ∀ i, ∀ j < K^2, 0 ≤ f i j ∧ f i j ≤ 1)
    (hl : (1-u)*(K:ℝ)^2 ≤ ∑ j ∈ range (K^2), f 2 j)
    (hr : (∑ j ∈ range (K^2), f (2*K-1) j) ≤ u*(K:ℝ)^2) :
    (9/13-4*u)*(K:ℝ)^3 - 10*(K:ℝ)^2 ≤
      ∑ i ∈ Ico 2 (2*K-1), tri (K^2) K (f i) (f (i+1)) / r K i := by
  have h₁ : 1 ≤ K := by omega
  have hp : (0 : ℝ) < K := by positivity
  let b := 18/13*(K:ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  let F := fun i => ∑ j ∈ range (K^2), f i j
  let S := Ico 2 (2*K-1)
  have hsub : S ⊆ range (2*K+1) := by
    intro i hi
    obtain ⟨_, hi⟩ := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  have hs : (∑ i ∈ S, r K i) ≤ 13*(K:ℝ)/18 + 1 := by
    calc
      _ ≤ ∑ i ∈ range (2*K+1), r K i := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro i hi _
        exact le_trans (by norm_num : (0 : ℝ) ≤ 1/5)
          (ar h₁ (Nat.le_of_lt_succ (mem_range.mp hi))).2.2.1
      _ ≤ _ := by
        rw [res K h₁]
        linarith [show (0 : ℝ) ≤ 1/(18*K) by positivity]
  have hc : (S.card : ℝ) ≤ 2*K := by
    exact_mod_cast (show S.card ≤ 2*K by unfold S; rw [Nat.card_Ico]; omega)
  have ht : ∑ i ∈ S, (F i - F (i+1)) = F 2 - F (2*K-1) := by
    unfold S
    rw [sum_Ico_eq_sub _ (show 2 ≤ 2*K-1 by omega), sum_range_sub', sum_range_sub']
    ring
  have hstep (i : ℕ) (hi : i ∈ S) :
      b*(F i - F (i+1)) - b^2/2 * r K i - 2*b ≤
        tri (K^2) K (f i) (f (i+1)) / r K i := by
    obtain ⟨hlo, hhi⟩ := (ar h₁ (Nat.le_of_lt_succ (mem_range.mp (hsub hi)))).2.2
    have hpos : 0 < r K i := by linarith
    have hlt : r K i * b < K := by
      have hh := mul_le_mul_of_nonneg_right hhi hb
      unfold b at *
      linarith
    have he := triangle (K^2) (f i) (f (i+1)) (hf i) (hf (i+1))
      (r K i * b) (mul_nonneg hpos.le hb) K hlt
    apply (le_div_iff₀ hpos).mpr
    unfold tri F
    linarith only [he]
  refine le_trans ?_ (sum_le_sum hstep)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ht,
    sum_const, nsmul_eq_mul]
  change (1-u)*(K:ℝ)^2 ≤ F 2 at hl
  change F (2*K-1) ≤ u*(K:ℝ)^2 at hr
  have hdiff := mul_le_mul_of_nonneg_left (sub_le_sub hl hr) hb
  have hres := mul_le_mul_of_nonneg_left hs (show 0 ≤ b^2/2 by positivity)
  have hcard := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*b by positivity)
  unfold b at hdiff hres hcard ⊢
  linarith only [hdiff, hres, hcard, sq_nonneg (K:ℝ),
    show 0 ≤ u*(K:ℝ)^3 by positivity]

end Dike
