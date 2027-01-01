import Conjectures.EdgePublic.FerroTwoRootClustering

noncomputable section
namespace FTOD.HalfPulse
open Filter Finset Matrix Equiv
open scoped Topology Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]

def up (A : Finset I) (x : I → Bool) : ℝ := if ∀ i ∈ A, x i = true then 1 else 0

def Q (s : ℂ) (x : I → Bool) : ℂ := ∏ i, if x i then 1+s else 1

def mu (w : Ω → ℝ) (f : Ω → J → ℝ) (j : J) : ℝ := ∑ u, w u * f u j

def Calm (w : Ω → ℝ) (f : Ω → J → ℝ) (ε d : ℝ) : Prop :=
  ∀ c : J → ℝ, (∀ j, |c j| ≤ 1) →
  ∑ u, w u * Real.exp (d * ∑ j, c j * (f u j - mu w f j)) ≤
    Real.exp (ε*d*(Fintype.card J:ℝ))

def Read (w : Ω → ℝ) (y : Ω → J → I → Bool) (χ : Ω → J → ℝ)
    (s : J → ℂ) (b : J → ℂ) : ℂ :=
  ∑ u, (w u : ℂ) * ∏ j, (Q (s j) (y u j) + b j * (χ u j : ℂ))

def Safe (w : Ω → ℝ) (y : Ω → J → I → Bool) (χ : Ω → J → ℝ) : Prop :=
  ∀ s b : J → ℂ, (∀ j, (s j = 0 ∧ b j = 0) ∨
    (0 < (s j).re ∧ ‖s j‖ ≤ 1 ∧ ‖b j‖ ≤ ((s j).re/8)^Fintype.card I)) →
    Read w y χ s b ≠ 0

lemma shrink {ε : ℝ} {w : Ω → ℝ} (hw : ∀ u, 0 ≤ w u) (hw1 : (∑ u, w u) = 1)
    {f : Ω → J → ℝ} {d v : ℝ} (hc : Calm w f ε d) (hv : 0 ≤ v) (hvd : v ≤ d) :
    Calm w f ε v := by
  intro c h
  let g u := ∑ j, c j * (f u j - mu w f j)
  let F (x : ℝ) := ∑ u, w u * Real.exp (x * (g u - ε*Fintype.card J))
  have eq (x : ℝ) : F x ≤ 1 ↔
      (∑ u, w u * Real.exp (x*g u)) ≤ Real.exp (ε*x*Fintype.card J) := by
    have hF : F x = (∑ u, w u * Real.exp (x*g u)) / Real.exp (ε*x*Fintype.card J) := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun u _ => by
        rw [show x*(g u-ε*Fintype.card J) = x*g u-ε*x*Fintype.card J by ring,Real.exp_sub,
          mul_div_assoc]
    rw [hF,div_le_one (Real.exp_pos _)]
  apply (eq v).mp
  have hF : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul,F,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro u _
    rw [mul_left_comm a, mul_left_comm b,← mul_add,add_mul,mul_assoc a,mul_assoc b]
    exact mul_le_mul_of_nonneg_left
      (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab) (hw u)
  exact (hF.le_max_of_mem_Icc (Set.mem_univ 0) (Set.mem_univ d) ⟨hv,hvd⟩).trans
    (max_le (by simp [F,hw1]) ((eq d).mpr (hc c h)))

end FTOD.HalfPulse
