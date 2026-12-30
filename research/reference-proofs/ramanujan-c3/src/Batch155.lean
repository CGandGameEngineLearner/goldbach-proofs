import Edge155
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def cost (t : Finset J) (w : I → J → ℂ) (s : Finset I) (δ : ℝ) :=
  ∑ i ∈ s, ((∑ j ∈ t, ‖w i j‖) * (2*δ))^2

theorem small_cost (t : Finset J) (w : I → J → ℂ) (s : Finset I)
    {η : ℝ} (hp : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ cost t w s δ < (η/3)^2 := by
  have hc : Continuous (cost t w s) := by unfold cost;fun_prop
  have e : cost t w s 0 < (η/3)^2 := by simp only [cost,mul_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero];positivity
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), cost t w s δ < (η/3)^2 :=
    (hc.continuousWithinAt).eventually (gt_mem_nhds e)
  have h : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (h.and ht).exists

theorem batch_bound (s : Finset I) (t : Finset J) (w : I → J → ℂ)
    (U : I → End ℂ E) (z : E) (y : I → J → E) (δ : ℝ)
    (hu : ∀ i ∈ s, U i z = ∑ j ∈ t, w i j • y i j)
    (hy : ∀ i ∈ s, ∀ j ∈ t, ‖y i j - z‖ ≤ (2*δ) * ‖z‖) :
    residual s U (fun i => ∑ j ∈ t, w i j) z ≤ cost t w s δ * ‖z‖^2 := by
  unfold residual cost
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [hu i hi,Finset.sum_smul,← Finset.sum_sub_distrib,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_left (hy i hi j hj) (norm_nonneg _)

#print axioms small_cost
#print axioms batch_bound
