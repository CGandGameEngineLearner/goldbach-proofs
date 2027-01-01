import FullComparison176
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

def polish (x : R) : R := x^2 * (3 - 2*x)

theorem polish_error (x e : R) (he : IsIdempotentElem e) :
    polish x - e = (x-e)^2 * (3 - 2*x - 4*e) := by
  have h : e^2 = e := by rw [sq]; exact he
  unfold polish
  linear_combination (4*e + 1 - 6*x) * h

theorem polish_mem (S : Subring R) (x : R) (hx : x ∈ S) : polish x ∈ S := by
  unfold polish
  exact S.mul_mem (S.pow_mem hx _) (S.sub_mem (by simp) (S.mul_mem (by simp) hx))
#print axioms polish_error
#print axioms polish_mem

theorem polish_contract (e : R) (he : IsIdempotentElem e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : R, ‖x-e‖ < δ → ‖polish x - e‖ ≤ 1/2 * ‖x-e‖ := by
  let f := fun x : R => ‖x-e‖ * ‖3 - 2*x - 4*e‖
  have h : Continuous f := by unfold f; fun_prop
  have hf : f e < 1/2 := by simp [f]
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt h continuous_const).mem_nhds hf)
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have hs : f x < 1/2 := hb (show x ∈ Metric.ball e δ by rwa [Metric.mem_ball,dist_eq_norm])
  rw [polish_error x e he,sq]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
    (by rw [mul_assoc,mul_comm ‖x-e‖]; exact mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)))
#print axioms polish_contract
