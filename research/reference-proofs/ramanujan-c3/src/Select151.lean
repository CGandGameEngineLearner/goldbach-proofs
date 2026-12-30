import VerifyPure149
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
namespace JointSelection
variable {I J A : Type}


def error (s : Finset I) (a c : I → ℂ) : ℝ := ∑ i ∈ s, ‖a i - c i‖ ^ 2

theorem error_nonneg (s : Finset I) (a c : I → ℂ) : 0 ≤ error s a c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pointwise {s : Finset I} {a c : I → ℂ} {ε : ℝ} (he : 0 < ε)
    (h : error s a c < ε^2) {i : I} (hi : i ∈ s) : ‖a i - c i‖ < ε := by
  have k : ‖a i - c i‖ ^ 2 ≤ error s a c :=
    Finset.single_le_sum (f := fun j => ‖a j - c j‖ ^ 2) (fun _ _ => sq_nonneg _) hi
  nlinarith

theorem common_index (u : Finset A) (m f g : A → ℝ) {ε η : ℝ}
    (he : 0 < ε) (ht : 0 < η) (hm : ∀ a, 0 ≤ m a)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (e : (∑ a ∈ u, m a * f a) < (ε/3)^2 * ∑ a ∈ u, m a)
    (t : (∑ a ∈ u, m a * g a) < (η/3)^2 * ∑ a ∈ u, m a) :
    ∃ a ∈ u, 0 < m a ∧ f a < ε^2 ∧ g a < η^2 := by
  by_contra! h
  have lo : (∑ a ∈ u, m a) * (ε^2 * η^2) ≤
      (∑ a ∈ u, m a * f a) * η^2 + (∑ a ∈ u, m a * g a) * ε^2 := by
    rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    simp only [mul_assoc,← mul_add]
    rcases (hm a).eq_or_lt with hz|hp
    · simp [← hz]
    apply mul_le_mul_of_nonneg_left _ (hm a)
    by_cases k : f a < ε^2
    · exact le_add_of_nonneg_of_le (mul_nonneg (hf a) (sq_nonneg _))
        (by rw [mul_comm (ε^2)];exact mul_le_mul_of_nonneg_right (h a ha hp k) (sq_nonneg _))
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (le_of_not_gt k) (sq_nonneg _))
      (mul_nonneg (hg a) (sq_nonneg _))
  have q := lo.trans_lt (add_lt_add (mul_lt_mul_of_pos_right e (sq_pos_of_pos ht))
    (mul_lt_mul_of_pos_right t (sq_pos_of_pos he)))
  have z := mul_nonneg (Finset.sum_nonneg (s := u) (fun a _ => hm a))
    (mul_nonneg (sq_nonneg ε) (sq_nonneg η))
  linarith only [q,z]

#print axioms common_index
#print axioms pointwise
