import Select151
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
namespace JointSelection
variable {I J A : Type}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped InnerProductSpace

def Orthogonal (u : Finset A) (x : A → E) :=
  ∀ a ∈ u, ∀ b ∈ u, a ≠ b → ⟪x a, x b⟫_ℂ = 0

theorem parseval {u : Finset A} {x : A → E} (h : Orthogonal u x) :
    ‖∑ a ∈ u, x a‖ ^ 2 = ∑ a ∈ u, ‖x a‖ ^ 2 := by
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ),sum_inner,inner_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single_of_mem a ha]
  intro b hb hba
  rw [h b hb a ha hba,map_zero]

def residual (s : Finset I) (T : I → End ℂ E) (c : I → ℂ) (y : E) :=
  ∑ i ∈ s, ‖T i y - c i • y‖^2

def EigenOn (s : Finset I) (u : Finset A) (x : A → E) (T : I → End ℂ E) (vals : A → I → ℂ) :=
  ∀ i ∈ s, ∀ a ∈ u, T i (x a) = vals a i • x a

theorem residual_sum {u : Finset A} {x : A → E} (h : Orthogonal u x)
    (s : Finset I) (T : I → End ℂ E) (c : I → ℂ) (vals : A → I → ℂ)
    (he : EigenOn s u x T vals) :
    residual s T c (∑ a ∈ u, x a) = ∑ a ∈ u, ‖x a‖^2 * error s (vals a) c := by
  unfold residual error
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := u)]
  apply Finset.sum_congr rfl
  intro i hi
  have k : Orthogonal u (fun a => (vals a i - c i) • x a) := by
    intro a ha b hb hn
    rw [inner_smul_left,inner_smul_right,h a ha b hb hn,mul_zero,mul_zero]
  rw [map_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (show ∀ a ∈ u, T i (x a) - c i • x a =
    (vals a i - c i) • x a from fun a ha => by rw [he i hi a ha,sub_smul]),parseval k]
  exact Finset.sum_congr rfl fun a _ => by rw [norm_smul,mul_pow,mul_comm]

#print axioms parseval
#print axioms residual_sum
