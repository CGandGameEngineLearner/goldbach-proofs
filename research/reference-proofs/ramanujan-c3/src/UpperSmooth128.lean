import OpenZero128
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)

open MvPolynomial Matrix.SpecialLinearGroup

theorem smooth_entries (p : MvPolynomial Coord ℂ) :
    Differentiable ℂ (fun t => eval (entries (upper t)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C];exact differentiable_const _
  | add p q hp hq => simp only [map_add];exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    apply hp.mul
    obtain ⟨i,j⟩ := i
    fin_cases i <;> fin_cases j <;>
      simp [entries,upper,transvection_coe]

theorem velocity_of_smooth {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (f : ℂ → A) (hf : ∀ l : A →ₗ[ℂ] ℂ, Differentiable ℂ (fun t => l (f t))) :
    ∃ X, Velocity f X := by
  let b := Module.finBasis ℂ A
  refine ⟨∑ i, deriv (fun t => b.coord i (f t)) 0 • b i,fun l => ?_⟩
  rw [map_sum]
  have e : (fun t => l (f t)) = fun t => ∑ i, b.coord i (f t) * l (b i) := by
    funext t
    conv_lhs => rw [← b.sum_repr (f t)]
    simp only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply]
  rw [e]
  simp only [map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => ((hf (b.coord i) 0).hasDerivAt).mul_const _

#print axioms smooth_entries
#print axioms velocity_of_smooth
