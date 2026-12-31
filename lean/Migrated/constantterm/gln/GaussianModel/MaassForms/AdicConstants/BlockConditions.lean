-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.AdicConstants.Tensor

noncomputable section
namespace Maass.Adic
open Filter Topology Matrix GaussianFoundations Set Module
open scoped Kronecker

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  {P Q S : Cond E ι} {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) (R : Chart ι)

@[simp] theorem bounded_const {m n : Type} [Fintype m] [Fintype n] (a : Matrix m n E) : Bounded fun _ : σ => a :=
  bounded_iff.2 (.of_le (.of_forall fun _ => norm_le_pi_norm fun p : m × n => a p.1 p.2))

theorem IsCond.linear (h : IsCond P) (f : ∀ i, (κ i → E) →ₗ[E] ι i → E) (m : ∀ x, Moderate x → Moderate fun i => f i (x i)) :
    IsCond fun x => P fun i => f i (x i) := by
  classical simpa using h.comp (bounded_of_forall (a := fun i => (f i).toMatrix') (by simpa using m))

theorem IsCond.pull (h : IsCond P) (e : ∀ i, ι i → κ i) : IsCond fun x => P fun i u => x i (e i u) :=
  h.linear (fun i => .funLeft E E (e i)) fun _ m => m.comp e

end Maass.Adic
