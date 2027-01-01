import Eigen165
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


theorem laurent_translate {f : SatTorus r → ℂ} (hf : f ∈ laurent r) (z : SatTorus r) :
    (fun u => f (z*u)) ∈ laurent r := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,rfl⟩ := hg
    have h : (fun u => powerFn a (z*u)) = powerFn a z • powerFn a := by
      funext u
      simp only [powerFn,monomial,Pi.mul_apply,Units.val_mul,mul_zpow,
        Finset.prod_mul_distrib,Pi.smul_apply,smul_eq_mul]
    rw [h]
    exact (laurent r).smul_mem _ (power_mem a)
  | zero => exact (laurent r).zero_mem
  | add _ _ _ _ h k => exact (laurent r).add_mem h k
  | smul c _ _ h => exact (laurent r).smul_mem c h

theorem translated_identity {f g : SatTorus r → ℂ} (hf : f ∈ laurent r)
    (hg : g ∈ laurent r) (z : SatTorus r)
    (h : ∀ u, dualStar u = u → f (z*u) = g (z*u)) : ∀ x, f x = g x := by
  have he := laurent_dense (laurent_translate ((laurent r).sub_mem hf hg) z)
    (fun u hu => sub_eq_zero.mpr (h u hu))
  intro x
  have e : f (z*(z⁻¹*x)) - g (z*(z⁻¹*x)) = 0 := congrFun he (z⁻¹*x)
  rwa [mul_inv_cancel_left,sub_eq_zero] at e
#print axioms translated_identity
