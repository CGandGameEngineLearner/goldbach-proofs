import Period172
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open MeasureTheory Set Filter Topology
open scoped Pointwise InnerProductSpace ComplexConjugate Classical
noncomputable section
variable {A B : Type} [Group A] [Group B]

variable {X : Type} [MulAction A X] [MeasurableSpace X] [MeasurableConstSMul A X]
  [Countable A] {μ : Measure X} [SMulInvariantMeasure A X μ] {D : Set X}
theorem period_inner (hd : IsFundamentalDomain A D μ)
    (u : A → X → ℂ) (hu : ∀ a x, conj (u a x) * u a x = 1)
    (S : Set X) (hs : ∀ x : X, ∀ a b : A, a • x ∈ S → b • x ∈ S → a = b)
    (f g : X → ℂ) (hf : Function.support f ⊆ S) (hg : Function.support g ⊆ S)
    (hi : Integrable (fun x => conj (f x) * g x) μ) :
    (∫ x in D, conj (periodSum u f x) * periodSum u g x ∂μ) =
      ∫ x, conj (f x) * g x ∂μ := by
  let F := fun x => conj (f x) * g x
  simp_rw [period_mul u hu S hs f g hf hg]
  rw [hd.integral_eq_tsum'' F hi]
  apply integral_tsum
  · intro a
    exact (hi.1.comp_quasiMeasurePreserving (measurePreserving_smul a μ).quasiMeasurePreserving).restrict
  · exact (hd.lintegral_eq_tsum'' (fun x => ‖F x‖ₑ)).symm.trans_lt hi.hasFiniteIntegral |>.ne
#print axioms period_inner
