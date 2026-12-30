import UpperIntertwine
namespace ResearchSupport.Defs.Ramanujan.C3.PureComparison
open Module Integration
noncomputable section


variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [Group W] [TopologicalSpace W] {D : WeilFrame W} {B : DualFrame W V}
  {P Q : LocalWD D B} {φ ψ : W × SL →* B.G}


variable (hp : Completes P φ) (hq : Completes Q ψ)
    (X : End ℂ V) (he : Q.N * X = X * P.N)
include hp hq

theorem slice_control {ι : Type} (S : Subalgebra ℂ (ι → ℂ)) (g : ι → SL)
    (hc : ∀ a, (fun i => entries (g i) a) ∈ S) :
    controlled S (fun i => slice ψ (g i) * X * slice φ (g i)⁻¹) :=
  controlled_mul S (controlled_mul S (controlled_sl S hq g hc) (controlled_const S X))
    (controlled_sl S hp _ (inverse_entries S g hc))

include he in
theorem axis_bound (u : ℕ → ℂˣ) (hu : ∀ n, ‖(u n : ℂ)‖ ≤ 1) :
    controlled boundedSeq (fun n => slice ψ (diagonal (u n)) * X * slice φ (diagonal (u n))⁻¹) := by
  intro v l
  let f := fun s n => l ((slice ψ (axisChart (u n) s) * X * slice φ (axisChart (u n) s)⁻¹) v)
  have hf : f ∈ curves := slice_control hp hq X curveSeq
    (fun p => axisChart (u p.2) p.1) (axis_entries u) v l
  have hz (s : ℂ) (h : s ≠ 0) : f s ∈ boundedSeq := by
    have h' := slice_control hp hq X boundedSeq (fun n => crossChart (u n) s h)
      (cross_entries u hu s h) v l
    simp_rw [← chart_change,slice_right hp hq X he] at h'
    exact h'
  simpa only [f,chart_at_zero] using curve_bounded f hf hz
