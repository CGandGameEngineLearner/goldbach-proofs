import AxisSpan136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
open Reynolds
variable (φ : W × SL →* B.G)

theorem lattice_bound_scalar {f : SplitPoints 1 ℂ → ℂ} (h : f ∈ weightSpan ℂ 1) :
    ∃ c : ℝ, ∀ s, ‖f (lattice rotation s)‖ ≤ c := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact ⟨1,fun s => (rotation_weight a s).le⟩
  | zero => exact ⟨0,fun _ => (norm_zero : ‖(0 : ℂ)‖ = 0).le⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,u⟩ := ha
    obtain ⟨b,v⟩ := hb
    exact ⟨a+b,fun s => (norm_add_le _ _).trans (add_le_add (u s) (v s))⟩
  | smul c f _ hf =>
    obtain ⟨a,u⟩ := hf
    refine ⟨‖c‖ * a,fun s => ?_⟩
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (u s) (norm_nonneg _)

def rotationAction : Multiplicative (Weight 1) →* End ℂ (Fin m → ℂ) :=
  (axisRep φ).comp ((Pi.evalMonoidHom _ 0).comp (lattice rotation))

theorem rotation_span (hr : RegularSlice φ) : UnitSpan (axisRep φ rotation) := by
  have h : UniformEntries (rotationAction φ) := fun v l =>
    lattice_bound_scalar (axis_span φ hr v l)
  have e := bounded_unit_span _ h (Multiplicative.ofAdd (1 : Weight 1))
  change UnitSpan (axisRep φ (Reynolds.rotation ^ (1 : ℤ))) at e
  rwa [zpow_one] at e

#print axioms rotation_span
