import Energy139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


theorem energy_compact (c : ℝ) : IsCompact {X : (Matrix (Fin d) (Fin d) ℂ) | energy X ≤ c} := by
  have h := isCompact_univ_pi fun _ : Fin d => isCompact_univ_pi fun _ : Fin d =>
    isCompact_closedBall (0 : ℂ) (|c|+1)
  apply h.of_isClosed_subset (isClosed_le (energy_cont d) continuous_const)
  intro X hx i _ j _
  rw [Metric.mem_closedBall,dist_zero_right]
  have e := (energy_entry X i j).trans hx
  nlinarith [le_abs_self c]

theorem gap (X U P : (Matrix (Fin d) (Fin d) ℂ)) (hs : Pᴴ = P) (he : U * Uᴴ = P ^ 4) :
    energy (X - X*P*P) = energy X + energy (X*U) - 2 * energy (X*P) := by
  have eq : (X - X*P*P) * (X - X*P*P)ᴴ =
      X*Xᴴ + (X*U)*(X*U)ᴴ - ((X*P)*(X*P)ᴴ + (X*P)*(X*P)ᴴ) := by
    simp only [conjTranspose_sub,conjTranspose_mul,hs]
    rw [Matrix.mul_assoc X U,← Matrix.mul_assoc U Uᴴ,he]
    noncomm_ring
  unfold energy
  rw [eq,trace_sub,trace_add,trace_add,Complex.sub_re,Complex.add_re,Complex.add_re]
  ring

#print axioms energy_compact
#print axioms gap
