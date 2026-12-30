import OuterAction
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
open Module
noncomputable section
open scoped Classical
variable {P V : Type} [Group P] (H : Subgroup P) [AddCommGroup V] [Module ℂ V]
  (ρ : H →* End ℂ V)

def baseIn : V →ₗ[ℂ] (P ⧸ H → V) := LinearMap.single ℂ (fun _ => V) (baseCoset H)
def baseOut : (P ⧸ H → V) →ₗ[ℂ] V := LinearMap.proj (baseCoset H)

theorem base_retract (v : V) : baseOut H (baseIn H v) = v := Pi.single_eq_same _ _

theorem base_fixed (a : H) : a.val • baseCoset H = baseCoset H := by
  change (↑(a.val*1) : P ⧸ H) = (↑(1 : P) : P ⧸ H)
  symm
  exact QuotientGroup.eq.mpr (by simp)

theorem base_transport (a : H) : transporter H a.val (baseCoset H) = a := by
  apply Subtype.ext
  change (representative H _)⁻¹ * (a.val * representative H ((a⁻¹ : H).val • baseCoset H)) = a.val
  rw [base_fixed H a⁻¹,rep_base,inv_one,one_mul,mul_one]

theorem project_outer (a : H) (f : P ⧸ H → V) :
    baseOut H (outerAction H ρ a.val f) = ρ a (baseOut H f) := by
  change ρ (transporter H a.val (baseCoset H)) (f ((a⁻¹ : H).val • baseCoset H)) = ρ a (f _)
  rw [base_transport,base_fixed]

theorem include_outer (a : H) (v : V) :
    outerAction H ρ a.val (baseIn H v) = baseIn H (ρ a v) := by
  funext q
  by_cases h : q = baseCoset H
  · subst q
    exact (project_outer H ρ a _).trans
      ((congrArg (ρ a) (base_retract H v)).trans (base_retract H (ρ a v)).symm)
  · have hn : a.val⁻¹ • q ≠ baseCoset H := by
      intro e
      apply h
      exact (smul_inv_smul a.val q).symm.trans
        ((congrArg (fun y : P ⧸ H => a.val • y) e).trans (base_fixed H a))
    change ρ (transporter H a.val q) ((Pi.single (baseCoset H) v : P ⧸ H → V) (a.val⁻¹ • q)) =
      (Pi.single (baseCoset H) (ρ a v) : P ⧸ H → V) q
    rw [Pi.single_eq_of_ne hn,Pi.single_eq_of_ne h,map_zero]
