import UpperSmooth128
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)

variable (ρ : SL →* End ℂ V)

omit [FiniteDimensional ℂ V] in
theorem upper_const (h : Velocity (fun t => ρ (upper t)) 0) (t : ℂ) : ρ (upper t) = 1 := by
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr hn)
  apply hl
  rw [map_sub,sub_eq_zero]
  have he (a : ℂ) : HasDerivAt (fun z => l (ρ (upper z))) 0 a := by
    let m : End ℂ V →ₗ[ℂ] ℂ := l.comp (LinearMap.mul ℂ _ (ρ (upper a)))
    have hd : HasDerivAt (fun z => m (ρ (upper z))) 0 (a - a) := by
      rw [sub_self]
      simpa only [map_zero] using h m
    have e : (fun z => l (ρ (upper z))) = (fun z => m (ρ (upper z))) ∘ (fun z => z-a) := by
      funext z
      change _ = l (ρ (upper a) * ρ (upper (z-a)))
      rw [← map_mul,← upperSum,add_sub_cancel]
    rw [e]
    simpa only [zero_mul] using hd.comp (h := fun z => z-a) a ((hasDerivAt_id' a).sub_const a)
  simpa using is_const_of_deriv_eq_zero (fun z => (he z).differentiableAt)
    (fun z => (he z).deriv) t 0

#print axioms upper_const
