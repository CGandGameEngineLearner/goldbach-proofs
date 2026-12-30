import SplitWeil128
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)
variable (φ : SL →* B.G) (u : B.G)

abbrev action : SL →* End ℂ V := (Units.coeHom _).comp (B.G.subtype.comp φ)
theorem twisted_velocity (hi : D.degree.ker ≤ Q.r.ker)
    (hc : ∀ s, Commute u (φ s))
    (hf : Q.r D.frob = u * φ (diagonal (D.half D.frob)))
    (hj : ∀ s, (φ s).val ∈ B.J) (X : End ℂ V)
    (hv : Velocity (fun t => action φ (upper t)) X) : Q.twisted X := by
  refine ⟨UniCurve.velocity_tangent (fun t => (φ (upper t)).val) (fun t => hj _) ?_ hv,?_⟩
  · simp
  intro w
  let c := (D.half w : ℂ)^2
  let L := conjMap (Q.r w).val
  have he : (fun t => L (action φ (upper t))) = fun t => action φ (upper (c*t)) :=
    funext fun t => congrArg (fun g : B.G => g.val.val) (split_upper Q φ u hi hc hf w t)
  have h : Velocity (fun t => L (action φ (upper t))) (L X) := fun l => hv (l.comp L)
  rw [he] at h
  exact h.unique (hv.reparam (f := fun t => c*t) (mul_zero c)
    (by simpa using (hasDerivAt_id' (0 : ℂ)).const_mul c))

#print axioms twisted_velocity
