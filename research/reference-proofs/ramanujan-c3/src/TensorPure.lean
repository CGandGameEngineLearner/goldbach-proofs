import TensorBoundary
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B)



theorem tensor_pure (hp : ∃ ψ, Completes P ψ)
    (hb : TensorBoundary P) (hd : ‖LinearMap.det (P.r D.frob).val.val‖ = 1) : PureZero P := by
  obtain ⟨ψ,hψ⟩ := hp
  apply (pure_iff_roots P).mpr
  refine ⟨ψ,hψ,?_⟩
  let A := (Units.coeHom _).comp (B.G.subtype.comp ψ)
  have hd' : ‖LinearMap.det (A (D.frob,1))‖ = 1 := by
    have he : (P.r D.frob).val.val = A (D.frob,diagonal (D.half D.frob)) := by
      rw [← hψ.1.1]
      rfl
    have ht : LinearMap.det (A (1,diagonal (D.half D.frob))) = 1 :=
      sl_character (LinearMap.det.comp (A.comp (MonoidHom.inr _ _))) _
    rw [he,show (D.frob,diagonal (D.half D.frob)) =
      (D.frob,1) * (1,diagonal (D.half D.frob)) by simp,map_mul,map_mul,ht,mul_one] at hd
    exact hd
  apply bounded_det_unit (A (D.frob,1)) _ hd'
  intro a ha
  obtain ⟨x,hx,hne⟩ := ha.exists_hasEigenvector
  exact primitive_bound P hb ((primitive_iff_root P ψ hψ a).mpr ⟨x,hne,End.mem_eigenspace_iff.mp hx⟩)
