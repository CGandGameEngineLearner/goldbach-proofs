import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfCompletedGroup
namespace LiuGlobalTransfer.Hopf
open TMA EnvB Form MvPolynomial
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {F L A : Type} [Field F] [Field L] {m : ℕ}
  [TopologicalSpace L] [IsTopologicalDivisionRing L] [CommRing A] [HopfAlgebra F A]

@[instance_reducible] def pointTopology (F A K : Type) [Field F] [CommRing A] [Algebra F A] [Field K]
    [Algebra F K] [TopologicalSpace K] : TopologicalSpace (WithConv (A →ₐ[F] K)) :=
  TopologicalSpace.induced (fun x : WithConv (A →ₐ[F] K) => fun a => x.ofConv a) inferInstance

theorem completedHomeomorph {H : Subgroup (U (Fin m) (B F))}
    (e : B F →+* L) (cl : ClosedModel H) (h : DefinedOver F H)
    (u : (Matrix (Fin m) (Fin m) A)ˣ)
    (sur : Function.Surjective (aeval (coords u) : MvPolynomial (Index m) F →ₐ[F] A))
    (ker : ∀ p : MvPolynomial (Index m) F, aeval (coords u) p=0 ↔
      ∀ y ∈ H,eval₂ (algebraMap F (B F)) (coords y) p=0)
    (mul : ∀ (C:Type) [CommRing C] [Algebra F C], ∀ x y : WithConv (A →ₐ[F] C),
      (image u (x*y).ofConv).val = (image u x.ofConv).val * (image u y.ofConv).val) :
    let : Algebra F (ground e) := (incl e).toAlgebra
    let : TopologicalSpace (WithConv (A →ₐ[F] ground e)) := pointTopology F A (ground e)
    ∃ j : WithConv (A →ₐ[F] ground e) ≃ₜ* localGroup e cl,
      ∀ x i, coords (j x).val i = (ground e).subtype (x.ofConv (coords u i)) := by
  let : Algebra F (ground e) := (incl e).toAlgebra
  let : TopologicalSpace (WithConv (A →ₐ[F] ground e)) := pointTopology F A (ground e)
  obtain ⟨j,hj⟩ := completedGroup e cl h u sur ker mul
  have cj : Continuous j := by
    have t : Continuous (fun x : WithConv (A →ₐ[F] ground e) => fun a => x.ofConv a) :=
      continuous_induced_dom
    have hc (i : Index m) : Continuous (fun x => coords (j x).val i) := by
      simp_rw [hj]
      exact continuous_subtype_val.comp ((continuous_apply _).comp t)
    apply continuous_induced_rng.mpr
    apply Units.continuous_iff.mpr
    exact ⟨continuous_matrix fun i k => hc (true,i,k),continuous_matrix fun i k => hc (false,i,k)⟩
  have ci : Continuous j.symm := by
    have t : Continuous (fun x : localGroup e cl => fun i => (j.symm x).ofConv (coords u i)) := by
      apply continuous_pi
      intro i
      apply continuous_induced_rng.mpr
      change Continuous (fun x => (ground e).subtype ((j.symm x).ofConv (coords u i)))
      simp_rw [← hj,j.apply_symm_apply]
      unfold coords
      split
      · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _
      · exact (Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)).matrix_elem _ _
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro a
    obtain ⟨p,rfl⟩ := sur a
    change Continuous (fun x => (j.symm x).ofConv (aeval (coords u) p))
    apply continuous_induced_rng.mpr
    change Continuous (fun x => (ground e).subtype ((j.symm x).ofConv (aeval (coords u) p)))
    have t' : Continuous (fun x : localGroup e cl => fun i => (ground e).subtype ((j.symm x).ofConv (coords u i))) :=
      continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp t)
    simp_rw [MvPolynomial.comp_aeval_apply,MvPolynomial.aeval_eq_eval₂Hom,MvPolynomial.map_eval₂Hom,
      MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq_eval_map]
    exact (MvPolynomial.continuous_eval _).comp t'
  exact ⟨⟨j,cj,ci⟩,hj⟩
#print axioms completedHomeomorph
end LiuGlobalTransfer.Hopf
