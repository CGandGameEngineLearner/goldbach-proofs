import GradedParameter
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v u : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    {U : Submodule ℂ (Fin m → ℂ)} (hl : StableAt (labelAction s) U)

include hl in
theorem graded_block_lift (h : WDRestriction s p t P) (hp : ∃ ψ, Completes P ψ)
    (j : ℕ) (hj : P.N ^ j = 0) : ∃ f : BlockLift P j U, GradeAction P (f.act (p.frame.frob,1)) := by
  obtain ⟨M,hm,e⟩ := stable_complement (labelAction s) s.semisimple U hl
  let T := U.projection M e
  have ht : T*T = T := by
    apply LinearMap.ext
    intro x
    exact Submodule.projection_apply_of_mem_left e (Submodule.projection_apply_mem e x)
  obtain ⟨u,hu,hc⟩ := project_symmetry T ht
  have hT := restriction_commutes s p t P h _ (projection_commutes hl hm e)
  obtain ⟨k,ψ,_,hk,hd,ha,hψ,hg⟩ := graded_parameter P u hp hu ((hc _).mpr hT.1)
    (fun w => (hc _).mpr (hT.2 w))
  refine ⟨⟨fun g => (ψ g).val,fun g => stable_of_projector e _ ((hc _).mp (hψ g)),?_,?_,?_,?_⟩,hg⟩
  · intro x _
    rw [map_one,Units.val_one]
    rfl
  · intro g l x _
    rw [map_mul,Units.val_mul,mul_apply_eq_comp]
  · intro w x _
    rw [hd]
  · intro z x _
    rw [ha,trunc_length P.N hk hj]
