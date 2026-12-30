import Weights
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (φ : W × SL →* B.G)

def axisAction : ℂˣ →* End ℂ V :=
  (Units.coeHom _).comp (B.G.subtype.comp (φ.comp ((MonoidHom.inr W SL).comp diagonal)))

omit [FiniteDimensional ℂ V] in
theorem shift_action (h : Completes P φ) (u : ℂˣ) :
    weilAction φ D.frob * axisAction φ u =
    axisAction φ ((D.half D.frob)⁻¹ * u) * (P.r D.frob).val.val := by
  rw [← h.1.1]
  let A : W × SL →* End ℂ V := (Units.coeHom _).comp (B.G.subtype.comp φ)
  change A (D.frob,1) * A (1,diagonal u) =
    A (1,diagonal ((D.half D.frob)⁻¹ * u)) * A (D.frob,diagonal (D.half D.frob))
  rw [← map_mul,← map_mul]
  congr 1
  simp only [Prod.mk_mul_mk,mul_one,one_mul,← map_mul]
  rw [mul_comm _ (D.half D.frob),← mul_assoc,mul_inv_cancel,one_mul]

def UnitRoots (T : End ℂ V) : Prop := ∀ x : V, x ≠ 0 → ∀ z : ℂ, T x = z • x → ‖z‖ = 1

theorem roots_span (h : Completes P φ) (hu : UnitRoots (weilAction φ D.frob)) :
    UnitSpan (weilAction φ D.frob) := by
  unfold UnitSpan
  apply top_unique
  rw [← P.frobeniusSemisimple.iSup_eigenspace_eq_top]
  apply iSup_le
  intro z x hx
  have he := End.mem_eigenspace_iff.mp hx
  have hm (y : V) (l : V →ₗ[ℂ] ℂ) : (fun t => l (axisAction φ t y)) ∈ chars := by
    obtain ⟨p,hp⟩ := h.2.2 y l
    rw [show (fun t => l (axisAction φ t y)) = (fun t => MvPolynomial.eval (entries (diagonal t)) p) from funext fun t => hp (diagonal t)]
    exact poly_chars p
  obtain ⟨s,v,hv⟩ := axis_vec_sum _ hm x
  have eq := hv 1
  rw [map_one,one_apply_eq_self] at eq
  rw [eq]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  by_cases hz : v a = 0
  · rw [hz];exact Submodule.zero_mem _
  have e := shift_vec_eigen (axisAction φ) (weilAction φ D.frob) x z (D.half D.frob)⁻¹
    (fun u => by rw [← mul_apply_eq_comp,shift_action P φ h,mul_apply_eq_comp,he,map_smul]) hv a ha
  exact Submodule.subset_span ⟨_,hu _ hz _ e,e⟩

theorem pure_iff_roots :
    PureZero P ↔ ∃ ψ : W × SL →* B.G,
      Completes P ψ ∧ UnitRoots (weilAction ψ D.frob) := by
  refine ⟨?_,?_⟩
  · rintro ⟨ψ,h,hb⟩
    exact ⟨ψ,h,fun _ hx _ he => eigen_norm_eq (weilAction ψ) hb D.frob hx he⟩
  · rintro ⟨ψ,h,hu⟩
    exact (pure_iff_frobenius P).mpr ⟨ψ,h,roots_span P ψ h hu⟩
