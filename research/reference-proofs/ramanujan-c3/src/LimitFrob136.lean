import InertiaTransfer136
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}

open Algebra Module.End
theorem eigen_span_ss {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : End ℂ V) (h : Submodule.span ℂ {v | ∃ z : ℂ, A v = z • v} = ⊤) :
    A.IsSemisimple := by
  obtain ⟨N,hN,S,hS,hn,hs,he⟩ := exists_isNilpotent_isSemisimple (f := A)
  have hc : Commute S N := commute_of_mem_adjoin_singleton_of_commute hN
    ((commute_of_mem_adjoin_singleton_of_commute hS (Commute.refl A)).symm)
  suffices A = S by rwa [this]
  rw [← sub_eq_zero,← LinearMap.ker_eq_top,← top_le_iff,← h]
  apply Submodule.span_le.mpr
  rintro x ⟨z,hz⟩
  have e : x ∈ A.genEigenspace z ⊤ := eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr hz)
  rw [he,add_comm,nil_shift_space hc hn hs] at e
  rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,hz,mem_eigenspace_iff.mp e,sub_self]

theorem bounded_ss (φ : W × SL →* B.G) (hb : BoundedWeil (B := B) φ) (w : W) :
    (weilAction φ w).IsSemisimple := by
  apply eigen_span_ss
  apply top_unique
  rw [← show Submodule.span ℂ _ = ⊤ from bounded_unit_span (weilAction φ) hb w]
  exact Submodule.span_mono fun x ⟨z,_,e⟩ => ⟨z,e⟩

#print axioms bounded_ss
#check IsSemisimple.mul_of_commute
