import BasedPrimitive
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem lift_eigen_mod (A : End ℂ V) (ha : A.IsSemisimple)
    (S : Submodule ℂ V) (hs : ∀ x ∈ S, A x ∈ S)
    (x : V) (a : ℂ) (he : A x - a • x ∈ S) :
    ∃ y : V, x - y ∈ S ∧ A y = a • y := by
  obtain ⟨M,hm,e⟩ := End.isSemisimple_iff.mp ha S ((End.mem_invtSubmodule _).mpr (fun {v} hv => hs v hv))
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show x ∈ S ⊔ M by rw [e.sup_eq_top];trivial)
  refine ⟨v,by simpa using hu,sub_eq_zero.mp ?_⟩
  apply Submodule.disjoint_def.mp e.disjoint _ _ (M.sub_mem ((End.mem_invtSubmodule _).mp hm hv) (M.smul_mem _ hv))
  rw [map_add,smul_add,add_sub_add_comm] at he
  exact (S.add_mem_iff_right (S.sub_mem (hs u hu) (S.smul_mem _ hu))).mp he

theorem scale_nil_power (A N : End ℂ V) (c : ℂ) (h : A*N = (c • N)*A) (j : ℕ) (x : V) :
    A ((N^j) x) = c^j • (N^j) (A x) := by
  rw [← mul_apply_eq_comp,show A*N^j = (c • N)^j*A from SemiconjBy.pow_right h j,
    smul_pow,mul_apply_eq_comp,LinearMap.smul_apply]
