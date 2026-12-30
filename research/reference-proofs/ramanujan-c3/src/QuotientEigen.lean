import PrimitiveCriterion
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem eigen_of_quotient (A : End ℂ V) (S : Submodule ℂ V)
    (hs : ∀ v ∈ S, A v ∈ S) (a : ℂ) (x : V) (hx : x ∉ S)
    (he : A x - a • x ∈ S) : ∃ y : V, y ≠ 0 ∧ A y = a • y := by
  by_contra! h
  let T := A - a • (1 : End ℂ V)
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro y hy
    by_contra hn
    exact h y hn (sub_eq_zero.mp hy)
  let f := T.restrict (p := S) (fun y hy => S.sub_mem (hs y hy) (S.smul_mem _ hy))
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp hf) ⟨_,he⟩
  exact hx ((hi (show T y.val = T x from congrArg Subtype.val hy)) ▸ y.property)

omit [Module.Finite ℂ V] in
theorem range_invariant (A N : End ℂ V) (h : Commute A N) (j : ℕ) :
    ∀ x ∈ LinearMap.range (N^j), A x ∈ LinearMap.range (N^j) := by
  rintro _ ⟨y,rfl⟩
  exact ⟨A y,by rw [← mul_apply_eq_comp,← (h.pow_right j).eq,mul_apply_eq_comp]⟩
