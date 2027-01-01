import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Local.SimpleQuotient

namespace LanglandsBCKit.GlobalInterfaces

/-! A module with at most one maximal proper submodule has at most
one irreducible quotient up to isomorphism. This formulation permits
zero objects and does not impose finite dimensionality. -/

noncomputable section
namespace LanglandsBCGlobal

open Representation
universe u v
variable {H : Type u} [Group H]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

def OneHead (ρ : Representation ℂ H V) : Prop :=
  ∀ P Q : Submodule (MonoidAlgebra ℂ H) ρ.asModule, IsCoatom P → IsCoatom Q → P = Q

namespace OneHead

variable {ρ : Representation ℂ H V} {X Y : Type v}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {σ : Representation ℂ H X} {τ : Representation ℂ H Y}
  [σ.IsIrreducible] [τ.IsIrreducible]
  (h : OneHead ρ) (f : ρ.IntertwiningMap σ) (g : ρ.IntertwiningMap τ)

include h in
theorem sameKernel (hf : f ≠ 0) (hg : g ≠ 0) :
    LinearMap.ker f.toLinearMap = LinearMap.ker g.toLinearMap := by
  have h₁ : IsCoatom (LinearMap.ker (IntertwiningMap.equivLinearMapAsModule ρ σ f)) :=
    LinearMap.isCoatom_ker_of_surjective
      ((IsIrreducible.surjective_or_eq_zero f).resolve_right hf)
  have h₂ : IsCoatom (LinearMap.ker (IntertwiningMap.equivLinearMapAsModule ρ τ g)) :=
    LinearMap.isCoatom_ker_of_surjective
      ((IsIrreducible.surjective_or_eq_zero g).resolve_right hg)
  ext v
  exact SetLike.ext_iff.mp (h _ _ h₁ h₂) (ρ.asModuleEquiv.symm v)

include h in
theorem compare (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ e : σ.Equiv τ, ∀ v, e (f v) = g v :=
  SimpleQuotient.compare f g (h.sameKernel f g hf hg) hf hg

include h in
theorem proportional (hf : f ≠ 0)
    (schur : ∀ e : σ.Equiv σ, ∃ z : ℂ, ∀ v, e v = z • v)
    (k : ρ.IntertwiningMap σ) : ∃ z : ℂ, k = z • f := by
  by_cases hk : k = 0
  · exact ⟨0, by rw [hk, zero_smul]⟩
  obtain ⟨e, he⟩ := h.compare f k hf hk
  obtain ⟨z, hz⟩ := schur e
  exact ⟨z, IntertwiningMap.ext (LinearMap.ext fun v => (he v).symm.trans (hz _))⟩

end OneHead
end LanglandsBCGlobal
end

end LanglandsBCKit.GlobalInterfaces
