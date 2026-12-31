import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Local.Smooth

namespace LanglandsBCKit.GlobalInterfaces

/-! Two simple quotients with the same kernel are isomorphic compatibly with the projections. -/

noncomputable section
namespace LanglandsBCGlobal

open Representation
universe u v
variable {H : Type u} [Group H]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

namespace SimpleQuotient

variable {ρ : Representation ℂ H V} {X Y : Type v}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {σ : Representation ℂ H X} {τ : Representation ℂ H Y}
  [σ.IsIrreducible] [τ.IsIrreducible]
 (f : ρ.IntertwiningMap σ) (g : ρ.IntertwiningMap τ)

theorem compare (e : LinearMap.ker f.toLinearMap = LinearMap.ker g.toLinearMap)
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ e : σ.Equiv τ, ∀ v, e (f v) = g v := by
  have sf := (IsIrreducible.surjective_or_eq_zero f).resolve_right hf
  have sg := (IsIrreducible.surjective_or_eq_zero g).resolve_right hg
  let a := f.toLinearMap.quotKerEquivOfSurjective sf
  let b := g.toLinearMap.quotKerEquivOfSurjective sg
  let c := Submodule.quotEquivOfEq _ _ e
  let e := a.symm.trans (c.trans b)
  have eq (v : V) : e (f v) = g v := by
    change b (c (a.symm (a (Submodule.Quotient.mk v)))) = g v
    rw [a.symm_apply_apply]
    rfl
  refine ⟨Representation.Equiv.mk e (fun s => ?_), eq⟩
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := sf x
  change e (σ s (f v)) = τ s (e (f v))
  rw [← f.isIntertwining, eq, eq, g.isIntertwining]

end SimpleQuotient
end LanglandsBCGlobal
end

end LanglandsBCKit.GlobalInterfaces
