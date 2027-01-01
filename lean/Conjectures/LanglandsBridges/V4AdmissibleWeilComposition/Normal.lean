import Mathlib
import Conjectures.Liuxiv.CliffordNormalRestriction
import Conjectures.Liuxiv.FiniteIndexCompleteReducibility

namespace AC

variable {k Ω : Type} [Field k] [Group Ω] {n : ℕ}

def cr (r : Ω →* (Matrix (Fin n) (Fin n) k)ˣ) : Prop :=
  ∀ Y : Submodule k (Fin n → k), (∀ g : Ω, ∀ x ∈ Y, (r g).val.mulVec x ∈ Y) →
    ∃ Z : Submodule k (Fin n → k), (∀ g : Ω, ∀ x ∈ Z, (r g).val.mulVec x ∈ Z) ∧ IsCompl Y Z

noncomputable def rep (r : Ω →* (Matrix (Fin n) (Fin n) k)ˣ) :
    Representation k Ω (Fin n → k) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp r)

theorem cr_iff_rep (r : Ω →* (Matrix (Fin n) (Fin n) k)ˣ) :
    cr r ↔ Representation.IsSemisimpleRepresentation (rep r) := by
  constructor
  · intro hU
    constructor
    intro W
    obtain ⟨V,hV,hc⟩ := hU W.toSubmodule (fun g _ hx => W.apply_mem_toSubmodule g hx)
    refine ⟨⟨V, fun g {_} => hV g _⟩, ?_⟩
    exact ⟨disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
      codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩
  · intro hc Y hY
    let U : Subrepresentation (rep r) := ⟨Y, fun g {_} => hY g _⟩
    obtain ⟨Z,hZ⟩ := exists_isCompl U
    refine ⟨Z.toSubmodule, fun g _ hx => Z.apply_mem_toSubmodule g hx, ?_⟩
    exact ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hZ.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hZ.sup_eq_top)⟩

theorem cr_iff_module (r : Ω →* (Matrix (Fin n) (Fin n) k)ˣ) :
    cr r ↔ IsSemisimpleModule (MonoidAlgebra k Ω) (rep r).asModule :=
  (cr_iff_rep r).trans (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _)

theorem restrictExtend [CharZero k] (r : Ω →* (Matrix (Fin n) (Fin n) k)ˣ)
    (N : Subgroup Ω) [N.Normal] [N.FiniteIndex] :
    cr r ↔ cr (r.comp N.subtype) := by
  constructor
  · intro h
    apply (cr_iff_rep _).mpr
    exact Conjectures.Liuxiv.CliffordNormalRestriction k Ω (Fin n → k) (rep r) N
      ((cr_iff_rep r).mp h)
  · intro h Y hY
    have hn : Liuxiv.FiniteIndexCompleteReducibility.IsCompletelyReducibleOn (rep r) N := by
      intro U hu
      obtain ⟨V,hv,hc⟩ := h U (fun g x hx => hu g.val g.property x hx)
      exact ⟨V,fun g hg x hx => hv ⟨g,hg⟩ x hx,hc⟩
    obtain ⟨V,hv,hc⟩ :=
      Liuxiv.FiniteIndexCompleteReducibility.completelyReducible_of_normal_charZero (rep r) N
        hn Y (fun g _ x hx => hY g x hx)
    exact ⟨V,fun g x hx => hv g (Subgroup.mem_top g) x hx,hc⟩

end AC
