import Mathlib.Algebra.Group.Subgroup.Basic

namespace MazurTorsion

def ForbidsEmbedding (A G : Type*) [AddCommGroup A] [AddCommGroup G] : Prop :=
  ∀ f : A →+ G, ¬ Function.Injective f

namespace ForbidsEmbedding

variable {A B G H : Type*}
variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup G] [AddCommGroup H]

theorem of_injective_source (h : ForbidsEmbedding A G) (f : A →+ B)
    (hf : Function.Injective f) : ForbidsEmbedding B G := by
  intro g hg
  exact h (g.comp f) (hg.comp hf)

theorem of_injective_target (h : ForbidsEmbedding A H) (f : G →+ H)
    (hf : Function.Injective f) : ForbidsEmbedding A G := by
  intro g hg
  exact h (f.comp g) (hf.comp hg)

theorem addEquiv_source (e : A ≃+ B) :
    ForbidsEmbedding A G ↔ ForbidsEmbedding B G := by
  constructor
  · intro h
    exact h.of_injective_source e.toAddMonoidHom e.injective
  · intro h
    exact h.of_injective_source e.symm.toAddMonoidHom e.symm.injective

theorem addEquiv_target (e : G ≃+ H) :
    ForbidsEmbedding A G ↔ ForbidsEmbedding A H := by
  constructor
  · intro h
    exact h.of_injective_target e.symm.toAddMonoidHom e.symm.injective
  · intro h
    exact h.of_injective_target e.toAddMonoidHom e.injective

theorem subgroup_target (h : ForbidsEmbedding A G) (K : AddSubgroup G) :
    ForbidsEmbedding A K :=
  h.of_injective_target K.subtype K.subtype_injective

theorem not_nonempty_addEquiv (h : ForbidsEmbedding A G) :
    ¬ Nonempty (A ≃+ G) := by
  rintro ⟨e⟩
  exact h e.toAddMonoidHom e.injective

end ForbidsEmbedding

end MazurTorsion
