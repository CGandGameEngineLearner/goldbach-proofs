import Mathlib

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/GroupTheory/ForbiddenEmbeddings.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

section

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
