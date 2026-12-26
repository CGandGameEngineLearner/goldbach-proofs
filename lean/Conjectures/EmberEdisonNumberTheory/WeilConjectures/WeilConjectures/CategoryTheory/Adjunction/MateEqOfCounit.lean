/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Recognising a mate by the counits

Given adjunctions `a ⊣ S`, `b ⊣ S'` and a square `α : G ⋙ b ⟶ a ⋙ H`, a square
`c : S ⋙ G ⟶ H ⋙ S'` is the mate of `α` as soon as `α` carries the counit of `a ⊣ S` to that of
`b ⊣ S'` through `c` (`CategoryTheory.Adjunction.mateEquiv_eq_of_counit`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace CategoryTheory.Adjunction

variable {C C' D D' : Type*} [Category C] [Category C'] [Category D] [Category D']
  {a : C ⥤ D} {S : D ⥤ C} (adjS : a ⊣ S) {b : C' ⥤ D'} {S' : D' ⥤ C'} (adjS' : b ⊣ S')
  {G : C ⥤ C'} {H : D ⥤ D'}

/-- The mate of `α` is `c` as soon as `α` carries the counit of `a ⊣ S` to that of `b ⊣ S'`
through `c`. -/
lemma mateEquiv_eq_of_counit (α : TwoSquare G a b H) (c : TwoSquare S H G S')
    (h : ∀ M, α.app (S.obj M) ≫ H.map (adjS.counit.app M) =
      b.map (c.app M) ≫ adjS'.counit.app (H.obj M)) :
    mateEquiv adjS adjS' α = c := by
  ext M
  apply (adjS'.homEquiv _ _).symm.injective
  rw [homEquiv_counit, homEquiv_counit, mateEquiv_counit, h]

end CategoryTheory.Adjunction
