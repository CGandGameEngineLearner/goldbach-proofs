/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Complements on the hom complex

The type `CochainComplex.HomComplex.Triplet n` of pairs of integers `(p, q)` with
`p + n = q` is countable, since `p` determines `q`. A cochain out of a degreewise projective
complex lifts along a degreewise epimorphism
(`CochainComplex.HomComplex.Cochain.exists_comp_ofHom_eq_of_epi`). For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of cochain complexes in an abelian category, a cochain with values in `X₂`
whose composition with `X₂ ⟶ X₃` vanishes factors uniquely through `X₁ ⟶ X₂`
(`CochainComplex.HomComplex.Cochain.exists_comp_ofHom_f_eq`,
`CochainComplex.HomComplex.Cochain.comp_ofHom_f_injective`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace CochainComplex.HomComplex

instance (n : ℤ) : Countable (Triplet n) :=
  Function.Injective.countable (f := Triplet.p) fun ⟨_, _, h⟩ ⟨_, _, h'⟩ e ↦ by
    subst e h h'
    rfl

namespace Cochain

open CategoryTheory

section Preadditive

variable {C : Type*} [CategoryTheory.Category C] [CategoryTheory.Preadditive C]

/-- A cochain with values in the target of a degreewise epimorphism `g`, out of a degreewise
projective complex, lifts along `g`. -/
lemma exists_comp_ofHom_eq_of_epi {P X Y : CochainComplex C ℤ} [∀ n, Projective (P.X n)]
    (g : X ⟶ Y) [∀ n, Epi (g.f n)] {n : ℤ} (y : Cochain P Y n) :
    ∃ x : Cochain P X n, x.comp (Cochain.ofHom g) (add_zero n) = y :=
  ⟨Cochain.mk fun p q hpq ↦ Projective.factorThru (y.v p q hpq) (g.f q), by
    ext p q hpq
    simp⟩

end Preadditive

section Abelian

variable {C : Type*} [Category* C] [Abelian C]
  (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
include hS

/-- A cochain with values in the middle term of a short exact sequence of complexes whose
composition with the second map vanishes factors through the first map. -/
lemma exists_comp_ofHom_f_eq {P : CochainComplex C ℤ} {n : ℤ} (y : Cochain P S.X₂ n)
    (hy : y.comp (Cochain.ofHom S.g) (add_zero n) = 0) :
    ∃ x : Cochain P S.X₁ n, x.comp (Cochain.ofHom S.f) (add_zero n) = y := by
  have hS' (q : ℤ) := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS q
  have (q : ℤ) : Mono (S.map (HomologicalComplex.eval C _ q)).f := (hS' q).mono_f
  refine ⟨Cochain.mk fun p q hpq ↦ (hS' q).exact.lift (y.v p q hpq)
    (by simpa using Cochain.congr_v hy p q hpq), ?_⟩
  ext p q hpq
  simpa using (hS' q).exact.lift_f (y.v p q hpq) _

/-- Composition with the first map of a short exact sequence of complexes is injective on
cochains. -/
lemma comp_ofHom_f_injective {P : CochainComplex C ℤ} {n : ℤ} {x x' : Cochain P S.X₁ n}
    (h : x.comp (Cochain.ofHom S.f) (add_zero n) = x'.comp (Cochain.ofHom S.f) (add_zero n)) :
    x = x' := by
  have hS' (q : ℤ) := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS q
  have (q : ℤ) : Mono (S.f.f q) := (hS' q).mono_f
  ext p q hpq
  simpa [cancel_mono] using Cochain.congr_v h p q hpq

end Abelian

end Cochain

end CochainComplex.HomComplex
