import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithPlace2

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.EmberEdisonNumberTheory.OaiErhHeckeContinuation.FinitePlace
in goldbach-proofs at a0ed1e273b, based on OpenAI/math at 0a7d702ba7.
Uses the BSD algebraic closure definition. Unneeded results omitted.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

def finPlaceEquiv (e : K ≃+* L) : FinPlace L ≃ FinPlace K where
  toFun := FinPlace.comap e.toRingHom
  invFun := FinPlace.comap e.symm.toRingHom
  left_inv v := Place.fin.inj (Place.comap_symm_eq e (w := .fin v) rfl)
  right_inv v := Place.fin.inj (Place.comap_symm_eq e.symm (w := .fin v) rfl)

theorem finPlaceEquiv_apply (e : K ≃+* L) (v : FinPlace L) :
    finPlaceEquiv e v = v.comap e.toRingHom := rfl

@[simp]
theorem absNorm_finPlaceEquiv (e : K ≃+* L) (v : FinPlace L) :
    (finPlaceEquiv e v).asIdeal.absNorm = v.asIdeal.absNorm := by
  conv_rhs => rw [FinPlace.absNorm_relF (show v.comap e.toRingHom = finPlaceEquiv e v from rfl)]
  rw [FinPlace.relF_equiv, pow_one]

end OAI.NumberTheory.ExtendedRiemannHypothesis
