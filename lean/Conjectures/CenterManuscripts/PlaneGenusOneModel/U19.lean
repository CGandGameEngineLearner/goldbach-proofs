import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U18

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Field.
-/
namespace X13
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

private theorem residueLarge {E : Type*} [Field E] [Fintype E] (x : E)
    (h : x^6 + 2*x^5 + x^4 + 2*x^3 + 6*x^2 + 4*x + 1 = 0) :
    3 < Fintype.card E := by
  have ht := Fintype.one_lt_card (α := E)
  have hp := FiniteField.pow_card x
  have hc := FiniteField.cast_card_eq_zero E
  by_contra! he
  apply one_ne_zero (α := E)
  rcases (show Fintype.card E = 2 ∨ Fintype.card E = 3 by omega) with h2 | h3
  · rw [h2] at hp hc
    norm_num only [Nat.cast_ofNat] at hc
    linear_combination h + (x^4+x^3)*hp - (x^6+x^5+x^3+3*x^2+2*x)*hc
  · rw [h3] at hp hc
    norm_num only [Nat.cast_ofNat] at hc
    linear_combination (-x^2-x+1)*h + (x^5+x^2+x)*hp + (x^7+x^6+2*x^4+3*x^3-x)*hc

theorem principal (hmin : minpoly ℚ (θ : K) = F) (hd : Module.finrank ℚ K = 6) :
    IsPrincipalIdealRing (𝓞 K) := by
  classical
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p _ hp P hP hle
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have he := Ideal.pow_inertiaDeg p P
  rw [Ideal.absNorm_eq_natCard] at he
  have hpos : 0 < Nat.card (𝓞 K ⧸ P) := he ▸ pow_pos hp.pos _
  haveI : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero hpos.ne'
  haveI : P.IsMaximal :=
    Ideal.Quotient.maximal_of_isField P (Finite.isField_of_domain (𝓞 K ⧸ P))
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hsmall : Fintype.card (𝓞 K ⧸ P) ≤ 3 := by
    rw [← Nat.card_eq_fintype_card, ← he]
    exact hle.trans (minkowski_small hmin hd)
  have hf := congrArg (Ideal.Quotient.mk P) (sextic_eq hmin)
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one, map_zero] at hf
  exact ((residueLarge _ hf).not_ge hsmall).elim

end X13
