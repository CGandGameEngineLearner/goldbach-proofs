
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.FieldTheory.Finiteness

/-!
# Riemann–Roch over the rational function field

Divisors are arbitrary finite families of coefficients at the height-one primes
of k[t] together with the coefficient at infinity. Multiplication by a single
rational function clears the finite-place bounds. Its degree is computed at
infinity, giving an explicit polynomial model of the simultaneous valuation
inequalities, including degree -1 and all negative degrees.
-/

noncomputable section

namespace LanglandsAutomorphic.TateAndAdjoint.RationalCurve

open Polynomial IsDedekindDomain WithZero

variable (k : Type*) [Field k]

abbrev Place := HeightOneSpectrum k[X]

abbrev Divisor := (Place k →₀ ℤ) × ℤ

variable {k}

def primePoly (v : Place k) : k[X] := Submodule.IsPrincipal.generator v.asIdeal

theorem prime_span (v : Place k) : Ideal.span {primePoly v} = v.asIdeal :=
  Ideal.span_singleton_generator v.asIdeal

theorem prime_nonzero (v : Place k) : primePoly v ≠ 0 := by
  intro h
  apply v.ne_bot
  rw [← prime_span, h, Ideal.span_singleton_eq_bot]

def primeElement (v : Place k) := algebraMap k[X] (RatFunc k) (primePoly v)

theorem element_nonzero (v : Place k) : primeElement v ≠ 0 := by
  simp [primeElement, prime_nonzero v]

theorem valuation_at (v : Place k) :
    v.valuation (RatFunc k) (primeElement v) = exp (-1 : ℤ) := by
  rw [primeElement, HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_singleton (prime_nonzero v) (prime_span v).symm

theorem valuation_away {v w : Place k} (h : w ≠ v) :
    v.valuation (RatFunc k) (primeElement w) = 1 := by
  rw [primeElement, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro hw
  apply h
  apply HeightOneSpectrum.ext
  apply w.isMaximal.eq_of_le v.isMaximal.ne_top
  rw [← prime_span, Ideal.span_singleton_le_iff_mem]
  exact hw

def multiplier (E : Place k →₀ ℤ) : RatFunc k :=
  ∏ v ∈ E.support, primeElement v ^ E v

theorem multiplier_ne (E : Place k →₀ ℤ) : multiplier E ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ (element_nonzero v)

theorem valuation_multiplier (E : Place k →₀ ℤ) (v : Place k) :
    v.valuation (RatFunc k) (multiplier E) = exp (-E v) := by
  classical
  rw [multiplier, map_prod, Finset.prod_eq_single v]
  · rw [map_zpow₀, valuation_at, ← exp_zsmul, Int.zsmul_eq_mul, mul_neg_one]
  · intro w _ h
    rw [map_zpow₀, valuation_away h, one_zpow]
  · intro hv
    simp only [Finsupp.mem_support_iff, not_not] at hv
    rw [hv, zpow_zero, map_one]

theorem finite_bounds (E : Place k →₀ ℤ) (f : RatFunc k) :
    (∀ v : Place k, v.valuation (RatFunc k) f ≤ exp (E v)) ↔
      f * multiplier E ∈ (algebraMap k[X] (RatFunc k)).range := by
  have clear (v : Place k) : v.valuation (RatFunc k) (f * multiplier E) ≤ 1 ↔
      v.valuation (RatFunc k) f ≤ exp (E v) := by
    rw [map_mul, valuation_multiplier, exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ exp_pos, one_mul]
  constructor
  · intro h
    exact HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ fun v => (clear v).mpr (h v)
  · rintro ⟨p, hp⟩ v
    rw [← clear, ← hp]
    exact v.valuation_le_one _

def finiteDegree (E : Place k →₀ ℤ) : ℤ :=
  ∑ v ∈ E.support, E v * (primePoly v).natDegree

def degree (B : Divisor k) : ℤ := finiteDegree B.1 + B.2

theorem degree_surjective : Function.Surjective (degree (k := k)) := by
  intro n
  exact ⟨(0, n), by simp [degree, finiteDegree]⟩

theorem intDegree_multiplier (E : Place k →₀ ℤ) :
    (multiplier E).intDegree = finiteDegree E := by
  classical
  apply exp_injective
  rw [← RatFunc.inftyValuation_of_ne_zero k (multiplier_ne E),
    ← RatFunc.inftyValuation_apply, multiplier, map_prod, finiteDegree]
  induction E.support using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv, exp_add, ih, map_zpow₀,
      RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero k (element_nonzero v),
      primeElement, RatFunc.intDegree_polynomial, ← exp_zsmul, Int.zsmul_eq_mul]

def divide (E : Place k →₀ ℤ) : k[X] →ₗ[k] RatFunc k :=
  (LinearMap.mulRight k (multiplier E)⁻¹).comp
    (IsScalarTower.toAlgHom k k[X] (RatFunc k)).toLinearMap

theorem divide_mul (E : Place k →₀ ℤ) (p : k[X]) :
    divide E p * multiplier E = algebraMap k[X] (RatFunc k) p := by
  change algebraMap _ _ p * (multiplier E)⁻¹ * multiplier E = _
  rw [mul_assoc, inv_mul_cancel₀ (multiplier_ne E), mul_one]

theorem divide_injective (E : Place k →₀ ℤ) : Function.Injective (divide E) := by
  intro p q h
  apply RatFunc.algebraMap_injective k
  rw [← divide_mul E p, ← divide_mul E q, h]

/-- The image of the bounded polynomial model inside k(t). -/
def sections (B : Divisor k) : Submodule k (RatFunc k) :=
  (Polynomial.degreeLT k (degree B + 1).toNat).map (divide B.1)

theorem infinity_bound [DecidableEq (RatFunc k)] (B : Divisor k)
    (f : RatFunc k) (p : k[X]) (hp : algebraMap k[X] (RatFunc k) p = f * multiplier B.1) :
    p ∈ Polynomial.degreeLT k (degree B + 1).toNat ↔
      RatFunc.inftyValuation k f ≤ exp B.2 := by
  by_cases hf : f = 0
  · have hz : p = 0 := by
      apply RatFunc.algebraMap_injective k
      rw [hp, hf, zero_mul, map_zero]
    rw [hz, hf, map_zero]
    exact iff_of_true (Submodule.zero_mem _) (le_of_lt exp_pos)
  have hp' : p ≠ 0 := by
    intro he
    rw [he, map_zero] at hp
    exact mul_ne_zero hf (multiplier_ne B.1) hp.symm
  have hd := congrArg RatFunc.intDegree hp
  rw [RatFunc.intDegree_polynomial, RatFunc.intDegree_mul hf (multiplier_ne _),
    intDegree_multiplier] at hd
  rw [Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt hp',
    RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero k hf,
    exp_le_exp, degree]
  omega

/-- The polynomial image is exactly the subspace cut out by all local bounds. -/
theorem mem_sections_iff [DecidableEq (RatFunc k)] (B : Divisor k) (f : RatFunc k) :
    f ∈ sections B ↔ (∀ v : Place k, v.valuation (RatFunc k) f ≤ exp (B.1 v)) ∧
      RatFunc.inftyValuation k f ≤ exp B.2 := by
  rw [sections, Submodule.mem_map, finite_bounds]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, (divide_mul _ _).symm⟩, (infinity_bound B _ p (divide_mul _ _).symm).mp hp⟩
  · rintro ⟨⟨p, hp⟩, hi⟩
    refine ⟨p, (infinity_bound B f p hp).mpr hi, ?_⟩
    apply mul_right_cancel₀ (multiplier_ne B.1)
    rw [divide_mul, hp]

/-- A basis-equivalence with the space of the first max(deg B + 1, 0)
polynomial coefficients. -/
def coefficients (B : Divisor k) : sections B ≃ₗ[k] (Fin (degree B + 1).toNat → k) :=
  (Submodule.equivMapOfInjective _ (divide_injective _) _).symm.trans
    (Polynomial.degreeLTEquiv k _)

theorem dimension (B : Divisor k) :
    Module.finrank k (sections B) = (degree B + 1).toNat := by
  rw [(coefficients B).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- The divisor -2∞ corresponding to dt. -/
def canonical (k : Type*) [Field k] : Divisor k := (0, -2)

theorem degree_complement (B : Divisor k) :
    degree (canonical k - B) = -2 - degree B := by
  have h : finiteDegree (-B.1) = -finiteDegree B.1 := by
    simp [finiteDegree, Finset.sum_neg_distrib]
  simp only [degree, canonical, Prod.fst_sub, Prod.snd_sub, zero_sub, h]
  omega

theorem genus_zero : Module.finrank k (sections (canonical k)) = 0 := by
  rw [dimension]
  simp [degree, canonical, finiteDegree]

theorem riemann_roch (B : Divisor k) :
    (Module.finrank k (sections B) : ℤ) - Module.finrank k (sections (canonical k - B)) =
      degree B + 1 := by
  rw [dimension, dimension, degree_complement]
  omega

theorem count_sections [Fintype k] (B : Divisor k) :
    Nat.card (sections B) = Fintype.card k ^ (degree B + 1).toNat := by
  rw [Nat.card_congr (coefficients B).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

end LanglandsAutomorphic.TateAndAdjoint.RationalCurve
