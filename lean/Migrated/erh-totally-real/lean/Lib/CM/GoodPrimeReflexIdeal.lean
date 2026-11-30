import Lib.CM.GoodPrimeTypeNorm
import Lib.CM.ReflexIdealTower

/-! # The valuation of the reflex norm of a prime of the reflex field

Descend the Shimura–Taniyama type counts from a prime of the normal closure.
A residue degree of the normal closure cancels; no splitting in the normal
closure of the prime of the reflex field is needed. -/

noncomputable section
open NumberField IsDedekindDomain FractionalIdeal
open scoped Classical nonZeroDivisors

namespace New.CMTypeNorm

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

/-- A finite prime as a nonzero fractional ideal. -/
def primeDivisor (P : FinPlace K) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FractionalIdeal.mk0 K ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩

theorem relativeDivisorNorm_prime (φ : E →+* K) (P : FinPlace K) :
    CMType.relativeDivisorNorm φ (primeDivisor P) =
      (primeDivisor (FinPlace.comap φ P)) ^
        (P.asIdeal.inertiaDeg ℤ / (FinPlace.comap φ P).asIdeal.inertiaDeg ℤ) := by
  apply Units.ext
  rw [primeDivisor, CMType.relativeDivisorNorm_integral, Units.val_pow_eq_pow_val,
    primeDivisor, FractionalIdeal.coe_mk0]
  change (CMType.idealNormAlong φ P.asIdeal : FractionalIdeal (𝓞 E)⁰ E) = _
  rw [normAlong_prime, FractionalIdeal.coeIdeal_pow]

/-- The two residue degrees on a nonempty marked fibre multiply in the tower. -/
private theorem scale_mul_typeCount {I : Type} [Fintype I] (φ : I → E →+* K)
    (P : FinPlace K) (w : FinPlace E) :
    w.asIdeal.inertiaDeg ℤ * multiplicity w.asIdeal (typeNorm φ P.asIdeal) =
      P.asIdeal.inertiaDeg ℤ * typeCount φ P w := by
  rw [multiplicity_typeNorm, ← Nat.mul_assoc]
  by_cases h : ∃ i, FinPlace.comap (φ i) P = w
  · obtain ⟨i, rfl⟩ := h
    let := (φ i).toAlgebra
    have ht := Ideal.inertiaDeg_tower (R := ℤ) (P.below E).asIdeal P.asIdeal
    have hdiv : (FinPlace.comap (φ i) P).asIdeal.inertiaDeg ℤ ∣ P.asIdeal.inertiaDeg ℤ :=
      ⟨_, ht⟩
    rw [Nat.mul_div_cancel' hdiv]
  · simp only [show typeCount φ P w = 0 by simp [typeCount, not_exists.mp h], Nat.mul_zero]

variable (E : Type) [Field E] [CMType E] (b : E →ₐ[ℚ] galoisClosureC E)
local notation "L" => galoisClosureC E
local notation "Eref" => CMType.reflexField E

/-- The exponent of the reflex norm of the actual prime below P is determined without
dividing the closure norm or extracting an ideal root. -/
theorem reflex_prime_count (P : FinPlace L) (w : FinPlace E) :
    let r := FinPlace.comap (algebraMap Eref L) P
    (w.asIdeal.inertiaDeg ℤ : ℤ) * count E w (CMType.reflexIdealNorm E b (primeDivisor r)).val =
      (r.asIdeal.inertiaDeg ℤ : ℤ) * typeCount (CMType.normalMark E) P w := by
  let r := FinPlace.comap (algebraMap Eref L) P
  let t := P.asIdeal.inertiaDeg ℤ / r.asIdeal.inertiaDeg ℤ
  have ht : r.asIdeal.inertiaDeg ℤ * t = P.asIdeal.inertiaDeg ℤ :=
    Nat.mul_div_cancel' ⟨_, Ideal.inertiaDeg_tower (R := ℤ) (P.below Eref).asIdeal P.asIdeal⟩
  have htpos : t ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at ht
    exact (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne' ht.symm
  have he := CMType.reflexIdealNorm_relativeNorm E b
    (⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ : (Ideal (𝓞 L))⁰)
  change (CMType.reflexIdealNorm E b (CMType.relativeDivisorNorm (algebraMap Eref L)
    (primeDivisor P))).val = (typeNorm (CMType.normalMark E) P.asIdeal : FractionalIdeal (𝓞 E)⁰ E) at he
  rw [relativeDivisorNorm_prime, map_pow, Units.val_pow_eq_pow_val] at he
  have hn : typeNorm (CMType.normalMark E) P.asIdeal ≠ 0 := by
    intro hz
    have hc := absNorm_typeNorm (CMType.normalMark E) P.asIdeal
    rw [hz, map_zero] at hc
    exact (pow_ne_zero _ P.q_ne_zero) hc.symm
  have hc := congrArg (count E w) he
  rw [count_pow, count_coeIdeal _ _ hn, Ideal.count_associates_factors_eq hn w.isPrime w.ne_bot,
    w.count_normalizedFactors_eq_multiplicity hn] at hc
  let c := count E w (CMType.reflexIdealNorm E b (primeDivisor r)).val
  change (t : ℤ) * c = _ at hc
  change _ * c = _
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr htpos)
  have hs := congrArg ((↑) : ℕ → ℤ) (scale_mul_typeCount (CMType.normalMark E) P w)
  push_cast at hs
  rw [← ht] at hs
  push_cast at hs
  linear_combination (w.asIdeal.inertiaDeg ℤ : ℤ) * hc + hs

end New.CMTypeNorm
