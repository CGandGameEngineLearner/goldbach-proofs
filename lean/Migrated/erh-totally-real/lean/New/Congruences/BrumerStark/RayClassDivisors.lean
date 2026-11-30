import New.Congruences.BrumerStark.SelmerModule
import New.Congruences.BrumerStark.ExtDual
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# The ray class group as divisors modulo principal divisors

Node M6 of `erh/designs/brumer-stark-dependency-map-erh-11.md` (Lemma 3.1 of Dasgupta–Kakde), for
`ERH.DasguptaKakdeOddInput`. For a number field `H` and a finite set `S'` of primes (the primes
above the smoothing set `Σ′`):

* `New.BrumerStark.divMap H S'`: the divisor `(ord_w α)_w` of an element `α ∈ H_{Σ′}^×`, a finitely
  supported family of integers;
* `New.BrumerStark.divisorsOff H S'`: the divisors prime to `S'` (the group `I_{Σ′}(H)` of the
  source, written additively), which contains the principal divisors (`divMap_mem_divisorsOff`);
* `New.BrumerStark.exists_exponent`: a positive integer `n` with `n • d` principal for every
  divisor `d` prime to `S'` (the ray class group `Cl^{Σ′}(H) = I_{Σ′}(H) / P_{Σ′}(H)` has finite
  exponent): `n = h · ∏_{w ∈ S'} (N w - 1)`, `h` the class number.
-/

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace New.BrumerStark

variable (H : Type*) [Field H] [NumberField H]

/-- The divisor of an element of `H_{Σ′}^×`. -/
noncomputable def divMap (S' : Set (HeightOneSpectrum (𝓞 H))) :
    Additive (smoothUnits H S') →+ (HeightOneSpectrum (𝓞 H) →₀ ℤ) where
  toFun α := Finsupp.ofSupportFinite
    (fun w ↦ ordAt H w (Additive.ofMul ((Additive.toMul α : smoothUnits H S') : Hˣ)))
    (finite_ordAt_ne_zero _)
  map_zero' := by
    ext w
    simp [Finsupp.ofSupportFinite_coe]
  map_add' α β := by
    ext w
    simp only [Finsupp.coe_add, Pi.add_apply]
    exact map_add (ordAt H w) _ _

variable {H}

lemma divMap_apply (S' : Set (HeightOneSpectrum (𝓞 H))) (α : smoothUnits H S')
    (w : HeightOneSpectrum (𝓞 H)) :
    divMap H S' (Additive.ofMul α) w = ordAt H w (Additive.ofMul (α : Hˣ)) := rfl

variable (H) in
/-- The divisors prime to `S'`. -/
def divisorsOff (S' : Set (HeightOneSpectrum (𝓞 H))) :
    AddSubgroup (HeightOneSpectrum (𝓞 H) →₀ ℤ) where
  carrier := {d | ∀ w ∈ S', d w = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hd he w hw ↦ by rw [Finsupp.add_apply, hd w hw, he w hw, add_zero]
  neg_mem' := fun hd w hw ↦ by rw [Finsupp.neg_apply, hd w hw, neg_zero]

/-- An element of `H_{Σ′}^×` is a unit at the primes of `S'`. -/
lemma ordAt_eq_zero_of_mem {S' : Set (HeightOneSpectrum (𝓞 H))} (α : smoothUnits H S')
    {w : HeightOneSpectrum (𝓞 H)} (hw : w ∈ S') : ordAt H w (Additive.ofMul (α : Hˣ)) = 0 := by
  rw [ordAt_eq_zero_iff]
  have := Valuation.map_add_eq_of_lt_left (w.valuation H) (x := (1 : H))
    (y := ((α : Hˣ) : H) - 1) (by simpa using α.2 w hw)
  simpa using this

lemma divMap_mem_divisorsOff (S' : Set (HeightOneSpectrum (𝓞 H)))
    (α : Additive (smoothUnits H S')) : divMap H S' α ∈ divisorsOff H S' :=
  fun _ hw ↦ ordAt_eq_zero_of_mem (Additive.toMul α) hw

/-- The order at `w` of a generator of `w ^ h` is exactly `h`. -/
lemma ordAt_of_pow_eq_span {w : HeightOneSpectrum (𝓞 H)} {β : 𝓞 H} {h : ℕ}
    (hβ : w.asIdeal ^ h = Ideal.span {β}) (hβ0 : (algebraMap (𝓞 H) H) β ≠ 0) :
    ordAt H w (Additive.ofMul (Units.mk0 ((algebraMap (𝓞 H) H) β) hβ0)) = h := by
  have hβne : β ≠ 0 := fun h0 ↦ hβ0 (by rw [h0, map_zero])
  have hmem : β ∈ w.asIdeal ^ h := hβ ▸ Ideal.mem_span_singleton_self β
  have hnot : β ∉ w.asIdeal ^ (h + 1) := by
    intro hm
    have h1 : w.asIdeal ^ h ≤ w.asIdeal ^ (h + 1) := by
      rw [hβ]
      exact (Ideal.span_singleton_le_iff_mem _).2 hm
    have := w.isPrime
    exact absurd h1 (not_le_of_gt (Ideal.pow_succ_lt_pow w.ne_bot h))
  have hval : w.intValuation β = WithZero.exp (-(h : ℤ)) := by
    have k1 := (w.intValuation_le_pow_iff_mem β h).2 hmem
    have k2 := mt (w.intValuation_le_pow_iff_mem β (h + 1)).1 hnot
    simp only [HeightOneSpectrum.intValuation_def, hβne, ↓reduceIte] at k1 k2 ⊢
    rw [WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le] at k1 k2
    have : (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {β})).factors = h := by
      omega
    rw [this]
  have h1 : ordAt H w (Additive.ofMul (Units.mk0 ((algebraMap (𝓞 H) H) β) hβ0)) =
      -Multiplicative.toAdd (w.valuationOfNeZero (Units.mk0 ((algebraMap (𝓞 H) H) β) hβ0)) := rfl
  have h2 : w.valuationOfNeZero (Units.mk0 ((algebraMap (𝓞 H) H) β) hβ0) =
      Multiplicative.ofAdd (-(h : ℤ)) := by
    apply WithZero.coe_injective
    rw [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
      HeightOneSpectrum.valuation_of_algebraMap, hval]
    rfl
  rw [h1, h2, toAdd_ofAdd, neg_neg]

/-- **The ray class group has finite exponent**: there is a positive integer `n` such that `n • d`
is the divisor of an element of `H_{Σ′}^×` for every divisor `d` prime to the finite set `S'`. -/
theorem exists_exponent {S' : Set (HeightOneSpectrum (𝓞 H))} (hS' : S'.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ d ∈ divisorsOff H S',
      ∃ α : Additive (smoothUnits H S'), divMap H S' α = n • d := by
  classical
  set h : ℕ := Fintype.card (ClassGroup (𝓞 H)) with hh
  have hpos : 0 < h := Fintype.card_pos
  -- an exponent killing the unit groups of the residue fields of the primes of `S'`
  have hk : ∀ w' : HeightOneSpectrum (𝓞 H), ∃ k : ℕ, 0 < k ∧
      ∀ β : 𝓞 H, β ∉ w'.asIdeal → β ^ k - 1 ∈ w'.asIdeal := by
    intro w'
    have := w'.isMaximal
    let _ := Ideal.Quotient.field w'.asIdeal
    have : Finite (𝓞 H ⧸ w'.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w'.ne_bot
    let _ := Fintype.ofFinite (𝓞 H ⧸ w'.asIdeal)
    refine ⟨Fintype.card (𝓞 H ⧸ w'.asIdeal) - 1, Nat.sub_pos_of_lt Fintype.one_lt_card,
      fun β hβ ↦ ?_⟩
    have hne0 : Ideal.Quotient.mk w'.asIdeal β ≠ 0 :=
      fun h0 ↦ hβ (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    have h1 := FiniteField.pow_card_sub_one_eq_one _ hne0
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h1, map_one, sub_self]
  choose k hk0 hk1 using hk
  set K : ℕ := ∏ w' ∈ hS'.toFinset, k w' with hK
  have hKpos : 0 < K := Finset.prod_pos fun w' _ ↦ hk0 w'
  -- one prime
  have key : ∀ w : HeightOneSpectrum (𝓞 H), w ∉ S' → ∃ α : Additive (smoothUnits H S'),
      divMap H S' α = (h * K) • Finsupp.single w (1 : ℤ) := by
    intro w hw
    have hw0 : w.asIdeal ∈ (Ideal (𝓞 H))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 w.ne_bot
    have hpow0 : w.asIdeal ^ h ∈ (Ideal (𝓞 H))⁰ :=
      mem_nonZeroDivisors_iff_ne_zero.2 (pow_ne_zero _ w.ne_bot)
    have hprin : (w.asIdeal ^ h).IsPrincipal := by
      rw [← ClassGroup.mk0_eq_one_iff hpow0]
      have : (⟨w.asIdeal ^ h, hpow0⟩ : (Ideal (𝓞 H))⁰) = ⟨w.asIdeal, hw0⟩ ^ h := rfl
      rw [this, map_pow, hh, pow_card_eq_one]
    obtain ⟨β, hβ⟩ := hprin.principal
    have hβ' : w.asIdeal ^ h = Ideal.span {β} := hβ
    have hβne : β ≠ 0 := by
      rintro rfl
      rw [Ideal.span_singleton_eq_bot.2 rfl] at hβ'
      exact pow_ne_zero _ w.ne_bot hβ'
    have hβ0 : (algebraMap (𝓞 H) H) β ≠ 0 := by simpa using hβne
    have hβw' : ∀ w' : HeightOneSpectrum (𝓞 H), w' ≠ w → β ∉ w'.asIdeal := by
      intro w' hne hmem
      have h1 : w'.asIdeal ∣ w.asIdeal ^ h := by
        rw [hβ']
        exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem)
      have h2 : w'.asIdeal ∣ w.asIdeal :=
        (Ideal.prime_of_isPrime w'.ne_bot w'.isPrime).dvd_of_dvd_pow h1
      exact hne (HeightOneSpectrum.ext
        (w.isMaximal.eq_of_le w'.isPrime.ne_top (Ideal.dvd_iff_le.1 h2)).symm)
    -- the unit `β` and its power `β ^ K`
    set u : Hˣ := Units.mk0 ((algebraMap (𝓞 H) H) β) hβ0 with hu
    have huK : u ^ K ∈ smoothUnits H S' := by
      intro w' hw'
      have hne : w' ≠ w := by
        rintro rfl
        exact hw hw'
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem k ((Set.Finite.mem_toFinset _).2 hw')
      have h1 := hk1 w' β (hβw' w' hne)
      have h2 : β ^ K - 1 ∈ w'.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, map_pow] at h1 ⊢
        rw [hK, hc, pow_mul, h1, one_pow]
      have e : ((u ^ K : Hˣ) : H) - 1 = (algebraMap (𝓞 H) H) (β ^ K - 1) := by
        rw [Units.val_pow_eq_pow_val, hu, Units.val_mk0, map_sub, map_pow, map_one]
      rw [e]
      exact (w'.valuation_lt_one_iff_mem _).2 h2
    refine ⟨Additive.ofMul ⟨u ^ K, huK⟩, Finsupp.ext fun w' ↦ ?_⟩
    rw [divMap_apply]
    change ordAt H w' (Additive.ofMul (u ^ K)) = ((h * K) • Finsupp.single w (1 : ℤ)) w'
    have hpowK : ordAt H w' (Additive.ofMul (u ^ K)) = K • ordAt H w' (Additive.ofMul u) :=
      map_nsmul (ordAt H w') K (Additive.ofMul u)
    rw [hpowK, Finsupp.smul_apply]
    by_cases hne : w' = w
    · subst hne
      rw [hu, ordAt_of_pow_eq_span hβ' hβ0, Finsupp.single_eq_same]
      simp only [nsmul_eq_mul, mul_one]
      push_cast
      ring
    · have h0 : ordAt H w' (Additive.ofMul u) = 0 := by
        rw [ordAt_eq_zero_iff, hu, Units.val_mk0]
        exact w'.valuation_eq_one_iff_notMem.2 (hβw' w' hne)
      rw [h0, Finsupp.single_eq_of_ne hne]
      simp
  choose! a ha using key
  refine ⟨h * K, Nat.mul_pos hpos hKpos, fun d hd ↦ ?_⟩
  refine ⟨∑ w ∈ d.support, d w • a w, ?_⟩
  rw [map_sum]
  have hsupp : ∀ w ∈ d.support, w ∉ S' := fun w hw hwS ↦ (Finsupp.mem_support_iff.1 hw) (hd w hwS)
  have h1 : ∑ w ∈ d.support, divMap H S' (d w • a w) =
      ∑ w ∈ d.support, (h * K) • Finsupp.single w (d w) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [map_zsmul, ha w (hsupp w hw), smul_comm, ← Finsupp.smul_single_one w (d w)]
  rw [h1, ← Finset.smul_sum]
  congr 1
  exact Finsupp.sum_single d

end New.BrumerStark
