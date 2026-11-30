import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Selmer module of Burns–Kurihara–Sano

For the cited input `ERH.DasguptaKakdeOddInput` (`New/Congruences/FirstOrder/OddClasses.lean`,
`StrongBrumerStarkStatement`): node M1 of the dependency map
`erh/designs/brumer-stark-dependency-map-erh-11.md` (next consumer: S1, the keystone theorem
`Fitt (Sel_Σ^Σ′(H)⁻_ℓ) = (Θ^#)` of Dasgupta–Kakde, Ann. of Math. 197 (2023), Theorem 3.3).

Let `H` be a number field and `S`, `S'` two sets of finite primes of `H` (in the source: the primes
above the finite places of the depletion set `Σ` and of the smoothing set `Σ′`). Following
§3.1 of the source:

* `New.BrumerStark.ordAt H w : Additive Hˣ →+ ℤ` is the order at the prime `w`;
* `New.BrumerStark.smoothUnits H S'` is `H_{Σ′}^×`, the `x ∈ Hˣ` with `ord_w (x - 1) > 0` for
  all `w ∈ S'`;
* `New.BrumerStark.ordSum H S'` sends a family of integers `(x_w)` to the functional
  `∑ x_w • ord_w` on `H_{Σ′}^×`; `divisorFunctionals H S S'` is the image of the families
  vanishing on `S ∪ S'`;
* `New.BrumerStark.Sel H S S'` is `Hom_ℤ(H_{Σ′}^×, ℤ) / ∏_{w ∉ S ∪ S'} ℤ` (display (3) of the
  source, `Sel_Σ^{Σ′}(H)`);
* `Sel.shrink`, `Sel.shrink_surjective`, `Sel.ker_shrink`: for `Σ₀ ⊆ Σ` the sequence
  `Y_{H, Σ ∖ Σ₀} → Sel_Σ^{Σ′}(H) → Sel_{Σ₀}^{Σ′}(H) → 0` is exact (the sequence in the proof of
  Lemma 3.1 of the source);
* `eq_zero_of_ordSum_mem_divisorFunctionals`: for a finite `Σ′` the sequence is also exact on the
  left (`exists_smoothUnit_supported`: every prime outside `Σ′` carries an element of `H_{Σ′}^×`
  supported at it).

The archimedean places, which the source puts in `Σ`, do not occur in the definition.
-/

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace New.BrumerStark

variable (H : Type*) [Field H] [NumberField H]

/-- The order of a nonzero element at a finite prime. -/
noncomputable def ordAt (w : HeightOneSpectrum (𝓞 H)) : Additive Hˣ →+ ℤ :=
  -((AddEquiv.additiveMultiplicative ℤ).toAddMonoidHom.comp
    (MonoidHom.toAdditive (w.valuationOfNeZero (K := H))))

variable {H}

lemma ordAt_eq_zero_iff (w : HeightOneSpectrum (𝓞 H)) (x : Hˣ) :
    ordAt H w (Additive.ofMul x) = 0 ↔ w.valuation H (x : H) = 1 := by
  have h1 : ordAt H w (Additive.ofMul x) = -Multiplicative.toAdd (w.valuationOfNeZero x) := rfl
  rw [h1, neg_eq_zero, ← w.valuationOfNeZero_eq x]
  constructor
  · intro h
    have : w.valuationOfNeZero x = 1 := by
      rw [← ofAdd_toAdd (w.valuationOfNeZero x), h, ofAdd_zero]
    rw [this]
    rfl
  · intro h
    have : w.valuationOfNeZero x = 1 := WithZero.coe_inj.1 h
    rw [this, toAdd_one]

/-- A nonzero element has order zero at all but finitely many primes. -/
lemma finite_ordAt_ne_zero (x : Hˣ) :
    {w : HeightOneSpectrum (𝓞 H) | ordAt H w (Additive.ofMul x) ≠ 0}.Finite := by
  have h1 := HeightOneSpectrum.Support.finite (𝓞 H) (x : H)
  have h2 := HeightOneSpectrum.Support.finite (𝓞 H) ((x⁻¹ : Hˣ) : H)
  refine (h1.union h2).subset fun w hw ↦ ?_
  have hne : w.valuation H (x : H) ≠ 1 := fun h ↦ hw ((ordAt_eq_zero_iff w x).2 h)
  rcases lt_or_gt_of_ne hne with h | h
  · right
    change 1 < w.valuation H ((x⁻¹ : Hˣ) : H)
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 x.ne_zero))).2 h
  · left
    exact h

variable (H)

/-- `H_{Σ′}^×`: the nonzero elements congruent to `1` at the primes of `S'`. -/
def smoothUnits (S' : Set (HeightOneSpectrum (𝓞 H))) : Subgroup Hˣ where
  carrier := {x | ∀ w ∈ S', w.valuation H ((x : H) - 1) < 1}
  one_mem' := fun w _ ↦ by simp
  mul_mem' := by
    intro x y hx hy w hw
    have e : ((x * y : Hˣ) : H) - 1 = (x : H) * ((y : H) - 1) + ((x : H) - 1) := by
      push_cast
      ring
    have hx1 : w.valuation H (x : H) = 1 := by
      have := Valuation.map_add_eq_of_lt_left (w.valuation H) (x := (1 : H)) (y := (x : H) - 1)
        (by simpa using hx w hw)
      simpa using this
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ (hx w hw))
    rw [map_mul, hx1, one_mul]
    exact hy w hw
  inv_mem' := by
    intro x hx w hw
    have hx1 : w.valuation H (x : H) = 1 := by
      have := Valuation.map_add_eq_of_lt_left (w.valuation H) (x := (1 : H)) (y := (x : H) - 1)
        (by simpa using hx w hw)
      simpa using this
    have e : ((x⁻¹ : Hˣ) : H) - 1 = -((x⁻¹ : Hˣ) : H) * ((x : H) - 1) := by
      rw [neg_mul, mul_sub, Units.inv_mul, mul_one]
      ring
    rw [e, map_mul, Valuation.map_neg, Units.val_inv_eq_inv_val, map_inv₀, hx1, inv_one, one_mul]
    exact hx w hw

/-- The families of integers indexed by the primes of `H` that vanish on a set of primes. -/
def vanishingOn (A : Set (HeightOneSpectrum (𝓞 H))) : AddSubgroup (HeightOneSpectrum (𝓞 H) → ℤ) where
  carrier := {x | ∀ w ∈ A, x w = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hx hy w hw ↦ by rw [Pi.add_apply, hx w hw, hy w hw, add_zero]
  neg_mem' := fun hx w hw ↦ by rw [Pi.neg_apply, hx w hw, neg_zero]

omit [NumberField H] in
lemma vanishingOn_anti {A B : Set (HeightOneSpectrum (𝓞 H))} (h : A ⊆ B) :
    vanishingOn H B ≤ vanishingOn H A := fun _ hx w hw ↦ hx w (h hw)

/-- The functional `∑ x_w • ord_w` on `H_{Σ′}^×` attached to a family of integers indexed by the
primes of `H` (a finite sum at every element). -/
noncomputable def ordSum (S' : Set (HeightOneSpectrum (𝓞 H))) :
    (HeightOneSpectrum (𝓞 H) → ℤ) →+ (Additive (smoothUnits H S') →+ ℤ) where
  toFun x :=
    { toFun := fun α ↦ ∑ᶠ w : HeightOneSpectrum (𝓞 H),
        x w * ordAt H w (Additive.ofMul ((Additive.toMul α : smoothUnits H S') : Hˣ))
      map_zero' := by simp
      map_add' := by
        intro α β
        have hfin : ∀ γ : Additive (smoothUnits H S'),
            (Function.support fun w : HeightOneSpectrum (𝓞 H) ↦
              x w * ordAt H w (Additive.ofMul ((Additive.toMul γ : smoothUnits H S') : Hˣ))).Finite := by
          intro γ
          refine (finite_ordAt_ne_zero ((Additive.toMul γ : smoothUnits H S') : Hˣ)).subset
            fun w hw ↦ ?_
          exact fun h0 ↦ hw (by simp [h0])
        rw [← finsum_add_distrib (hfin α) (hfin β)]
        refine finsum_congr fun w ↦ ?_
        rw [← mul_add]
        congr 1
        exact map_add (ordAt H w) _ _ }
  map_zero' := by
    ext α
    simp
  map_add' := by
    intro x y
    refine AddMonoidHom.ext fun α ↦ ?_
    have hfin : ∀ z : HeightOneSpectrum (𝓞 H) → ℤ,
        (Function.support fun w : HeightOneSpectrum (𝓞 H) ↦
          z w * ordAt H w (Additive.ofMul ((Additive.toMul α : smoothUnits H S') : Hˣ))).Finite := by
      intro z
      refine (finite_ordAt_ne_zero ((Additive.toMul α : smoothUnits H S') : Hˣ)).subset
        fun w hw ↦ ?_
      exact fun h0 ↦ hw (by simp [h0])
    change ∑ᶠ w, (x + y) w * _ = (∑ᶠ w, x w * _) + ∑ᶠ w, y w * _
    rw [← finsum_add_distrib (hfin x) (hfin y)]
    exact finsum_congr fun w ↦ by rw [Pi.add_apply, add_mul]

/-- The functionals `∑ x_w • ord_w` with `x` vanishing on `S ∪ S'`: the image of
`∏_{w ∉ Σ_H ∪ Σ′_H} ℤ` in `Hom_ℤ(H_{Σ′}^×, ℤ)`. -/
noncomputable def divisorFunctionals (S S' : Set (HeightOneSpectrum (𝓞 H))) :
    AddSubgroup (Additive (smoothUnits H S') →+ ℤ) :=
  (vanishingOn H (S ∪ S')).map (ordSum H S')

/-- **The Selmer module of Burns–Kurihara–Sano**, `Sel_Σ^{Σ′}(H)`:
`Hom_ℤ(H_{Σ′}^×, ℤ)` modulo the functionals `∑ x_w • ord_w`, `w ∉ Σ_H ∪ Σ′_H`. -/
def Sel (S S' : Set (HeightOneSpectrum (𝓞 H))) : Type _ :=
  (Additive (smoothUnits H S') →+ ℤ) ⧸ divisorFunctionals H S S'

noncomputable instance (S S' : Set (HeightOneSpectrum (𝓞 H))) : AddCommGroup (Sel H S S') :=
  inferInstanceAs (AddCommGroup ((Additive (smoothUnits H S') →+ ℤ) ⧸ divisorFunctionals H S S'))

/-- The class in the Selmer module of a functional on `H_{Σ′}^×`. -/
noncomputable def Sel.mk (S S' : Set (HeightOneSpectrum (𝓞 H))) :
    (Additive (smoothUnits H S') →+ ℤ) →+ Sel H S S' :=
  QuotientAddGroup.mk' (divisorFunctionals H S S')

variable {H}

lemma Sel.mk_surjective (S S' : Set (HeightOneSpectrum (𝓞 H))) :
    Function.Surjective (Sel.mk H S S') :=
  QuotientAddGroup.mk'_surjective _

lemma divisorFunctionals_anti {S₀ S : Set (HeightOneSpectrum (𝓞 H))} (h : S₀ ⊆ S)
    (S' : Set (HeightOneSpectrum (𝓞 H))) :
    divisorFunctionals H S S' ≤ divisorFunctionals H S₀ S' :=
  AddSubgroup.map_mono (vanishingOn_anti H (Set.union_subset_union_left S' h))

/-- **Shrinking the depletion set**: the surjection `Sel_Σ^{Σ′}(H) → Sel_{Σ₀}^{Σ′}(H)` for
`Σ₀ ⊆ Σ` (the second arrow of the first sequence in the proof of Lemma 3.1 of the source). -/
noncomputable def Sel.shrink {S₀ S : Set (HeightOneSpectrum (𝓞 H))} (h : S₀ ⊆ S)
    (S' : Set (HeightOneSpectrum (𝓞 H))) : Sel H S S' →+ Sel H S₀ S' :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (divisorFunctionals_anti h S')

lemma Sel.shrink_mk {S₀ S : Set (HeightOneSpectrum (𝓞 H))} (h : S₀ ⊆ S)
    (S' : Set (HeightOneSpectrum (𝓞 H))) (φ : Additive (smoothUnits H S') →+ ℤ) :
    Sel.shrink h S' (Sel.mk H S S' φ) = Sel.mk H S₀ S' φ := rfl

lemma Sel.shrink_surjective {S₀ S : Set (HeightOneSpectrum (𝓞 H))} (h : S₀ ⊆ S)
    (S' : Set (HeightOneSpectrum (𝓞 H))) : Function.Surjective (Sel.shrink h S') := by
  intro y
  obtain ⟨φ, rfl⟩ := Sel.mk_surjective S₀ S' y
  exact ⟨Sel.mk H S S' φ, rfl⟩

/-- **The kernel of the shrinking map** is the image of the families supported on the primes of
`Σ` that are not in `Σ₀ ∪ Σ′` (the free module `Y_{H, Σ ∖ Σ₀}` on those primes, mapped by
`w ↦ ord_w`): exactness in the middle of `Y_{H, Σ ∖ Σ₀} → Sel_Σ^{Σ′}(H) → Sel_{Σ₀}^{Σ′}(H) → 0`. -/
theorem Sel.ker_shrink {S₀ S : Set (HeightOneSpectrum (𝓞 H))} (h : S₀ ⊆ S)
    (S' : Set (HeightOneSpectrum (𝓞 H))) :
    (Sel.shrink h S').ker =
      ((vanishingOn H (S₀ ∪ S')).map (ordSum H S')).map (Sel.mk H S S') := by
  ext y
  obtain ⟨φ, rfl⟩ := Sel.mk_surjective S S' y
  rw [AddMonoidHom.mem_ker, Sel.shrink_mk]
  constructor
  · intro h0
    have : φ ∈ divisorFunctionals H S₀ S' := (QuotientAddGroup.eq_zero_iff φ).1 h0
    exact ⟨φ, this, rfl⟩
  · rintro ⟨ψ, hψ, hψφ⟩
    have h1 : Sel.mk H S₀ S' ψ = 0 := (QuotientAddGroup.eq_zero_iff ψ).2 hψ
    have h2 : Sel.shrink h S' (Sel.mk H S S' ψ) = Sel.shrink h S' (Sel.mk H S S' φ) := by
      rw [hψφ]
    rw [Sel.shrink_mk, Sel.shrink_mk, h1] at h2
    exact h2.symm

/-! ### Injectivity on the left -/

/-- A prime outside a finite set `S'` carries an element of `H_{Σ′}^×` supported at it: some
power of the prime is principal (finiteness of the class group), and a power of a generator is
congruent to `1` at the primes of `S'` (finiteness of their residue fields). -/
lemma exists_smoothUnit_supported {S' : Set (HeightOneSpectrum (𝓞 H))} (hS' : S'.Finite)
    {w : HeightOneSpectrum (𝓞 H)} (hw : w ∉ S') :
    ∃ α : smoothUnits H S', ordAt H w (Additive.ofMul (α : Hˣ)) ≠ 0 ∧
      ∀ w' : HeightOneSpectrum (𝓞 H), w' ≠ w → ordAt H w' (Additive.ofMul (α : Hˣ)) = 0 := by
  classical
  set h : ℕ := Fintype.card (ClassGroup (𝓞 H)) with hh
  have hpos : 0 < h := Fintype.card_pos
  have hw0 : w.asIdeal ∈ (Ideal (𝓞 H))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 w.ne_bot
  have hpow0 : w.asIdeal ^ h ∈ (Ideal (𝓞 H))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.2 (pow_ne_zero _ w.ne_bot)
  have hprin : (w.asIdeal ^ h).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff hpow0]
    have : (⟨w.asIdeal ^ h, hpow0⟩ : (Ideal (𝓞 H))⁰) = ⟨w.asIdeal, hw0⟩ ^ h := rfl
    rw [this, map_pow, hh, pow_card_eq_one]
  obtain ⟨β, hβ⟩ := hprin.principal
  have hβ' : w.asIdeal ^ h = Ideal.span {β} := hβ
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl] at hβ'
    exact pow_ne_zero _ w.ne_bot hβ'
  have hβw : β ∈ w.asIdeal :=
    Ideal.pow_le_self hpos.ne' (hβ' ▸ Ideal.mem_span_singleton_self β)
  have hβw' : ∀ w' : HeightOneSpectrum (𝓞 H), w' ≠ w → β ∉ w'.asIdeal := by
    intro w' hne hmem
    have h1 : w'.asIdeal ∣ w.asIdeal ^ h := by
      rw [hβ']
      exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem)
    have h2 : w'.asIdeal ∣ w.asIdeal :=
      (Ideal.prime_of_isPrime w'.ne_bot w'.isPrime).dvd_of_dvd_pow h1
    have h3 : w.asIdeal ≤ w'.asIdeal := Ideal.dvd_iff_le.1 h2
    exact hne (HeightOneSpectrum.ext (w.isMaximal.eq_of_le w'.isPrime.ne_top h3).symm)
  have hk : ∀ w' : HeightOneSpectrum (𝓞 H), w' ≠ w → ∃ k : ℕ, 0 < k ∧ β ^ k - 1 ∈ w'.asIdeal := by
    intro w' hne
    have := w'.isMaximal
    let _ := Ideal.Quotient.field w'.asIdeal
    have : Finite (𝓞 H ⧸ w'.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w'.ne_bot
    let _ := Fintype.ofFinite (𝓞 H ⧸ w'.asIdeal)
    have hne0 : Ideal.Quotient.mk w'.asIdeal β ≠ 0 :=
      fun h0 ↦ hβw' w' hne (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    have h1 := FiniteField.pow_card_sub_one_eq_one _ hne0
    refine ⟨Fintype.card (𝓞 H ⧸ w'.asIdeal) - 1, Nat.sub_pos_of_lt Fintype.one_lt_card, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h1, map_one, sub_self]
  choose! k hk0 hk1 using hk
  set K : ℕ := ∏ w' ∈ hS'.toFinset, k w' with hK
  have hKpos : 0 < K := Finset.prod_pos fun w' hw' ↦ hk0 w' (by
    rintro rfl
    exact hw ((Set.Finite.mem_toFinset _).1 hw'))
  have hKmem : ∀ w' ∈ S', β ^ K - 1 ∈ w'.asIdeal := by
    intro w' hw'
    have hne : w' ≠ w := by
      rintro rfl
      exact hw hw'
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem k ((Set.Finite.mem_toFinset _).2 hw')
    have h1 := hk1 w' hne
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, map_pow] at h1 ⊢
    rw [hK, hc, pow_mul, h1, one_pow]
  have hβK0 : (algebraMap (𝓞 H) H) (β ^ K) ≠ 0 := by
    simpa using pow_ne_zero K hβ0
  have hα₀ : Units.mk0 ((algebraMap (𝓞 H) H) (β ^ K)) hβK0 ∈ smoothUnits H S' := by
    intro w' hw'
    have e : ((Units.mk0 ((algebraMap (𝓞 H) H) (β ^ K)) hβK0 : Hˣ) : H) - 1 =
        (algebraMap (𝓞 H) H) (β ^ K - 1) := by
      rw [Units.val_mk0, map_sub, map_one]
    rw [e]
    exact (w'.valuation_lt_one_iff_mem _).2 (hKmem w' hw')
  refine ⟨⟨_, hα₀⟩, ?_, fun w' hne ↦ ?_⟩
  · rw [Ne, ordAt_eq_zero_iff, Units.val_mk0]
    exact ((w.valuation_lt_one_iff_mem _).2 (Ideal.pow_mem_of_mem _ hβw K hKpos)).ne
  · rw [ordAt_eq_zero_iff, Units.val_mk0]
    exact w'.valuation_eq_one_iff_notMem.2 fun hmem ↦
      hβw' w' hne (w'.isPrime.mem_of_pow_mem K hmem)

/-- **Injectivity of `Y_{H, Σ} → Sel_Σ^{Σ′}(H)`** (for a finite `Σ′`): a family of integers
supported in `Σ ∖ Σ′` whose functional `∑ x_w • ord_w` is a divisor functional outside `Σ ∪ Σ′`
is zero. With `Sel.shrink_surjective` and `Sel.ker_shrink` this is the exact sequence
`0 → Y_{H, Σ ∖ Σ₀} → Sel_Σ^{Σ′}(H) → Sel_{Σ₀}^{Σ′}(H) → 0` of the proof of Lemma 3.1. -/
theorem eq_zero_of_ordSum_mem_divisorFunctionals {S S' : Set (HeightOneSpectrum (𝓞 H))}
    (hS' : S'.Finite) {x : HeightOneSpectrum (𝓞 H) → ℤ} (hxS : ∀ w, w ∉ S → x w = 0)
    (hxS' : ∀ w ∈ S', x w = 0) (hmem : ordSum H S' x ∈ divisorFunctionals H S S') : x = 0 := by
  obtain ⟨z, hz, hzx⟩ := hmem
  funext w
  by_cases hwS : w ∈ S
  · by_cases hwS' : w ∈ S'
    · exact hxS' w hwS'
    · obtain ⟨α, hα, hα'⟩ := exists_smoothUnit_supported hS' hwS'
      have hsingle : ∀ y : HeightOneSpectrum (𝓞 H) → ℤ,
          ordSum H S' y (Additive.ofMul α) = y w * ordAt H w (Additive.ofMul (α : Hˣ)) := by
        intro y
        change ∑ᶠ w', y w' * ordAt H w' (Additive.ofMul (α : Hˣ)) = _
        refine finsum_eq_single _ w fun w' hne ↦ ?_
        rw [hα' w' hne, mul_zero]
      have h1 : ordSum H S' z (Additive.ofMul α) = ordSum H S' x (Additive.ofMul α) := by
        rw [hzx]
      rw [hsingle, hsingle, hz w (Or.inl hwS), zero_mul] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right hα
  · exact hxS w hwS

end New.BrumerStark
