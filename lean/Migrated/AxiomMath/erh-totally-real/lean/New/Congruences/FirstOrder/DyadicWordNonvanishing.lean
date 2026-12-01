import New.Congruences.FirstOrder.RibetLayerPlaceOrbits
import New.Congruences.FirstOrder.RitterWeissArchJoinMinus
import New.Congruences.FirstOrder.RitterWeissLayerGroup
import New.Congruences.FirstOrder.RitterWeissMinusCoefficients
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Exact non-vanishing characterization of dyadic smoothed Stickelberger words over any characteristic-zero domain

For a CM field `E` with `[New.HasUnitSubStar E]`, any dyadic layer `H_b = layerField 2 E b` over
`F = maximalRealSubfield E` with Galois group `G = H_b ≃ₐ[F] H_b` and complex conjugation
`conj = layerAction b 1 true`, any commutative integral domain `O` of characteristic `0`, any
odd character `χ : G →* Oˣ` (`(χ conj : O) = -1`), and any literal `OddClasses.lean` smoothed
Stickelberger datum `(η, 𝔮, q₀, z, θ)`, we prove the unconditional equivalence:
```
χ(word(θ)) ≠ 0 in O  ↔  ∀ w ∈ dyadicPlaces b, ¬ MulAction.stabilizer G w ≤ χ.ker
```
where `word(θ) = ∑ s : G, θ ((layerLabelEquiv b s).val)⁻¹ • MonoidAlgebra.of ℤ G s`.

## Main results

1. **`layerQuotientEquiv` & `stabilizer_eq_decompGroup_map`:** identifies
   `Q = Gal(Ω/F) ⧸ (layerPlusSubgroup 2 E b).toSubgroup ≃* G`, intertwines `layerPlusEmb` with
   `layerLabelEquiv`, and shows that for EVERY `w : FinPlace H_b`,
   `MulAction.stabilizer G w = (decompGroup Gal(Ω/F) (placeOver (w.below F))).map res`.
2. **`exists_qzChar_same_ker_and_sum_eq_zero_iff`:** for any finite `2`-group `D` and any
   character `χ : D →* Oˣ` into a characteristic-zero domain `O`, produces
   `ψ : D →* Multiplicative QZ` with `ψ.ker = χ.ker` such that for every `f : D → ℤ`,
   `∑ s, (f s : O) * (χ s : O) = 0 ↔ ∑ s, qzToComplex (ψ s) * (f s : ℂ) = 0`
   (via `Polynomial.cyclotomic.irreducible_rat`).
3. **`dyadic_word_sum_ne_zero_iff` & `dyadic_word_minusCharEval_ne_zero_iff`:** unconditional
   `≠ 0 ↔ supported at every dyadic place` characterization via
   `AbelianClassNumberMinus.sum_qzToComplex_mul_theta_ne_zero_iff` and
   `isRelSymbol_eq_zero_iff_dvd_prime_of_hasUnitSubStar`.
4. **`dyadic_word_minusCharEval_ne_zero_of_supported` & `dyadic_word_quotient_minusGroupRing_ne_zero_of_supported`:**
   directly discharges the `χ₀(word(θ)) ≠ 0` non-vanishing hypothesis of `erh-27`'s
   `kernelWordDivisibility_of_character_word_count` (and shows the image of `word(θ)` in
   `minusGroupRing ℤ_[2] C (π conj)` is nonzero for every supported odd quotient character).
-/

noncomputable section

namespace New.OddPart.DyadicWordNonvanishing

open NumberField New New.BrumerStark New.OddPart New.OddPart.RitterWeiss.Tate
  New.OddPart.SelmerLayer New.Selmer GroundTheory.Global.AdeleBaseChange
open scoped Classical MonoidAlgebra

private local instance instThePrimeTwo : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

/-! ### 1. Cyclotomic irreducibility transfer from `O` (`IsDomain`, `CharZero`) to `ℂ` -/

private lemma isCyclic_of_injective_domainUnits {D O : Type*} [Group D] [Finite D]
    [CommRing O] [IsDomain O] (f : D →* Oˣ) (hf : Function.Injective f) : IsCyclic D := by
  let _ : Fintype D := Fintype.ofFinite D
  let K := FractionRing O
  let ι : O →+* K := algebraMap O K
  have hι : Function.Injective ι := IsFractionRing.injective O K
  refine isCyclic_of_card_pow_eq_one_le fun n hn ↦ ?_
  have hsub : (Finset.univ.filter fun g : D ↦ g ^ n = 1).image (fun g ↦ ι (f g : O)) ⊆
      (Polynomial.X ^ n - Polynomial.C (1 : K)).roots.toFinset := by
    intro z hz
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_filter] at hg
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hn (1 : K)),
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hg.2, map_one,
      Units.val_one, map_one, sub_self]
  calc (Finset.univ.filter fun g : D ↦ g ^ n = 1).card
      = ((Finset.univ.filter fun g : D ↦ g ^ n = 1).image (fun g ↦ ι (f g : O))).card :=
        (Finset.card_image_of_injective _ (hι.comp (Units.val_injective.comp hf))).symm
    _ ≤ (Polynomial.X ^ n - Polynomial.C (1 : K)).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (Polynomial.X ^ n - Polynomial.C (1 : K)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Polynomial.X ^ n - Polynomial.C (1 : K)).natDegree := Polynomial.card_roots' _
    _ = n := Polynomial.natDegree_X_pow_sub_C (1 : K)

/-- For any finite `2`-group `D`, any commutative integral domain `O` of characteristic `0`, and any
character `χ : D →* Oˣ`, there exists a `Multiplicative QZ`-character `ψ : D →* Multiplicative QZ`
with `ψ.ker = χ.ker` such that for EVERY `f : D → ℤ`, the character sum `∑ s, f(s) · χ(s)` vanishes
in `O` if and only if `∑ s, qzToComplex (ψ s) · f(s)` vanishes in `ℂ`. -/
theorem exists_qzChar_same_ker_and_sum_eq_zero_iff {D O : Type*} [Group D] [Fintype D]
    (hD : IsPGroup 2 D) [CommRing O] [IsDomain O] [CharZero O] (χ : D →* Oˣ) :
    ∃ ψ : D →* Multiplicative QZ,
      ψ.ker = χ.ker ∧
      ∀ f : D → ℤ,
        (∑ s : D, (f s : O) * (χ s : O) = 0) ↔
          (∑ s : D, (qzToComplex (ψ s) : ℂ) * (f s : ℂ) = 0) := by
  have hfin_rng : Finite χ.range := Set.finite_range χ
  let _ : Fintype χ.range := Fintype.ofFinite χ.range
  have hcyc : IsCyclic χ.range :=
    isCyclic_of_injective_domainUnits χ.range.subtype Subtype.val_injective
  obtain ⟨u, hu⟩ := hcyc.exists_generator
  have hP_rng : IsPGroup 2 χ.range := by
    rintro ⟨_, s, rfl⟩
    obtain ⟨k, hk⟩ := hD s
    exact ⟨k, Subtype.ext (by rw [SubmonoidClass.coe_pow, ← map_pow, hk, map_one]; rfl)⟩
  obtain ⟨k, hk⟩ := hP_rng.exists_card_eq
  set n : ℕ := 2 ^ k
  have hn_pos : 0 < n := by positivity
  have hcard_rng : Nat.card χ.range = n := hk
  have hord_u : orderOf u = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, hcard_rng]
  have hord_uval : orderOf (u.1 : Oˣ) = n := by
    rw [← hord_u]
    exact Subgroup.orderOf_coe u
  let K := FractionRing O
  let ι : O →+* K := algebraMap O K
  have hι : Function.Injective ι := IsFractionRing.injective O K
  have : CharZero K := ⟨fun a b h ↦ Nat.cast_injective (R := O) (hι (by simpa [ι] using h))⟩
  let α : K := ι (u.1 : O)
  have hα_prim : IsPrimitiveRoot α n := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hpow : orderOf α = orderOf (u.1 : Oˣ) :=
      (orderOf_injective ι.toMonoidHom hι (u.1 : O)).trans
        (orderOf_injective (Units.coeHom O) Units.val_injective u.1)
    rw [hpow, hord_uval]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ_prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  have hirr : Irreducible (Polynomial.cyclotomic n ℚ) := Polynomial.cyclotomic.irreducible_rat hn_pos
  have hα_minpoly : minpoly ℚ α = Polynomial.cyclotomic n ℚ :=
    (hα_prim.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hζ_minpoly : minpoly ℚ ζ = Polynomial.cyclotomic n ℚ :=
    (hζ_prim.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  -- Construct `ψ : D →* Multiplicative QZ` via `χ.range ≃* ZMod n →* Multiplicative QZ`.
  let φZ : Multiplicative ℤ →* χ.range :=
    { toFun := fun m ↦ u ^ (Multiplicative.toAdd m)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [zpow_add] }
  have hφZ_surj : Function.Surjective φZ := by
    intro y
    obtain ⟨m, hm⟩ := hu y
    exact ⟨Multiplicative.ofAdd m, by simpa [φZ] using hm⟩
  let ψZ : Multiplicative ℤ →* Multiplicative QZ :=
    { toFun := fun m ↦ Multiplicative.ofAdd
        (QZ.mk (((Multiplicative.toAdd m : ℤ) : ℚ) / (n : ℚ)))
      map_one' := by
        change Multiplicative.ofAdd (QuotientAddGroup.mk (((0 : ℤ) : ℚ) / (n : ℚ)) : QZ) =
          Multiplicative.ofAdd 0
        simp
      map_mul' := fun a b ↦ by
        change Multiplicative.ofAdd (QuotientAddGroup.mk
          ((((Multiplicative.toAdd a + Multiplicative.toAdd b : ℤ) : ℚ)) / (n : ℚ)) : QZ) = _
        rw [Int.cast_add, add_div, QuotientAddGroup.mk_add]
        rfl }
  have hker : φZ.ker ≤ ψZ.ker := by
    intro m hm
    have hum : u ^ (Multiplicative.toAdd m) = 1 := hm
    have hdvd : (n : ℤ) ∣ Multiplicative.toAdd m := by
      rw [← hord_u]
      exact orderOf_dvd_iff_zpow_eq_one.2 hum
    obtain ⟨t, ht⟩ := hdvd
    change Multiplicative.ofAdd
      (QZ.mk (((Multiplicative.toAdd m : ℤ) : ℚ) / (n : ℚ))) =
      Multiplicative.ofAdd 0
    congr 1
    have hq : ((Multiplicative.toAdd m : ℤ) : ℚ) / (n : ℚ) = (t : ℚ) := by
      rw [ht, Int.cast_mul, Int.cast_natCast,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn_pos.ne')]
    rw [hq]
    change (QuotientAddGroup.mk (t : ℚ) : QZ) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨t, by simp [zsmul_eq_mul]⟩
  let ηrng : χ.range →* Multiplicative QZ :=
    (QuotientGroup.lift φZ.ker ψZ hker).comp
      (QuotientGroup.quotientKerEquivOfSurjective φZ hφZ_surj).symm.toMonoidHom
  have hηrng_apply : ∀ m : ℤ, ηrng (u ^ m) =
      Multiplicative.ofAdd (QZ.mk ((m : ℚ) / (n : ℚ))) := by
    intro m
    have h1 : φZ (Multiplicative.ofAdd m) = u ^ m := by simp [φZ]
    rw [← h1]
    change (QuotientGroup.lift φZ.ker ψZ hker)
      ((QuotientGroup.quotientKerEquivOfSurjective φZ hφZ_surj).symm
        (φZ (Multiplicative.ofAdd m))) = _
    have hsym : (QuotientGroup.quotientKerEquivOfSurjective φZ hφZ_surj).symm
        (φZ (Multiplicative.ofAdd m)) =
        QuotientGroup.mk (s := φZ.ker) (Multiplicative.ofAdd m) := by
      have hq : (QuotientGroup.quotientKerEquivOfSurjective φZ hφZ_surj)
          (QuotientGroup.mk (s := φZ.ker) (Multiplicative.ofAdd m)) =
          φZ (Multiplicative.ofAdd m) := rfl
      rw [← hq]
      exact (QuotientGroup.quotientKerEquivOfSurjective φZ hφZ_surj).symm_apply_apply _
    rw [hsym, QuotientGroup.lift_mk]
    rfl
  have hηrng_inj : Function.Injective ηrng := by
    rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨m, rfl⟩ := hu y
    change u ^ m = 1
    have hy' : ηrng (u ^ m) = 1 := hy
    rw [hηrng_apply] at hy'
    have h0 : (QuotientAddGroup.mk ((m : ℚ) / (n : ℚ)) : QZ) = 0 :=
      congrArg Multiplicative.toAdd hy'
    rw [QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨t, ht⟩ := h0
    simp only [zsmul_eq_mul, mul_one] at ht
    have hmn : (m : ℚ) = (t : ℚ) * (n : ℚ) := by
      rw [ht, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn_pos.ne')]
    have hmZ : m = t * (n : ℤ) := by exact_mod_cast hmn
    rw [hmZ, mul_comm, zpow_mul, zpow_natCast, ← hord_u, pow_orderOf_eq_one, one_zpow]
  let ψ : D →* Multiplicative QZ := ηrng.comp χ.rangeRestrict
  refine ⟨ψ, ?_, ?_⟩
  · ext s
    simp only [MonoidHom.mem_ker, ψ, MonoidHom.comp_apply]
    constructor
    · intro hs
      have h1 : χ.rangeRestrict s = 1 := hηrng_inj (by rw [hs, map_one])
      exact congrArg Subtype.val h1
    · intro hs
      have h1 : χ.rangeRestrict s = 1 := Subtype.ext hs
      rw [h1, map_one]
  · intro f
    have hexp : ∀ s : D, ∃ e : ℕ, χ s = (u.1 : Oˣ) ^ e ∧
        (qzToComplex (ψ s) : ℂ) = ζ ^ e := by
      intro s
      obtain ⟨m, hm⟩ := hu (χ.rangeRestrict s)
      have hm' : u ^ m = χ.rangeRestrict s := hm
      set e : ℕ := (m % (n : ℤ)).toNat
      have hmn_mod : m % (n : ℤ) = (e : ℤ) :=
        (Int.toNat_of_nonneg (Int.emod_nonneg m (Int.natCast_ne_zero.2 hn_pos.ne'))).symm
      have hme : m = (e : ℤ) + (n : ℤ) * (m / (n : ℤ)) := by
        have hdiv := Int.mul_ediv_add_emod m (n : ℤ)
        linarith
      have hu_eq : u ^ m = u ^ (e : ℤ) := by
        have hpow1 : u ^ ((n : ℤ) * (m / (n : ℤ))) = 1 := by
          rw [zpow_mul, zpow_natCast, ← hord_u, pow_orderOf_eq_one, one_zpow]
        rw [hme, zpow_add, hpow1, mul_one]
      have hχs : χ s = (u.1 : Oˣ) ^ e := by
        have h1 : χ.rangeRestrict s = u ^ e := by
          rw [← hm', hu_eq, zpow_natCast]
        exact congrArg Subtype.val h1
      have hψs : (qzToComplex (ψ s) : ℂ) = ζ ^ e := by
        have h1 : ψ s = ηrng (u ^ (e : ℤ)) := by
          change ηrng (χ.rangeRestrict s) = _
          rw [← hm', hu_eq]
        rw [h1, hηrng_apply (e : ℤ)]
        change (qzToComplex (Multiplicative.ofAdd
          (QZ.mk (((e : ℕ) : ℚ) / (n : ℚ)))) : ℂ) = ζ ^ e
        rw [qzToComplex_ofAdd_mk]
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      exact ⟨e, hχs, hψs⟩
    choose e he_χ he_ψ using hexp
    let P : Polynomial ℚ := ∑ s : D, Polynomial.C (f s : ℚ) * Polynomial.X ^ (e s)
    have hP_α : Polynomial.aeval α P = ι (∑ s : D, (f s : O) * (χ s : O)) := by
      simp only [P, map_sum, map_mul, Polynomial.aeval_X, map_pow, map_intCast]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [he_χ s, Units.val_pow_eq_pow_val, map_pow]
    have hP_ζ : Polynomial.aeval ζ P = ∑ s : D, (qzToComplex (ψ s) : ℂ) * (f s : ℂ) := by
      simp only [P, map_sum, map_mul, Polynomial.aeval_X_pow, map_intCast]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [he_ψ s, mul_comm]
    have h1 : (∑ s : D, (f s : O) * (χ s : O) = 0) ↔ Polynomial.aeval α P = 0 := by
      rw [hP_α]
      exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hι (h.trans (map_zero ι).symm)⟩
    have h2 : Polynomial.aeval α P = 0 ↔ Polynomial.cyclotomic n ℚ ∣ P := by
      rw [← hα_minpoly]
      exact ⟨minpoly.dvd ℚ α, fun hd ↦ by
        obtain ⟨Q, hQ⟩ := hd
        rw [hQ, map_mul, minpoly.aeval, zero_mul]⟩
    have h3 : Polynomial.cyclotomic n ℚ ∣ P ↔ Polynomial.aeval ζ P = 0 := by
      rw [← hζ_minpoly]
      exact ⟨fun hd ↦ by
        obtain ⟨Q, hQ⟩ := hd
        rw [hQ, map_mul, minpoly.aeval, zero_mul], minpoly.dvd ℚ ζ⟩
    rw [h1, h2, h3, hP_ζ]

/-! ### 2. Canonical isomorphism `Q ≃* G` and stabilizer–decomposition dictionary -/

section LayerBridge

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] (b : ℕ)

local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local notation "G" => RibetLayerGroup 2 E b
local notation "conj" => layerAction (ℓ := 2) (E := E) b (1 : Gal(New.Ω / E)) true

private local instance instLayerBaseAlg : Algebra F H := layerBaseAlgebra (ℓ := 2) (E := E) b
private local instance instLayerGalois : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b
private local instance instLayerTower :
    @IsScalarTower F H New.Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := H) (A := New.Ω) fun _ ↦ rfl
private local instance instLayerCommGroup : CommGroup G := ribetLayerCommGroup 2 E b
private local instance instLayerFinQ : Finite Q :=
  (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen (layerPlusSubgroup 2 E b).isOpen'

private lemma isPGroup_two_layerGroup : IsPGroup 2 G := by
  have hP_prod : IsPGroup 2 ((ZMod (2 ^ b))ˣ × ℤˣ) := by
    rw [IsPGroup.iff_card]
    have hcard : Nat.card ((ZMod (2 ^ b))ˣ × ℤˣ) = Nat.totient (2 ^ b) * 2 := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.card_eq_fintype_card]
      rfl
    rw [hcard]
    cases b with
    | zero => exact ⟨1, by simp⟩
    | succ m =>
      rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos m)]
      exact ⟨m + 1, by simp [pow_succ]⟩
  intro s
  obtain ⟨k, hk⟩ := hP_prod (layerLabelEquiv (ℓ := 2) (E := E) b s).val
  refine ⟨k, (layerLabelEquiv (ℓ := 2) (E := E) b).injective (Subtype.ext ?_)⟩
  rw [map_pow, SubmonoidClass.coe_pow, hk, map_one]
  rfl

/-- For every `t : Gal(Ω/F)`, the signed label of `t.restrictNormal H` equals `layerPlusHom 2 E b t`. -/
theorem layerLabelEquiv_restrictNormal (t : Gal(New.Ω / F)) :
    (layerLabelEquiv (ℓ := 2) (E := E) b (t.restrictNormal H)).val =
      layerPlusHom 2 E b t := by
  by_cases ht : t ∈ (toGalPlus E).range
  · obtain ⟨g, rfl⟩ := ht
    have hact : (toGalPlus E g).restrictNormal H = layerAction (ℓ := 2) b g false := by
      apply AlgEquiv.ext; intro x; apply Subtype.ext
      exact (toGalPlus E g).restrictNormal_commutes H x
    rw [hact, layerLabelEquiv_apply, layerPlusHom_toGalPlus]
  · have hcg : conjPlus E * t ∈ (toGalPlus E).range :=
      (Subgroup.mul_mem_iff_of_index_two index_range_toGalPlus).mpr
        (iff_of_false (notMem_range_toGalPlus isComplexConj_conjPlus) ht)
    obtain ⟨g, hg⟩ := hcg
    have ht_eq : t = conjPlus E * toGalPlus E g := by
      rw [hg, ← mul_assoc, conjPlus_mul_self, one_mul]
    have hact : t.restrictNormal H = layerAction (ℓ := 2) b g true := by
      apply AlgEquiv.ext; intro x; apply Subtype.ext
      change algebraMap H New.Ω (t.restrictNormal H x) = New.cmConj (g x.val)
      rw [t.restrictNormal_commutes H x]
      change t x.val = New.cmConj (g x.val)
      have hgx : g x.val = New.cmConj (t x.val) := DFunLike.congr_fun hg x.val
      rw [hgx, New.cmConj_cmConj]
    rw [hact, layerLabelEquiv_apply, ht_eq, map_mul, layerPlusHom_conjPlus, layerPlusHom_toGalPlus]
    simp [layerClass]

/-- `layerQuotientRestriction 2 E b` intertwines `layerPlusEmb 2 E b` with `layerLabelEquiv 2 b`. -/
theorem layerLabelEquiv_layerQuotientRestriction (q : Q) :
    (layerLabelEquiv (ℓ := 2) (E := E) b (layerQuotientRestriction 2 E b q)).val =
      layerPlusEmb 2 E b q := by
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  change (layerLabelEquiv (ℓ := 2) (E := E) b (t.restrictNormal H)).val =
    layerPlusEmb 2 E b (QuotientGroup.mk t)
  rw [layerLabelEquiv_restrictNormal, layerPlusEmb_mk]

/-- `layerQuotientRestriction 2 E b : Q →* G` is bijective. -/
theorem layerQuotientRestriction_bijective :
    Function.Bijective (layerQuotientRestriction 2 E b) := by
  constructor
  · intro q₁ q₂ h
    apply layerPlusEmb_injective (ℓ := 2) (E := E) b
    rw [← layerLabelEquiv_layerQuotientRestriction b q₁,
      ← layerLabelEquiv_layerQuotientRestriction b q₂, h]
  · intro s
    obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := H) New.Ω s
    exact ⟨QuotientGroup.mk t, rfl⟩

/-- Canonical group isomorphism `Q ≃* G` between the abstract quotient `Gal(Ω/F) ⧸ layerPlusSubgroup`
and the layer Galois group `H_b ≃ₐ[F] H_b`. -/
def layerQuotientEquiv : Q ≃* G :=
  MulEquiv.ofBijective (layerQuotientRestriction 2 E b) (layerQuotientRestriction_bijective b)

@[simp]
theorem layerQuotientEquiv_apply (q : Q) :
    layerQuotientEquiv b q = layerQuotientRestriction 2 E b q := rfl

theorem layerQuotientEquiv_conj :
    layerQuotientEquiv b (layerPlusConj 2 E b) = conj :=
  layerQuotientRestriction_conj 2 E b

/-- For EVERY finite place `w : FinPlace H_b`, its stabilizer in `G` equals the image of
`decompGroup Gal(Ω/F) (placeOver (w.below F))` under restriction `Gal(Ω/F) →* G`. -/
theorem stabilizer_eq_decompGroup_map (w : FinPlace H) :
    MulAction.stabilizer G w =
      (decompGroup Gal(New.Ω / F) (placeOver (w.below F))).map
        (AlgEquiv.restrictNormalHom H) := by
  set v : FinPlace F := w.below F
  have habove := stabilizer_aboveMarked (p := 2) (b := b) (E := E) v
  have hspec := aboveMarked_spec (p := 2) (b := b) (E := E) v
  have hw_over : IsPlaceOver (placeOver w) v :=
    w.isPlaceOver_placeOver.isPlaceOver_below
  obtain ⟨s, hs⟩ := v.isPlaceOver_placeOver.exists_smul (Γ := Gal(New.Ω / F)) hw_over
  let g : G := s.restrictNormal H
  have hgw : g • aboveMarked (p := 2) (b := b) (E := E) v = w := by
    apply (smul_left_cancel_iff (g := g⁻¹)).mp
    rw [inv_smul_smul, ← comapPrime_eq_inv_smul]
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext y
    change y ∈ (aboveMarked (p := 2) (b := b) (E := E) v).asIdeal ↔
      RingOfIntegers.mapRingHom g.toRingHom y ∈ w.asIdeal
    rw [← hspec.1, ← w.isPlaceOver_placeOver]
    change (placeOver v).valuation (algebraMap H New.Ω (y : H)) < 1 ↔
      (placeOver w).valuation (algebraMap H New.Ω (g (y : H))) < 1
    rw [show algebraMap H New.Ω (g (y : H)) = s (algebraMap H New.Ω (y : H)) from
      s.restrictNormal_commutes H (y : H), ← hs]
    exact (smul_apply_smul_lt_one_iff (A := placeOver v) s).symm
  rw [← hgw, MulAction.stabilizer_smul_eq_right]
  exact habove

/-- For any homomorphism `χ : G →* M` and any `w : FinPlace H_b` lying over `v = w.below F`,
`MulAction.stabilizer G w ≤ χ.ker` iff `decompGroup Gal(Ω/F) (placeOver v)` is contained in the
kernel of `χ ∘ restrictNormalHom H`. -/
theorem stabilizer_le_ker_iff_decompGroup_le_ker {M : Type*} [Monoid M]
    (χ : G →* M) (w : FinPlace H) :
    MulAction.stabilizer G w ≤ χ.ker ↔
      decompGroup Gal(New.Ω / F) (placeOver (w.below F)) ≤
        (χ.comp (AlgEquiv.restrictNormalHom H)).ker := by
  rw [stabilizer_eq_decompGroup_map b w, Subgroup.map_le_iff_le_comap]
  rfl

/-- `∀ w ∈ dyadicPlaces b, ¬ stabilizer G w ≤ χ.ker` is equivalent to non-triviality of
`χ ∘ restrictNormalHom H` on `decompGroup Gal(Ω/F) (placeOver v)` for every dyadic place `v ∣ 2`
of `F = E⁺`. -/
theorem forall_dyadicPlaces_not_stabilizer_le_ker_iff {M : Type*} [Monoid M]
    (χ : G →* M) :
    (∀ w ∈ dyadicPlaces (E := E) b, ¬ MulAction.stabilizer G w ≤ χ.ker) ↔
      (∀ v : FinPlace F, (2 : 𝓞 F) ∈ v.asIdeal →
        ¬ decompGroup Gal(New.Ω / F) (placeOver v) ≤
          (χ.comp (AlgEquiv.restrictNormalHom H)).ker) := by
  constructor
  · intro h v hv
    let w : FinPlace H := aboveMarked (p := 2) (b := b) (E := E) v
    have hw_below : w.below F = v := (aboveMarked_spec (p := 2) (b := b) (E := E) v).2
    have hw_mem : w ∈ dyadicPlaces (E := E) b := by
      rw [← Finset.mem_coe, dyadicPlaces_coe]
      change (2 : 𝓞 H) ∈ w.asIdeal
      have h2 : (2 : 𝓞 F) ∈ (w.below F).asIdeal := hw_below.symm ▸ hv
      change RingOfIntegers.mapRingHom (algebraMap F H) (2 : 𝓞 F) ∈ w.asIdeal at h2
      simpa only [map_ofNat] using h2
    have hnot := h w hw_mem
    rwa [stabilizer_le_ker_iff_decompGroup_le_ker b χ w, hw_below] at hnot
  · intro h w hw
    rw [stabilizer_le_ker_iff_decompGroup_le_ker b χ w]
    apply h (w.below F)
    rw [← Finset.mem_coe, dyadicPlaces_coe] at hw
    have hw2 : (2 : 𝓞 H) ∈ w.asIdeal := hw
    change RingOfIntegers.mapRingHom (algebraMap F H) (2 : 𝓞 F) ∈ w.asIdeal
    simpa only [map_ofNat] using hw2

/-! ### 3. Headline exact non-vanishing characterization of `word(θ)` over any characteristic-zero domain -/

/-- **Exact non-vanishing characterization of the literal dyadic Stickelberger character sum**
over ANY commutative integral domain `O` of characteristic `0`: for any odd character
`χ : G →* Oˣ` (`(χ conj : O) = -1`),
`∑ s : G, θ ((layerLabelEquiv b s).val)⁻¹ · χ(s) ≠ 0` if and only if `χ` is nontrivial on the
stabilizer of every dyadic place `w ∈ dyadicPlaces b`. -/
theorem dyadic_word_sum_ne_zero_iff [New.HasUnitSubStar E]
    {η : Ideal (𝓞 F) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η)
    {𝔮 : New.FinPlace F} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (𝔮.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff 2 η b p) 0 (z p))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (χ : G →* Oˣ) (hχ : (χ conj : O) = -1) :
    (∑ s : G, (θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ : O) * (χ s : O)) ≠ 0 ↔
      ∀ w ∈ dyadicPlaces (E := E) b, ¬ MulAction.stabilizer G w ≤ χ.ker := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃* G := layerQuotientEquiv b
  have hP_G : IsPGroup 2 G := isPGroup_two_layerGroup b
  obtain ⟨ψG, hψG_ker, hψG_iff⟩ := exists_qzChar_same_ker_and_sum_eq_zero_iff hP_G χ
  let ψ : Q →* Multiplicative QZ :=
    { toFun := fun q ↦ (ψG (e q))⁻¹
      map_one' := by simp
      map_mul' := fun q₁ q₂ ↦ by simp [mul_comm] }
  have hψ_odd : ψ (layerPlusConj 2 E b) ≠ 1 := by
    intro h1
    have h2 : ψG conj = 1 := by
      have h3 : (ψG (e (layerPlusConj 2 E b)))⁻¹ = 1 := h1
      rw [inv_eq_one, layerQuotientEquiv_conj] at h3
      exact h3
    have hmem : conj ∈ χ.ker := hψG_ker ▸ h2
    have h4 : (χ conj : O) = 1 := congrArg Units.val hmem
    rw [hχ] at h4
    have h20 : (2 : O) = 0 := by
      have h5 := congrArg (· + (1 : O)) h4
      norm_num at h5
    exact two_ne_zero h20
  have hsum_eq_C :
      (∑ s : G, (qzToComplex (ψG s) : ℂ) * (θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ : ℂ)) =
        ∑ q : Q, (qzToComplex (ψ q) : ℂ) * (θ (layerPlusEmb 2 E b q) : ℂ) := by
    let eInv : Q ≃ G := (Equiv.inv Q).trans e.toEquiv
    rw [← Equiv.sum_comp eInv]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have he1 : eInv q = e q⁻¹ := rfl
    have he2 : ((layerLabelEquiv (ℓ := 2) b (e q⁻¹)).val)⁻¹ = layerPlusEmb 2 E b q := by
      rw [map_inv, map_inv, Subgroup.coe_inv, inv_inv, layerQuotientEquiv_apply,
        layerLabelEquiv_layerQuotientRestriction]
    have he3 : ψG (e q⁻¹) = ψ q := by simp [ψ, map_inv]
    rw [he1, he2, he3]
  have hne_iff_C :
      (∑ s : G, (θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ : O) * (χ s : O)) ≠ 0 ↔
        (∑ q : Q, (qzToComplex (ψ q) : ℂ) * (θ (layerPlusEmb 2 E b q) : ℂ)) ≠ 0 := by
    rw [not_iff_not, hψG_iff (fun s ↦ θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹), hsum_eq_C]
  let S_bad : Finset (New.FinPlace F) :=
    (New.placesDividing F 2).toFinite.toFinset
  have hS_bad : ∀ v : New.FinPlace F, v ∈ S_bad ↔ η v.asIdeal = 0 := fun v ↦ by
    rw [Set.Finite.mem_toFinset, New.OddPart.isRelSymbol_eq_zero_iff_dvd_prime_of_hasUnitSubStar hη v]
    rfl
  have hne_iff_S := sum_qzToComplex_mul_theta_ne_zero_iff hη b S_bad hS_bad hq₁ hq₂ hz hθ ψ hψ_odd
  dsimp only at hne_iff_S
  have hker_eq : QZChar.ker (pullbackQZChar (layerPlusSubgroup 2 E b) ψ) =
      (χ.comp (AlgEquiv.restrictNormalHom H)).ker := by
    ext t
    rw [QZChar.mem_ker_iff, MonoidHom.mem_ker, MonoidHom.comp_apply]
    change Multiplicative.toAdd (ψ (QuotientGroup.mk t)) = 0 ↔ χ (t.restrictNormal H) = 1
    rw [← ofAdd_eq_one, ofAdd_toAdd]
    change (ψG (layerQuotientRestriction 2 E b (QuotientGroup.mk t)))⁻¹ = 1 ↔ _
    rw [inv_eq_one]
    change t.restrictNormal H ∈ ψG.ker ↔ t.restrictNormal H ∈ χ.ker
    rw [hψG_ker]
  rw [hne_iff_C, hne_iff_S, hker_eq, forall_dyadicPlaces_not_stabilizer_le_ker_iff b χ]
  constructor
  · intro h v hv
    exact h v (by rwa [Set.Finite.mem_toFinset])
  · intro h v hv
    exact h v (by rwa [Set.Finite.mem_toFinset] at hv)

/-- **Evaluation of `minusCharEval` on `word(θ)`** equals the explicit character sum. -/
theorem minusCharEval_word_eq_sum {O : Type} [CommRing O]
    (θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ) (χ : G →* Oˣ) (hχ : (χ conj : O) = -1) :
    letI : Algebra ℤ[G] (minusGroupRing O G conj) := minusScalarAlgebra O conj
    minusCharEval O G {χ} (fun _ h ↦ by rw [Finset.mem_singleton.1 h]; exact hχ)
      (algebraMap ℤ[G] (minusGroupRing O G conj)
        (∑ s : G, θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ • MonoidAlgebra.of ℤ G s))
      ⟨χ, Finset.mem_singleton_self χ⟩ =
      ∑ s : G, (θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ : O) * (χ s : O) := by
  let _ : Algebra ℤ[G] (minusGroupRing O G conj) := minusScalarAlgebra O conj
  rw [map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change minusCharEval O G {χ} (fun _ h ↦ by rw [Finset.mem_singleton.1 h]; exact hχ)
    (Ideal.Quotient.mk _ ((MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ O))
      (θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ • MonoidAlgebra.single s (1 : ℤ))))
    ⟨χ, Finset.mem_singleton_self χ⟩ = _
  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.mapAlgHom_single]
  change charEval O G {χ} (MonoidAlgebra.single s
    ((Algebra.ofId ℤ O) (θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹)))
    ⟨χ, Finset.mem_singleton_self χ⟩ = _
  rw [charEval_single]
  simp

/-- **`minusCharEval` non-vanishing equivalence** for `word(θ)` over any characteristic-zero domain
`O` (directly matching `minusScalarAlgebra O conj` and `minusCharEval`). -/
theorem dyadic_word_minusCharEval_ne_zero_iff [New.HasUnitSubStar E]
    {η : Ideal (𝓞 F) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η)
    {𝔮 : New.FinPlace F} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (𝔮.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff 2 η b p) 0 (z p))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    (χ : G →* Oˣ) (hχ : (χ conj : O) = -1) :
    letI : Algebra ℤ[G] (minusGroupRing O G conj) := minusScalarAlgebra O conj
    minusCharEval O G {χ} (fun _ h ↦ by rw [Finset.mem_singleton.1 h]; exact hχ)
      (algebraMap ℤ[G] (minusGroupRing O G conj)
        (∑ s : G, θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ • MonoidAlgebra.of ℤ G s))
      ⟨χ, Finset.mem_singleton_self χ⟩ ≠ 0 ↔
      ∀ w ∈ dyadicPlaces (E := E) b, ¬ MulAction.stabilizer G w ≤ χ.ker := by
  let _ : Algebra ℤ[G] (minusGroupRing O G conj) := minusScalarAlgebra O conj
  rw [minusCharEval_word_eq_sum b θ χ hχ]
  exact dyadic_word_sum_ne_zero_iff b hη hq₁ hq₂ hz hθ χ hχ

/-- **Unconditional non-vanishing for every supported odd character (`L1-C` / `erh-27`):**
if `χ : G →* Oˣ` is odd (`(χ conj : O) = -1`) and nontrivial on `MulAction.stabilizer G w` for
every `w ∈ dyadicPlaces b`, then `χ(word(θ)) ≠ 0` in `O`. -/
theorem dyadic_word_minusCharEval_ne_zero_of_supported [New.HasUnitSubStar E]
    {η : Ideal (𝓞 F) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η)
    {𝔮 : New.FinPlace F} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (𝔮.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff 2 η b p) 0 (z p))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    (χ : G →* Oˣ) (hχ : (χ conj : O) = -1)
    (hsupp : ∀ w ∈ dyadicPlaces (E := E) b, ¬ MulAction.stabilizer G w ≤ χ.ker) :
    letI : Algebra ℤ[G] (minusGroupRing O G conj) := minusScalarAlgebra O conj
    minusCharEval O G {χ} (fun _ h ↦ by rw [Finset.mem_singleton.1 h]; exact hχ)
      (algebraMap ℤ[G] (minusGroupRing O G conj)
        (∑ s : G, θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ • MonoidAlgebra.of ℤ G s))
      ⟨χ, Finset.mem_singleton_self χ⟩ ≠ 0 :=
  (dyadic_word_minusCharEval_ne_zero_iff b hη hq₁ hq₂ hz hθ χ hχ).2 hsupp

/-- **Zero-component corollary:** if `MulAction.stabilizer G w ≤ χ.ker` for some
`w ∈ dyadicPlaces b`, then `χ(word(θ)) = 0` in `O`. -/
theorem dyadic_word_minusCharEval_eq_zero_of_stabilizer_le_ker [New.HasUnitSubStar E]
    {η : Ideal (𝓞 F) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η)
    {𝔮 : New.FinPlace F} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (𝔮.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff 2 η b p) 0 (z p))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    (χ : G →* Oˣ) (hχ : (χ conj : O) = -1)
    {w : FinPlace H} (hw : w ∈ dyadicPlaces (E := E) b) (hstab : MulAction.stabilizer G w ≤ χ.ker) :
    letI : Algebra ℤ[G] (minusGroupRing O G conj) := minusScalarAlgebra O conj
    minusCharEval O G {χ} (fun _ h ↦ by rw [Finset.mem_singleton.1 h]; exact hχ)
      (algebraMap ℤ[G] (minusGroupRing O G conj)
        (∑ s : G, θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ • MonoidAlgebra.of ℤ G s))
      ⟨χ, Finset.mem_singleton_self χ⟩ = 0 := by
  let _ : Algebra ℤ[G] (minusGroupRing O G conj) := minusScalarAlgebra O conj
  by_contra hne
  exact ((dyadic_word_minusCharEval_ne_zero_iff b hη hq₁ hq₂ hz hθ χ hχ).1 hne) w hw hstab

/-- **Non-vanishing of `word(θ)` in any quotient minus group ring `minusGroupRing ℤ_[2] C (π conj)`**
admitting a supported odd character `ψ : C →* Oˣ` (`(ψ (π conj) : O) = -1`,
`∀ w ∈ dyadicPlaces b, ¬ stabilizer G w ≤ (ψ.comp π).ker`). -/
theorem dyadic_word_quotient_minusGroupRing_ne_zero_of_supported [New.HasUnitSubStar E]
    {η : Ideal (𝓞 F) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η)
    {𝔮 : New.FinPlace F} {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (𝔮.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff 2 η b p) 0 (z p))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    {C O : Type} [CommGroup C] [CommRing O] [Algebra ℤ_[2] O] [IsDomain O] [CharZero O]
    (π : G →* C) (ψ : C →* Oˣ) (hψ : (ψ (π conj) : O) = -1)
    (hsupp : ∀ w ∈ dyadicPlaces (E := E) b, ¬ MulAction.stabilizer G w ≤ (ψ.comp π).ker) :
    letI : Algebra ℤ[G] (minusGroupRing ℤ_[2] C (π conj)) :=
      ((Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single (π conj) (1 : ℤ_[2]) + 1})).comp
        ((MonoidAlgebra.mapDomainRingHom ℤ_[2] π).comp
          (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℤ_[2])).toRingHom)).toAlgebra
    algebraMap ℤ[G] (minusGroupRing ℤ_[2] C (π conj))
      (∑ s : G, θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ • MonoidAlgebra.of ℤ G s) ≠ 0 := by
  let _ : Algebra ℤ[G] (minusGroupRing ℤ_[2] C (π conj)) :=
    ((Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single (π conj) (1 : ℤ_[2]) + 1})).comp
      ((MonoidAlgebra.mapDomainRingHom ℤ_[2] π).comp
        (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℤ_[2])).toRingHom)).toAlgebra
  intro hzero
  let evalC : ℤ_[2][C] →+* O :=
    (MonoidAlgebra.lift ℤ_[2] O C ((Units.coeHom O).comp ψ)).toRingHom
  have hevalC_kill : ∀ x ∈ Ideal.span {MonoidAlgebra.single (π conj) (1 : ℤ_[2]) + 1},
      evalC x = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨q, rfl⟩ := hx
    rw [map_mul, map_add, map_one]
    have h1 : evalC (MonoidAlgebra.single (π conj) (1 : ℤ_[2])) = -1 := by
      change (MonoidAlgebra.lift ℤ_[2] O C ((Units.coeHom O).comp ψ))
        (MonoidAlgebra.single (π conj) (1 : ℤ_[2])) = -1
      rw [MonoidAlgebra.lift_single, one_smul]
      exact hψ
    rw [h1, neg_add_cancel, zero_mul]
  let fC : minusGroupRing ℤ_[2] C (π conj) →+* O :=
    Ideal.Quotient.lift _ evalC hevalC_kill
  have hf0 : fC (algebraMap ℤ[G] (minusGroupRing ℤ_[2] C (π conj))
      (∑ s : G, θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ • MonoidAlgebra.of ℤ G s)) = 0 := by
    rw [hzero, map_zero]
  have hf_eq : fC (algebraMap ℤ[G] (minusGroupRing ℤ_[2] C (π conj))
      (∑ s : G, θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ • MonoidAlgebra.of ℤ G s)) =
      ∑ s : G, (θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ : O) * ((ψ.comp π) s : O) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change Ideal.Quotient.lift _ evalC hevalC_kill
      (Ideal.Quotient.mk _ (MonoidAlgebra.mapDomain π
        ((MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℤ_[2]))
          (θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹ • MonoidAlgebra.single s (1 : ℤ))))) = _
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.mapAlgHom_single,
      MonoidAlgebra.mapDomain_single]
    change (MonoidAlgebra.lift ℤ_[2] O C ((Units.coeHom O).comp ψ))
      (MonoidAlgebra.single (π s) ((Algebra.ofId ℤ ℤ_[2]) (θ ((layerLabelEquiv (ℓ := 2) b s).val)⁻¹))) = _
    rw [MonoidAlgebra.lift_single, Algebra.smul_def]
    simp
  rw [hf_eq] at hf0
  exact (dyadic_word_sum_ne_zero_iff b hη hq₁ hq₂ hz hθ (ψ.comp π) hψ).2 hsupp hf0

end LayerBridge

end New.OddPart.DyadicWordNonvanishing
