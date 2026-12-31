import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeVal

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 2: Integral Closures, Prime Valuations, Norms, and Swap Involution on `T2FuncField F`

For any characteristic-0 field `F` and place `v : Place F`, constructs:
1. `t2IntRing v := integralClosure (placeValRing v) (T2FuncField F)`, its Dedekind domain,
   fraction ring, finite/free rank-3, and separable fraction-field extension instances.
2. `Fintype (HeightOneSpectrum (t2IntRing v))`, the normalized additive valuation
   `t2OrdAt v W : (T2FuncField F)ˣ → ℤ`, ramification index `t2RamIdx v W`, and inertia degree
   `t2InertiaDeg v W`.
3. Exact norm valuation formula `ordAt_norm_eq_sum` and fundamental identity
   `∑ W, t2RamIdx v W * t2InertiaDeg v W = 3`.
4. Pullback along `t2Proj2 F` (`t2Proj2Place`, `t2Proj2RamIdx`) and the exact symmetry involution
   `t2SwapPair : T2PlacePair F → T2PlacePair F` preserving valuations and `placeDeg * t2InertiaDeg`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-! ## Section 1: Integral Closure `t2IntRing v` over `placeValRing v` -/

/-- The integral closure of `placeValRing v` in the cubic extension `T2FuncField F`. -/
noncomputable abbrev t2IntRing {F : Type*} [Field F] [CharZero F] (v : Place F) :
    Subalgebra (placeValRing v) (T2FuncField F) :=
  integralClosure (placeValRing v) (T2FuncField F)

instance instIsDedekindDomainT2IntRing {F : Type*} [Field F] [CharZero F] (v : Place F) :
    IsDedekindDomain (t2IntRing v) :=
  integralClosure.isDedekindDomain (placeValRing v) (QfFuncField F) (T2FuncField F)

instance instIsFractionRingT2IntRing {F : Type*} [Field F] [CharZero F] (v : Place F) :
    IsFractionRing (t2IntRing v) (T2FuncField F) :=
  integralClosure.isFractionRing_of_finite_extension (QfFuncField F) (T2FuncField F)

instance instModuleFiniteT2IntRing {F : Type*} [Field F] [CharZero F] (v : Place F) :
    Module.Finite (placeValRing v) (t2IntRing v) :=
  IsIntegralClosure.finite (placeValRing v) (QfFuncField F) (T2FuncField F) (t2IntRing v)

instance instIsTorsionFreePlaceValRingT2 {F : Type*} [Field F] [CharZero F] (v : Place F) :
    Module.IsTorsionFree (placeValRing v) (T2FuncField F) :=
  Module.IsTorsionFree.of_smul_eq_zero fun r z h => by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.mp h with hr | hz
    · left
      have h0 : algebraMap (QfFuncField F) (T2FuncField F) r.val = 0 := hr
      exact Subtype.ext ((algebraMap (QfFuncField F) (T2FuncField F)).injective (by simpa using h0))
    · exact Or.inr hz

instance instModuleFreeT2IntRing {F : Type*} [Field F] [CharZero F] (v : Place F) :
    Module.Free (placeValRing v) (t2IntRing v) :=
  IsIntegralClosure.module_free (placeValRing v) (QfFuncField F) (T2FuncField F) (t2IntRing v)

instance instIsIntegralT2IntRing {F : Type*} [Field F] [CharZero F] (v : Place F) :
    Algebra.IsIntegral (placeValRing v) (t2IntRing v) :=
  Algebra.IsIntegral.of_finite (placeValRing v) (t2IntRing v)

noncomputable instance instAlgebraBaseT2IntRing {F : Type*} [Field F] [CharZero F] (v : Place F) :
    Algebra F (t2IntRing v) :=
  ((algebraMap (placeValRing v) (t2IntRing v)).comp (algebraMap F (placeValRing v))).toAlgebra

instance instScalarTowerBaseValT2Int {F : Type*} [Field F] [CharZero F] (v : Place F) :
    IsScalarTower F (placeValRing v) (t2IntRing v) := by
  refine ⟨fun c r z => Subtype.ext ?_⟩
  simp only [Algebra.smul_def]
  change (algebraMap (placeValRing v) (t2IntRing v) (algebraMap F (placeValRing v) c * r) * z).val =
    (algebraMap (placeValRing v) (t2IntRing v) (algebraMap F (placeValRing v) c) *
      (algebraMap (placeValRing v) (t2IntRing v) r * z)).val
  rw [map_mul, mul_assoc]

instance instScalarTowerBaseT2IntField {F : Type*} [Field F] [CharZero F] (v : Place F) :
    IsScalarTower F (t2IntRing v) (T2FuncField F) :=
  IsScalarTower.of_algebraMap_eq fun c => ((t2Proj1 F).commutes c).symm

instance instFaithfulSMulValT2Int {F : Type*} [Field F] [CharZero F] (v : Place F) :
    FaithfulSMul (placeValRing v) (t2IntRing v) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  intro r1 r2 h
  have h1 : algebraMap (QfFuncField F) (T2FuncField F) r1.val =
      algebraMap (QfFuncField F) (T2FuncField F) r2.val := congrArg Subtype.val h
  exact Subtype.ext ((algebraMap (QfFuncField F) (T2FuncField F)).injective h1)

instance instIsTorsionFreeValT2Int {F : Type*} [Field F] [CharZero F] (v : Place F) :
    Module.IsTorsionFree (placeValRing v) (t2IntRing v) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun r a h => ?_
  have h0 : algebraMap (placeValRing v) (t2IntRing v) r * a = 0 := by
    rwa [← Algebra.smul_def]
  rcases mul_eq_zero.mp h0 with hr | ha
  · left
    exact (faithfulSMul_iff_algebraMap_injective (placeValRing v) (t2IntRing v)).mp
      inferInstance (by rwa [map_zero])
  · exact Or.inr ha

theorem t2IntRing_injective_T2 {F : Type*} [Field F] [CharZero F] (v : Place F) :
    Function.Injective (algebraMap (t2IntRing v) (T2FuncField F)) :=
  Subtype.val_injective

/-- Convenience unit homomorphisms for `t2Proj1`, `t2Proj2`, and `t2Swap`. -/
noncomputable def t2Proj1U (F : Type*) [Field F] [CharZero F] :
    (QfFuncField F)ˣ →* (T2FuncField F)ˣ :=
  Units.map (t2Proj1 F).toRingHom.toMonoidHom

noncomputable def t2Proj2U (F : Type*) [Field F] [CharZero F] :
    (QfFuncField F)ˣ →* (T2FuncField F)ˣ :=
  Units.map (t2Proj2 F).toRingHom.toMonoidHom

noncomputable def t2SwapU (F : Type*) [Field F] [CharZero F] :
    (T2FuncField F)ˣ ≃* (T2FuncField F)ˣ :=
  Units.mapEquiv (t2Swap F).toRingEquiv.toMulEquiv

theorem t2SwapU_proj1 (F : Type*) [Field F] [CharZero F] (f : (QfFuncField F)ˣ) :
    t2SwapU F (t2Proj1U F f) = t2Proj2U F f := by
  ext; exact t2Swap_proj1 F f.val

theorem t2SwapU_proj2 (F : Type*) [Field F] [CharZero F] (f : (QfFuncField F)ˣ) :
    t2SwapU F (t2Proj2U F f) = t2Proj1U F f := by
  ext; exact t2Swap_proj2 F f.val

theorem t2SwapU_invol (F : Type*) [Field F] [CharZero F] (z : (T2FuncField F)ˣ) :
    t2SwapU F (t2SwapU F z) = z := by
  ext; exact t2SwapHom_invol F z.val

/-- Raw norm unit homomorphism `(T2FuncField F)ˣ →* (QfFuncField F)ˣ`. -/
noncomputable def t2NormRaw (F : Type*) [Field F] [CharZero F] :
    (T2FuncField F)ˣ →* (QfFuncField F)ˣ where
  toFun z := Units.mk0 (Algebra.norm (QfFuncField F) z.val)
    (mt Algebra.norm_eq_zero_iff.mp z.ne_zero)
  map_one' := by ext; simp
  map_mul' z1 z2 := by ext; simp [map_mul]

theorem t2Norm_eq_t2NormRaw_proj2 (F : Type*) [Field F] [CharZero F] (g : (QfFuncField F)ˣ) :
    t2Norm F g = t2NormRaw F (t2Proj2U F g) := by
  ext; exact t2Norm_val F g

/-! ## Section 2: Primes of `t2IntRing v`, `Fintype`, `t2OrdAt`, `t2RamIdx`, `t2InertiaDeg` -/

/-- Every height-one prime `W` of `t2IntRing v` lies over the maximal ideal of `placeValRing v`. -/
theorem t2Prime_comap_eq_maximalIdeal {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    W.asIdeal.comap (algebraMap (placeValRing v) (t2IntRing v)) =
      IsLocalRing.maximalIdeal (placeValRing v) := by
  have hmaxW : W.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime W.ne_bot W.isPrime
  have hmaxC : (W.asIdeal.comap (algebraMap (placeValRing v) (t2IntRing v))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap (placeValRing v) (t2IntRing v))
      (Algebra.IsIntegral.isIntegral (R := placeValRing v) (A := t2IntRing v)) W.asIdeal
  exact IsLocalRing.eq_maximalIdeal hmaxC

instance instLiesOverT2Prime {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    W.asIdeal.LiesOver (IsLocalRing.maximalIdeal (placeValRing v)) :=
  ⟨(t2Prime_comap_eq_maximalIdeal v W).symm⟩

/-- Every height-one prime `W` of `t2IntRing v` divides the image of any uniformizer of `v`,
so `HeightOneSpectrum (t2IntRing v)` is finite! -/
noncomputable instance instFintypeT2Primes {F : Type*} [Field F] [CharZero F] (v : Place F) :
    Fintype (IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) := by
  let π := Classical.choose (exists_uniformizer_place v)
  have hπ_ord : ordAt v π = 1 := Classical.choose_spec (exists_uniformizer_place v)
  have hπ_mem : π.val ∈ placeValRing v := (mem_placeValRing_iff v π.ne_zero).mpr (by
    have hu : Units.mk0 π.val π.ne_zero = π := by ext; rfl
    rw [hu, hπ_ord]; omega)
  let πR : placeValRing v := ⟨π.val, hπ_mem⟩
  let πS : t2IntRing v := algebraMap (placeValRing v) (t2IntRing v) πR
  have hπS_ne : πS ≠ 0 := fun h0 => by
    have h1 : algebraMap (QfFuncField F) (T2FuncField F) π.val = 0 := congrArg Subtype.val h0
    exact π.ne_zero ((algebraMap (QfFuncField F) (T2FuncField F)).injective (by rwa [map_zero]))
  let Iπ : Ideal (t2IntRing v) := Ideal.span ({πS} : Set (t2IntRing v))
  have hIπ_ne : Iπ ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hπS_ne
  let S : Finset (Ideal (t2IntRing v)) := (UniqueFactorizationMonoid.normalizedFactors Iπ).toFinset
  have hmem : ∀ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), W.asIdeal ∈ S := by
    intro W
    have hπR_max : πR ∈ IsLocalRing.maximalIdeal (placeValRing v) := by
      rw [mem_maximalIdeal_placeValRing_iff]
      right; refine ⟨π.ne_zero, ?_⟩
      have hu : Units.mk0 π.val π.ne_zero = π := by ext; rfl
      rw [hu, hπ_ord]; omega
    have hπS_W : πS ∈ W.asIdeal := by
      rw [← t2Prime_comap_eq_maximalIdeal v W] at hπR_max
      exact hπR_max
    have hdvd : W.asIdeal ∣ Iπ := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hπS_W
    rw [Multiset.mem_toFinset]
    have hrel := UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors W.ne_bot hIπ_ne
    have hle := hrel.mp hdvd
    have hself : W.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors W.asIdeal := by
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible W.prime.irreducible,
        normalize_eq, Multiset.mem_singleton]
    exact Multiset.mem_of_le hle hself
  exact Fintype.ofInjective (fun W => (⟨W.asIdeal, hmem W⟩ : S))
    (fun W1 W2 h => IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h))

/-- Normalized additive valuation `t2OrdAt v W : (T2FuncField F)ˣ → ℤ` at a prime `W` of `t2IntRing v`. -/
noncomputable def t2OrdAt {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) (z : (T2FuncField F)ˣ) : ℤ :=
  -(WithZero.log (W.valuation (T2FuncField F) z.val))

theorem t2OrdAt_mul {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (z1 z2 : (T2FuncField F)ˣ) :
    t2OrdAt v W (z1 * z2) = t2OrdAt v W z1 + t2OrdAt v W z2 := by
  simp only [t2OrdAt, Units.val_mul, map_mul]
  have h1 : W.valuation (T2FuncField F) z1.val ≠ 0 := (Valuation.ne_zero_iff _).mpr z1.ne_zero
  have h2 : W.valuation (T2FuncField F) z2.val ≠ 0 := (Valuation.ne_zero_iff _).mpr z2.ne_zero
  rw [WithZero.log_mul h1 h2]
  ring

theorem t2OrdAt_one {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    t2OrdAt v W 1 = 0 := by
  have h := t2OrdAt_mul v W 1 1; rw [mul_one] at h; omega

theorem t2OrdAt_inv {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) (z : (T2FuncField F)ˣ) :
    t2OrdAt v W z⁻¹ = -t2OrdAt v W z := by
  have h := t2OrdAt_mul v W z z⁻¹; rw [mul_inv_cancel, t2OrdAt_one] at h; omega

theorem t2OrdAt_div {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (z1 z2 : (T2FuncField F)ˣ) :
    t2OrdAt v W (z1 / z2) = t2OrdAt v W z1 - t2OrdAt v W z2 := by
  rw [div_eq_mul_inv, t2OrdAt_mul, t2OrdAt_inv]; ring

theorem t2OrdAt_pow {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (z : (T2FuncField F)ˣ) (n : ℕ) :
    t2OrdAt v W (z ^ n) = (n : ℤ) * t2OrdAt v W z := by
  induction n with
  | zero => simp [t2OrdAt_one]
  | succ k ih => rw [pow_succ, t2OrdAt_mul, ih]; push_cast; ring

theorem t2OrdAt_val {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    {a : t2IntRing v} (ha : a ≠ 0) :
    t2OrdAt v W (Units.mk0 a.val (fun h0 => ha (Subtype.ext h0))) =
      (multiplicity W.asIdeal (Ideal.span ({a} : Set (t2IntRing v))) : ℤ) := by
  simp only [t2OrdAt, Units.val_mk0]
  change -(WithZero.log (W.valuation (T2FuncField F) (algebraMap (t2IntRing v) (T2FuncField F) a))) = _
  simp only [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity W ha,
    WithZero.log_exp, neg_neg]

theorem t2OrdAt_algebraMap {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    {a : t2IntRing v} (ha : a ≠ 0) :
    t2OrdAt v W (Units.mk0 (algebraMap (t2IntRing v) (T2FuncField F) a)
      (fun h0 => ha (t2IntRing_injective_T2 v (by rwa [map_zero])))) =
      (multiplicity W.asIdeal (Ideal.span ({a} : Set (t2IntRing v))) : ℤ) :=
  t2OrdAt_val v W ha

theorem t2OrdAt_ultrametric {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    {x y : T2FuncField F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (t2OrdAt v W (Units.mk0 x hx)) (t2OrdAt v W (Units.mk0 y hy)) ≤
      t2OrdAt v W (Units.mk0 (x + y) hxy) := by
  have h1 : W.valuation (T2FuncField F) x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have h2 : W.valuation (T2FuncField F) y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have h3 : W.valuation (T2FuncField F) (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxy
  have hle := W.valuation (T2FuncField F) |>.map_add x y
  rcases le_max_iff.mp hle with hle1 | hle2
  · have hlog : WithZero.log (W.valuation (T2FuncField F) (x + y)) ≤
        WithZero.log (W.valuation (T2FuncField F) x) := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log h3, WithZero.exp_log h1]; exact hle1
    simp only [t2OrdAt, Units.val_mk0]
    exact le_trans (min_le_left _ _) (neg_le_neg hlog)
  · have hlog : WithZero.log (W.valuation (T2FuncField F) (x + y)) ≤
        WithZero.log (W.valuation (T2FuncField F) y) := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log h3, WithZero.exp_log h2]; exact hle2
    simp only [t2OrdAt, Units.val_mk0]
    exact le_trans (min_le_right _ _) (neg_le_neg hlog)

theorem t2OrdAt_algebraMap_base {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (c : F) (hc : algebraMap F (T2FuncField F) c ≠ 0) :
    t2OrdAt v W (Units.mk0 (algebraMap F (T2FuncField F) c) hc) = 0 := by
  have hcF : c ≠ 0 := fun h0 => hc (by rw [h0, map_zero])
  have hc_unit : IsUnit (algebraMap F (t2IntRing v) c) :=
    (isUnit_iff_ne_zero.mpr hcF).map (algebraMap F (t2IntRing v))
  have hc_ne : algebraMap F (t2IntRing v) c ≠ 0 := hc_unit.ne_zero
  have hu : Units.mk0 (algebraMap F (T2FuncField F) c) hc =
      Units.mk0 (algebraMap (t2IntRing v) (T2FuncField F) (algebraMap F (t2IntRing v) c))
        (fun h0 => hc_ne (t2IntRing_injective_T2 v (by rwa [map_zero]))) := by
    ext; exact (IsScalarTower.algebraMap_apply F (t2IntRing v) (T2FuncField F) c)
  rw [hu, t2OrdAt_algebraMap v W hc_ne]
  have htop : Ideal.span ({algebraMap F (t2IntRing v) c} : Set (t2IntRing v)) = ⊤ :=
    Ideal.span_singleton_eq_top.mpr hc_unit
  rw [htop]
  have hndvd : ¬ W.asIdeal ∣ (⊤ : Ideal (t2IntRing v)) := fun hd =>
    W.isPrime.ne_top (top_unique (Ideal.dvd_iff_le.mp hd))
  simp [multiplicity_eq_zero_of_not_dvd hndvd]

/-- Uniformizer existence at any prime `W` of `t2IntRing v`: `∃ π, t2OrdAt v W π = 1`. -/
theorem exists_uniformizer_t2Prime {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    ∃ π : t2IntRing v, ∃ hπ : π ≠ 0,
      t2OrdAt v W (Units.mk0 (algebraMap (t2IntRing v) (T2FuncField F) π)
        (fun h0 => hπ (t2IntRing_injective_T2 v (by rwa [map_zero])))) = 1 := by
  have hlt : W.asIdeal ^ 2 < W.asIdeal := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) fun heq => ?_
    have h1 : W.asIdeal ^ 2 = W.asIdeal * W.asIdeal := sq W.asIdeal
    have h2 : W.asIdeal * W.asIdeal = W.asIdeal * ⊤ := by rw [← h1, heq, Ideal.mul_top]
    exact W.isPrime.ne_top (mul_left_cancel₀ W.ne_bot h2)
  obtain ⟨π, hπW, hπW2⟩ := IsConcreteLE.exists_of_lt hlt
  have hπ0 : π ≠ 0 := fun h0 => hπW2 (by rw [h0]; exact Ideal.zero_mem _)
  refine ⟨π, hπ0, ?_⟩
  rw [t2OrdAt_algebraMap v W hπ0]
  have hfin : FiniteMultiplicity W.asIdeal (Ideal.span ({π} : Set (t2IntRing v))) :=
    FiniteMultiplicity.of_prime_left W.prime (mt Ideal.span_singleton_eq_bot.mp hπ0)
  have hge1 : 1 ≤ multiplicity W.asIdeal (Ideal.span ({π} : Set (t2IntRing v))) := by
    rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem]
    exact hπW
  have hlt2 : ¬ (2 ≤ multiplicity W.asIdeal (Ideal.span ({π} : Set (t2IntRing v)))) := by
    intro hge2
    rw [← hfin.pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem] at hge2
    exact hπW2 hge2
  omega

/-- Packaged `DiscVal F (T2FuncField F)` associated to any prime `W` of `t2IntRing v`. -/
noncomputable def t2PrimeDiscVal {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    DiscVal F (T2FuncField F) where
  val := t2OrdAt v W
  val_mul := t2OrdAt_mul v W
  trivial_base := t2OrdAt_algebraMap_base v W
  ultrametric := t2OrdAt_ultrametric v W
  nontrivial := by
    obtain ⟨π, hπ0, hπ1⟩ := exists_uniformizer_t2Prime v W
    exact ⟨_, by rw [hπ1]; norm_num⟩

/-- Ramification index `e(W | v)` = multiplicity of `W` in `m_v * t2IntRing v`. -/
noncomputable def t2RamIdx {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) : ℕ :=
  multiplicity W.asIdeal (Ideal.map (algebraMap (placeValRing v) (t2IntRing v))
    (IsLocalRing.maximalIdeal (placeValRing v)))

/-- Inertia degree `f(W | v) = [t2IntRing v / W : placeValRing v / m_v]`. -/
noncomputable def t2InertiaDeg {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) : ℕ :=
  W.asIdeal.inertiaDeg (placeValRing v)

theorem t2InertiaDeg_pos {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    0 < t2InertiaDeg v W :=
  Ideal.inertiaDeg_pos W.asIdeal (placeValRing v)

theorem t2RamIdx_pos {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    0 < t2RamIdx v W := by
  have hm_ne : IsLocalRing.maximalIdeal (placeValRing v) ≠ ⊥ :=
    IsDiscreteValuationRing.not_a_field (placeValRing v)
  obtain ⟨r, hr_mem, hr0⟩ : ∃ r ∈ IsLocalRing.maximalIdeal (placeValRing v), r ≠ 0 := by
    by_contra h; push Not at h
    exact hm_ne (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (h x hx))
  have hmap_ne : Ideal.map (algebraMap (placeValRing v) (t2IntRing v))
      (IsLocalRing.maximalIdeal (placeValRing v)) ≠ ⊥ := by
    intro hbot
    have hmem := Ideal.mem_map_of_mem (algebraMap (placeValRing v) (t2IntRing v)) hr_mem
    rw [hbot] at hmem
    have h0 := Ideal.mem_bot.mp hmem
    exact hr0 ((faithfulSMul_iff_algebraMap_injective (placeValRing v) (t2IntRing v)).mp
      inferInstance (by rwa [map_zero]))
  have hfin : FiniteMultiplicity W.asIdeal (Ideal.map (algebraMap (placeValRing v) (t2IntRing v))
      (IsLocalRing.maximalIdeal (placeValRing v))) :=
    FiniteMultiplicity.of_prime_left W.prime hmap_ne
  have h1 : 1 ≤ multiplicity W.asIdeal (Ideal.map (algebraMap (placeValRing v) (t2IntRing v))
      (IsLocalRing.maximalIdeal (placeValRing v))) := by
    rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one,
      Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, t2Prime_comap_eq_maximalIdeal v W]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one h1

/-- Exact formula `t2OrdAt v W (t2Proj1U F f) = t2RamIdx v W * ordAt v f` for all `f : (QfFuncField F)ˣ`. -/
theorem t2OrdAt_t2Proj1 {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (f : (QfFuncField F)ˣ) :
    t2OrdAt v W (t2Proj1U F f) = (t2RamIdx v W : ℤ) * ordAt v f := by
  have hval_r : ∀ (r : placeValRing v) (hr : r ≠ 0),
      t2OrdAt v W (t2Proj1U F (Units.mk0 r.val (fun h0 => hr (Subtype.ext h0)))) =
        (t2RamIdx v W : ℤ) * ordAt v (Units.mk0 r.val (fun h0 => hr (Subtype.ext h0))) := by
    intro r hr
    have hrK : r.val ≠ 0 := fun h0 => hr (Subtype.ext h0)
    have hrS : algebraMap (placeValRing v) (t2IntRing v) r ≠ 0 := fun h0 =>
      hr ((faithfulSMul_iff_algebraMap_injective (placeValRing v) (t2IntRing v)).mp
        inferInstance (by rwa [map_zero]))
    have hu : t2Proj1U F (Units.mk0 r.val hrK) =
        Units.mk0 (algebraMap (t2IntRing v) (T2FuncField F) (algebraMap (placeValRing v) (t2IntRing v) r))
          (fun h0 => hrS (t2IntRing_injective_T2 v (by rwa [map_zero]))) := by
      ext; rfl
    rw [hu, t2OrdAt_algebraMap v W hrS, ← multiplicity_maximalIdeal_placeValRing v r hrK]
    -- `Ideal.span {r} = m_v ^ n` in the DVR `placeValRing v`!
    obtain ⟨π, hπ_ord⟩ := exists_uniformizer_place v
    have hπ_mem : π.val ∈ placeValRing v := (mem_placeValRing_iff v π.ne_zero).mpr (by
      have h1 : Units.mk0 π.val π.ne_zero = π := by ext; rfl
      rw [h1, hπ_ord]; omega)
    let πR : placeValRing v := ⟨π.val, hπ_mem⟩
    have hm_ne : IsLocalRing.maximalIdeal (placeValRing v) ≠ ⊥ :=
      IsDiscreteValuationRing.not_a_field (placeValRing v)
    let n : ℕ := multiplicity (IsLocalRing.maximalIdeal (placeValRing v))
      (Ideal.span ({r} : Set (placeValRing v)))
    have hspan_r : Ideal.span ({r} : Set (placeValRing v)) =
        (IsLocalRing.maximalIdeal (placeValRing v)) ^ n := by
      have hord_n : (n : ℤ) = ordAt v (Units.mk0 r.val hrK) :=
        multiplicity_maximalIdeal_placeValRing v r hrK
      have hmax_span : IsLocalRing.maximalIdeal (placeValRing v) =
          Ideal.span ({πR} : Set (placeValRing v)) := by
        apply le_antisymm
        · intro y hy
          by_cases hy0 : y.val = 0
          · have : y = 0 := Subtype.ext hy0; rw [this]; exact Ideal.zero_mem _
          · have hy_pos : 0 < ordAt v (Units.mk0 y.val hy0) := by
              rcases (mem_maximalIdeal_placeValRing_iff v y).mp hy with h0 | ⟨_, hp⟩
              · exact absurd h0 hy0
              · exact hp
            have hq0 : y.val / π.val ≠ 0 := div_ne_zero hy0 π.ne_zero
            have hq_mem : y.val / π.val ∈ placeValRing v := (mem_placeValRing_iff v hq0).mpr (by
              have h1 : Units.mk0 (y.val / π.val) hq0 = Units.mk0 y.val hy0 / π := by ext; simp
              rw [h1, ordAt_div, hπ_ord]; omega)
            rw [Ideal.mem_span_singleton]
            exact ⟨⟨y.val / π.val, hq_mem⟩, Subtype.ext (mul_div_cancel₀ y.val π.ne_zero).symm⟩
        · rw [Ideal.span_singleton_le_iff_mem, mem_maximalIdeal_placeValRing_iff]
          right; refine ⟨π.ne_zero, ?_⟩
          have h1 : Units.mk0 π.val π.ne_zero = π := by ext; rfl
          rw [h1, hπ_ord]; omega
      rw [hmax_span, Ideal.span_singleton_pow]
      have hu0 : r.val / π.val ^ n ≠ 0 := div_ne_zero hrK (pow_ne_zero n π.ne_zero)
      have hu_ord : ordAt v (Units.mk0 (r.val / π.val ^ n) hu0) = 0 := by
        have h1 : Units.mk0 (r.val / π.val ^ n) hu0 = Units.mk0 r.val hrK / π ^ n := by ext; simp
        rw [h1, ordAt_div, ordAt_pow, hπ_ord, mul_one, hord_n, sub_self]
      have hu_mem : r.val / π.val ^ n ∈ placeValRing v := (mem_placeValRing_iff v hu0).mpr (by omega)
      have hu_inv : (r.val / π.val ^ n)⁻¹ ∈ placeValRing v :=
        (mem_placeValRing_iff v (inv_ne_zero hu0)).mpr (by
          have h1 : Units.mk0 (r.val / π.val ^ n)⁻¹ (inv_ne_zero hu0) =
              (Units.mk0 (r.val / π.val ^ n) hu0)⁻¹ := by ext; rfl
          rw [h1, ordAt_inv, hu_ord]; omega)
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨⟨r.val / π.val ^ n, hu_mem⟩, Subtype.ext (mul_div_cancel₀ r.val (pow_ne_zero n π.ne_zero)).symm⟩
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        refine ⟨⟨(r.val / π.val ^ n)⁻¹, hu_inv⟩, Subtype.ext ?_⟩
        change π.val ^ n = r.val * (r.val / π.val ^ n)⁻¹
        field_simp [hrK, pow_ne_zero n π.ne_zero]
    have hmap_span : Ideal.span ({algebraMap (placeValRing v) (t2IntRing v) r} : Set (t2IntRing v)) =
        (Ideal.map (algebraMap (placeValRing v) (t2IntRing v))
          (IsLocalRing.maximalIdeal (placeValRing v))) ^ n := by
      rw [← Set.image_singleton, ← Ideal.map_span, hspan_r, Ideal.map_pow]
    rw [hmap_span, multiplicity_pow W.prime]
    change ((n * t2RamIdx v W : ℕ) : ℤ) = (t2RamIdx v W : ℤ) * (n : ℤ)
    push_cast; ring
  obtain ⟨r1, r2, hr2, hdiv⟩ := IsFractionRing.div_surjective (A := placeValRing v) f.val
  have hr2_ne : r2 ≠ 0 := nonZeroDivisors.ne_zero hr2
  have hr1_ne : r1 ≠ 0 := fun h0 => f.ne_zero (by rw [← hdiv, h0, map_zero, zero_div])
  have hr1K : r1.val ≠ 0 := fun h0 => hr1_ne (Subtype.ext h0)
  have hr2K : r2.val ≠ 0 := fun h0 => hr2_ne (Subtype.ext h0)
  have hf_eq : f = Units.mk0 r1.val hr1K / Units.mk0 r2.val hr2K := by
    ext; exact hdiv.symm
  rw [hf_eq, map_div, t2OrdAt_div, ordAt_div, hval_r r1 hr1_ne, hval_r r2 hr2_ne]
  ring

private lemma finrank_residueField_eq_quot {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (M : Ideal A) [M.IsMaximal] :
    Module.finrank F M.ResidueField = Module.finrank F (A ⧸ M) := by
  let f : (A ⧸ M) →ₗ[F] M.ResidueField :=
    (IsScalarTower.toAlgHom F (A ⧸ M) M.ResidueField).toLinearMap
  have hinj : Function.Injective f := by
    let : Field (A ⧸ M) := Ideal.Quotient.field M
    exact (algebraMap (A ⧸ M) M.ResidueField).injective
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ M) z
    let : Field (A ⧸ M) := Ideal.Quotient.field M
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    refine ⟨a * b⁻¹, ?_⟩
    change algebraMap (A ⧸ M) M.ResidueField (a * b⁻¹) =
      algebraMap (A ⧸ M) M.ResidueField a / algebraMap (A ⧸ M) M.ResidueField b
    rw [map_mul, map_inv₀, div_eq_mul_inv]
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq.symm

private lemma inertiaDeg_field_eq_finrank {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (M : Ideal A) [M.IsMaximal] :
    M.inertiaDeg F = Module.finrank F (A ⧸ M) := by
  have : M.LiesOver (⊥ : Ideal F) := ⟨((Ideal.eq_bot_or_top (M.under F)).resolve_right fun htop => by
      have h1 : (1 : F) ∈ M.under F := by rw [htop]; trivial
      exact Ideal.IsMaximal.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem M
        (by simpa [Ideal.under_def] using h1) isUnit_one)).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver (⊥ : Ideal F) M
  rw [Ideal.inertiaDeg_eq (⊥ : Ideal F) M, ← finrank_residueField_eq_quot M]
  let eF : F ≃ₐ[F] (⊥ : Ideal F).ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom F F (⊥ : Ideal F).ResidueField)
      ⟨(algebraMap F (⊥ : Ideal F).ResidueField).injective, by
        intro z
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := F ⧸ (⊥ : Ideal F)) z
        obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective b
        have hb0 : b0 ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hb (by rw [h0, map_zero])
        refine ⟨a0 / b0, ?_⟩
        change algebraMap F (⊥ : Ideal F).ResidueField (a0 / b0) = _
        rw [map_div₀]
        rfl⟩
  exact Algebra.finrank_eq_of_equiv_equiv eF.symm.toRingEquiv (RingEquiv.refl _) (RingHom.ext fun x => by
    obtain ⟨c, rfl⟩ := eF.surjective x
    change algebraMap F M.ResidueField (eF.symm (eF c)) =
      algebraMap (⊥ : Ideal F).ResidueField M.ResidueField (eF c)
    rw [eF.symm_apply_apply]
    exact IsScalarTower.algebraMap_apply F (⊥ : Ideal F).ResidueField M.ResidueField c)

/-- Tower-law residue-field degree: `finrank F (t2IntRing v / W) = placeDeg v * t2InertiaDeg v W`. -/
theorem finrank_t2IntRing_quot {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    Module.finrank F (t2IntRing v ⧸ W.asIdeal) = placeDeg v * t2InertiaDeg v W := by
  have : W.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime W.ne_bot W.isPrime
  have htower := Ideal.inertiaDeg_tower (R := F) (S := placeValRing v) (T := t2IntRing v)
    (IsLocalRing.maximalIdeal (placeValRing v)) W.asIdeal
  rw [← inertiaDeg_field_eq_finrank W.asIdeal, htower,
    inertiaDeg_field_eq_finrank (IsLocalRing.maximalIdeal (placeValRing v)),
    finrank_placeValRing_quot v]
  rfl

/-! ## Section 3: Exact Norm Valuation Formula and Fundamental Identity `∑ e f = 3` -/

section RelNormSection

noncomputable local instance {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K] :
    Algebra (FractionRing R) K := FractionRing.liftAlgebra R K

private lemma isSeparable_fractionRing_t2IntRing {F : Type*} [Field F] [CharZero F]
    (v : Place F) :
    Algebra.IsSeparable (FractionRing (placeValRing v)) (FractionRing (t2IntRing v)) := by
  have hchar0 : CharZero (FractionRing (placeValRing v)) := by
    have hinj : Function.Injective (algebraMap F (FractionRing (placeValRing v))) := by
      have h1 : Function.Injective (algebraMap (placeValRing v) (FractionRing (placeValRing v))) :=
        IsFractionRing.injective (placeValRing v) (FractionRing (placeValRing v))
      have h2 : Function.Injective (algebraMap F (placeValRing v)) := fun c1 c2 hc =>
        (algebraMap F (QfFuncField F)).injective (congrArg Subtype.val hc)
      exact h1.comp h2
    exact charZero_of_injective_algebraMap hinj
  let e1 : FractionRing (placeValRing v) ≃ₐ[placeValRing v] QfFuncField F :=
    FractionRing.algEquiv (placeValRing v) (QfFuncField F)
  let e2 : FractionRing (t2IntRing v) ≃ₐ[t2IntRing v] T2FuncField F :=
    FractionRing.algEquiv (t2IntRing v) (T2FuncField F)
  have hcomm : ∀ x : FractionRing (placeValRing v),
      e2 (algebraMap (FractionRing (placeValRing v)) (FractionRing (t2IntRing v)) x) =
        algebraMap (QfFuncField F) (T2FuncField F) (e1 x) :=
    fun x => (IsFractionRing.algEquiv_commutes e1 e2 x).symm
  have halg : Algebra.IsAlgebraic (FractionRing (placeValRing v)) (FractionRing (t2IntRing v)) := by
    refine ⟨fun y => ?_⟩
    have hy_alg : IsAlgebraic (QfFuncField F) (e2 y) :=
      Algebra.IsAlgebraic.isAlgebraic (e2 y)
    rcases hy_alg with ⟨p, hp0, hp_root⟩
    let q : Polynomial (FractionRing (placeValRing v)) := p.map e1.symm.toRingHom
    have hq0 : q ≠ 0 := by
      intro h0
      apply hp0
      have := congrArg (Polynomial.map e1.toRingHom) h0
      rw [Polynomial.map_map] at this
      have hcomp : e1.toRingHom.comp e1.symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun z => e1.apply_symm_apply z
      rw [hcomp, Polynomial.map_id, Polynomial.map_zero] at this
      exact this
    refine ⟨q, hq0, ?_⟩
    apply e2.injective
    rw [map_zero, Polynomial.aeval_def]
    change e2.toRingHom (Polynomial.eval₂ (algebraMap (FractionRing (placeValRing v))
        (FractionRing (t2IntRing v))) y q) = 0
    rw [Polynomial.hom_eval₂]
    have hring : e2.toRingHom.comp (algebraMap (FractionRing (placeValRing v))
        (FractionRing (t2IntRing v))) =
        (algebraMap (QfFuncField F) (T2FuncField F)).comp e1.toRingHom :=
      RingHom.ext fun x => hcomm x
    rw [hring, Polynomial.eval₂_map]
    have hcomp : ((algebraMap (QfFuncField F) (T2FuncField F)).comp e1.toRingHom).comp
        e1.symm.toRingHom = algebraMap (QfFuncField F) (T2FuncField F) :=
      RingHom.ext fun z => by simp [e1.apply_symm_apply]
    rw [hcomp]
    exact hp_root
  constructor
  intro x
  have hint : IsIntegral (FractionRing (placeValRing v)) x :=
    (isAlgebraic_iff_isIntegral (K := FractionRing (placeValRing v))).mp (halg.isAlgebraic x)
  exact (minpoly.irreducible hint).separable

/-- **Exact Norm Valuation Formula**:
For every place `v : Place F` and every `z : (T2FuncField F)ˣ`,
`ordAt v (norm z) = ∑ W | v, f(W | v) * ord_W(z)`! -/
theorem ordAt_norm_eq_sum {F : Type*} [Field F] [CharZero F]
    (v : Place F) (z : (T2FuncField F)ˣ) :
    ordAt v (t2NormRaw F z) =
      ∑ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
        (t2InertiaDeg v W : ℤ) * t2OrdAt v W z := by
  have : Algebra.IsSeparable (FractionRing (placeValRing v)) (FractionRing (t2IntRing v)) :=
    isSeparable_fractionRing_t2IntRing v
  have hint_eq : ∀ (a : t2IntRing v) (ha : a ≠ 0),
      let haK : algebraMap (t2IntRing v) (T2FuncField F) a ≠ 0 :=
        fun h0 => ha (t2IntRing_injective_T2 v (by rwa [map_zero]))
      ordAt v (t2NormRaw F (Units.mk0 _ haK)) =
        ∑ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
          (t2InertiaDeg v W : ℤ) * t2OrdAt v W (Units.mk0 _ haK) := by
    intro a ha haK
    let Ia : Ideal (t2IntRing v) := Ideal.span ({a} : Set (t2IntRing v))
    have hIa_ne : Ia ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
    let nf : Multiset (Ideal (t2IntRing v)) := UniqueFactorizationMonoid.normalizedFactors Ia
    have hprod : nf.prod = Ia := Ideal.prod_normalizedFactors_eq_self hIa_ne
    have hrel_prod : Ideal.relNorm (placeValRing v) Ia =
        (nf.map (Ideal.relNorm (placeValRing v))).prod := by
      rw [← hprod, map_multiset_prod]
    have hrel_fac : ∀ P ∈ nf, Ideal.relNorm (placeValRing v) P =
        (IsLocalRing.maximalIdeal (placeValRing v)) ^ P.inertiaDeg (placeValRing v) := by
      intro P hP
      have hP_irr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
      have hP_prime : P.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr)
      have hP_ne : P ≠ ⊥ := hP_irr.ne_zero
      let W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v) := ⟨P, hP_prime, hP_ne⟩
      have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP_ne hP_prime
      have : P.LiesOver (IsLocalRing.maximalIdeal (placeValRing v)) := instLiesOverT2Prime v W
      exact Ideal.relNorm_eq_pow_of_isMaximal (R := placeValRing v) (S := t2IntRing v)
        (P := P) (p := IsLocalRing.maximalIdeal (placeValRing v))
    have hmap_eq : nf.map (Ideal.relNorm (placeValRing v)) =
        nf.map (fun P => (IsLocalRing.maximalIdeal (placeValRing v)) ^ P.inertiaDeg (placeValRing v)) :=
      Multiset.map_congr rfl hrel_fac
    have hpow_prod : ∀ s : Multiset (Ideal (t2IntRing v)),
        (s.map (fun P => (IsLocalRing.maximalIdeal (placeValRing v)) ^ P.inertiaDeg (placeValRing v))).prod =
          (IsLocalRing.maximalIdeal (placeValRing v)) ^ (s.map (fun P => P.inertiaDeg (placeValRing v))).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons P s ih => simp [pow_add, ih]
    rw [hmap_eq, hpow_prod] at hrel_prod
    rw [Ideal.relNorm_singleton] at hrel_prod
    let nR : placeValRing v := Algebra.intNorm (placeValRing v) (t2IntRing v) a
    have hnR_map : nR.val = Algebra.norm (QfFuncField F) a.val := by
      exact Algebra.algebraMap_intNorm (A := placeValRing v) (K := QfFuncField F)
        (L := T2FuncField F) (B := t2IntRing v) a
    have hnR_ne : nR.val ≠ 0 := by
      rw [hnR_map]; exact mt Algebra.norm_eq_zero_iff.mp haK
    have hord_lhs : ordAt v (t2NormRaw F (Units.mk0 _ haK)) =
        (multiplicity (IsLocalRing.maximalIdeal (placeValRing v))
          (Ideal.span ({nR} : Set (placeValRing v))) : ℤ) := by
      rw [multiplicity_maximalIdeal_placeValRing v nR hnR_ne]
      congr 1; ext; exact hnR_map.symm
    have hm_ne : IsLocalRing.maximalIdeal (placeValRing v) ≠ ⊥ :=
      IsDiscreteValuationRing.not_a_field (placeValRing v)
    have hm_prime : Prime (IsLocalRing.maximalIdeal (placeValRing v)) :=
      Ideal.prime_of_isPrime hm_ne inferInstance
    rw [hord_lhs, hrel_prod, multiplicity_pow_self hm_ne hm_prime.not_isUnit]
    -- Convert `(nf.map inertiaDeg).sum` to `∑ W, inertiaDeg W * count W.asIdeal nf`!
    have hsum_nf : (nf.map (fun P => P.inertiaDeg (placeValRing v))).sum =
        ∑ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
          t2InertiaDeg v W * Multiset.count W.asIdeal nf := by
      have hsub : nf.toFinset ⊆ Finset.univ.image (fun W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v) => W.asIdeal) := by
        intro P hP
        rw [Multiset.mem_toFinset] at hP
        have hP_irr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
        have hP_prime : P.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr)
        exact Finset.mem_image.mpr ⟨⟨P, hP_prime, hP_irr.ne_zero⟩, Finset.mem_univ _, rfl⟩
      rw [Finset.sum_multiset_map_count]
      rw [Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun W1 _ W2 _ h => IsDedekindDomain.HeightOneSpectrum.ext h)]
        refine Finset.sum_congr rfl fun W _ => by rw [smul_eq_mul, mul_comm]; rfl
      · intro P _ hPnot
        have h0 : Multiset.count P nf = 0 := Multiset.count_eq_zero.mpr (by rwa [Multiset.mem_toFinset] at hPnot)
        simp [h0]
    rw [hsum_nf, Nat.cast_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Nat.cast_mul, t2OrdAt_algebraMap v W ha]
    congr 1
    have hfin : FiniteMultiplicity W.asIdeal Ia :=
      FiniteMultiplicity.of_prime_left W.prime hIa_ne
    have hcnt : Multiset.count W.asIdeal nf = multiplicity W.asIdeal Ia := by
      have he := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors W.prime.irreducible hIa_ne
      rw [normalize_eq, hfin.emultiplicity_eq_multiplicity] at he
      exact (Nat.cast_inj (R := ℕ∞).mp he).symm
    rw [hcnt]
  obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective (A := t2IntRing v) z.val
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := fun h0 => z.ne_zero (by rw [← hdiv, h0, map_zero, zero_div])
  have haK : algebraMap (t2IntRing v) (T2FuncField F) a ≠ 0 :=
    fun h0 => ha0 (t2IntRing_injective_T2 v (by rwa [map_zero]))
  have hbK : algebraMap (t2IntRing v) (T2FuncField F) b ≠ 0 :=
    fun h0 => hb0 (t2IntRing_injective_T2 v (by rwa [map_zero]))
  have hz_eq : z = Units.mk0 _ haK / Units.mk0 _ hbK := by ext; exact hdiv.symm
  rw [hz_eq, map_div, ordAt_div, hint_eq a ha0, hint_eq b hb0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [t2OrdAt_div]; ring

/-- **Fundamental Identity `∑ e_W f_W = 3`** for every place `v : Place F`! -/
theorem sum_t2RamIdx_mul_t2InertiaDeg {F : Type*} [Field F] [CharZero F] (v : Place F) :
    ∑ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
      t2RamIdx v W * t2InertiaDeg v W = 3 := by
  obtain ⟨π, hπ_ord⟩ := exists_uniformizer_place v
  have h1 := ordAt_norm_eq_sum v (t2Proj1U F π)
  have hnorm_eq : t2NormRaw F (t2Proj1U F π) = π ^ 3 := by
    ext
    change Algebra.norm (QfFuncField F) (algebraMap (QfFuncField F) (T2FuncField F) π.val) = π.val ^ 3
    rw [Algebra.norm_algebraMap, finrank_T2FuncField]
  rw [hnorm_eq, ordAt_pow, hπ_ord, mul_one] at h1
  have h2 : ((3 : ℕ) : ℤ) = ∑ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
      ((t2RamIdx v W * t2InertiaDeg v W : ℕ) : ℤ) := by
    rw [h1]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [t2OrdAt_t2Proj1 v W π, hπ_ord, mul_one, Nat.cast_mul, mul_comm]
  rw [← Nat.cast_sum] at h2
  exact (Int.ofNat.inj h2).symm

end RelNormSection

/-! ## Section 4: Pullback Along `t2Proj2` and Exact Swap Involution `t2SwapPair` -/

/-- Pullback of `t2OrdAt v W` along `t2Proj2 F` is a nontrivial discrete valuation on `QfFuncField F`. -/
noncomputable def t2Proj2Val {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    QfValuation F where
  val f := t2OrdAt v W (t2Proj2U F f)
  val_mul f1 f2 := by rw [map_mul, t2OrdAt_mul]
  trivial_base c hc := by
    have hmap : t2Proj2 F (algebraMap F (QfFuncField F) c) = algebraMap F (T2FuncField F) c :=
      (t2Proj2 F).commutes c
    have hcT : algebraMap F (T2FuncField F) c ≠ 0 := by
      rw [← hmap]; exact fun h0 => hc ((t2Proj2 F).injective (by rwa [map_zero]))
    have hu : t2Proj2U F (Units.mk0 (algebraMap F (QfFuncField F) c) hc) =
        Units.mk0 (algebraMap F (T2FuncField F) c) hcT := Units.ext hmap
    rw [hu, t2OrdAt_algebraMap_base v W c hcT]
  ultrametric := fun {x y} hx hy hxy => by
    have hx' : t2Proj2 F x ≠ 0 := fun h0 => hx ((t2Proj2 F).injective (by rwa [map_zero]))
    have hy' : t2Proj2 F y ≠ 0 := fun h0 => hy ((t2Proj2 F).injective (by rwa [map_zero]))
    have hxy' : t2Proj2 F x + t2Proj2 F y ≠ 0 := by
      rw [← map_add]; exact fun h0 => hxy ((t2Proj2 F).injective (by rwa [map_zero]))
    have h := t2OrdAt_ultrametric v W hx' hy' hxy'
    have hu1 : t2Proj2U F (Units.mk0 x hx) = Units.mk0 (t2Proj2 F x) hx' := by ext; rfl
    have hu2 : t2Proj2U F (Units.mk0 y hy) = Units.mk0 (t2Proj2 F y) hy' := by ext; rfl
    have hu3 : t2Proj2U F (Units.mk0 (x + y) hxy) = Units.mk0 (t2Proj2 F x + t2Proj2 F y) hxy' := by
      ext; exact map_add (t2Proj2 F) x y
    rw [hu1, hu2, hu3]; exact h
  nontrivial := by
    by_contra htriv
    push Not at htriv
    obtain ⟨π, hπ0, hπ1⟩ := exists_uniformizer_t2Prime v W
    let πT : T2FuncField F := algebraMap (t2IntRing v) (T2FuncField F) π
    have hπT0 : πT ≠ 0 := fun h0 => hπ0 (t2IntRing_injective_T2 v (by rwa [map_zero]))
    have hπ_ord : t2OrdAt v W (Units.mk0 πT hπT0) = 1 := hπ1
    let p : Polynomial (QfFuncField F) := minpoly (QfFuncField F) (t2Swap F πT)
    have hint : IsIntegral (QfFuncField F) (t2Swap F πT) :=
      Algebra.IsIntegral.isIntegral (t2Swap F πT)
    have hp_irr : Irreducible p := minpoly.irreducible hint
    have hp_root : Polynomial.eval₂ (t2Proj1 F).toRingHom (t2Swap F πT) p = 0 :=
      minpoly.aeval (QfFuncField F) (t2Swap F πT)
    have hp_root2 : Polynomial.eval₂ (t2Proj2 F).toRingHom πT p = 0 := by
      have h1 : (t2Swap F).toRingHom (Polynomial.eval₂ (t2Proj1 F).toRingHom (t2Swap F πT) p) = 0 := by
        rw [hp_root, map_zero]
      rw [Polynomial.hom_eval₂] at h1
      have hinv : (t2Swap F).toRingHom (t2Swap F πT) = πT := t2SwapHom_invol F πT
      rw [hinv] at h1
      have hcomp : (t2Swap F).toRingHom.comp (t2Proj1 F).toRingHom = (t2Proj2 F).toRingHom :=
        RingHom.ext fun a => t2Swap_proj1 F a
      rwa [hcomp] at h1
    have hp0_ne : p.coeff 0 ≠ 0 := by
      intro h0
      have hX_dvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
      have hX_unit_or : IsUnit Polynomial.X ∨ Associated p Polynomial.X :=
        hp_irr.dvd_iff.mp hX_dvd
      rcases hX_unit_or with hXu | hAssoc
      · have := Polynomial.natDegree_eq_zero_of_isUnit hXu; simp at this
      · rcases hAssoc.symm with ⟨u, hu⟩
        have hpX : Polynomial.eval₂ (t2Proj1 F).toRingHom (t2Swap F πT)
            (Polynomial.X * (u : Polynomial (QfFuncField F))) = 0 := by
          rw [hu]; exact hp_root
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_X] at hpX
        rcases mul_eq_zero.mp hpX with h1 | h2
        · exact hπT0 ((t2Swap F).injective (by rwa [map_zero]))
        · have hu_ne : (u : Polynomial (QfFuncField F)) ≠ 0 := u.ne_zero
          have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
          have hceq : (u : Polynomial (QfFuncField F)) = Polynomial.C ((u : Polynomial (QfFuncField F)).coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          rw [hceq, Polynomial.eval₂_C] at h2
          have hc0 : (u : Polynomial (QfFuncField F)).coeff 0 = 0 :=
            (t2Proj1 F).injective (by rw [h2, map_zero])
          rw [hc0, map_zero] at hceq
          exact hu_ne hceq
    let V : DiscVal F (T2FuncField F) := t2PrimeDiscVal v W
    have hc0_ne : t2Proj2 F (p.coeff 0) ≠ 0 :=
      fun h0 => hp0_ne ((t2Proj2 F).injective (by
        change (t2Proj2 F) (p.coeff 0) = (t2Proj2 F) 0; rw [h0, map_zero]))
    have hc0_val : V.val (Units.mk0 (t2Proj2 F (p.coeff 0)) hc0_ne) = 0 := by
      have hu : Units.mk0 (t2Proj2 F (p.coeff 0)) hc0_ne = t2Proj2U F (Units.mk0 (p.coeff 0) hp0_ne) := by ext; rfl
      exact htriv (Units.mk0 (p.coeff 0) hp0_ne) ▸ congrArg V.val hu
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ'] at hp_root2
    simp only [pow_zero, mul_one] at hp_root2
    set rest := ∑ k ∈ Finset.range p.natDegree, (t2Proj2 F).toRingHom (p.coeff (k + 1)) * πT ^ (k + 1)
    have hrest_ge : ∀ h : rest ≠ 0, 1 ≤ V.val (Units.mk0 rest h) := fun h => by
      refine V.val_sum_ge (Finset.range p.natDegree) _ 1 (fun k _ hk => ?_) h
      have hck : p.coeff (k + 1) ≠ 0 := fun h0 => hk (by rw [h0, map_zero, zero_mul])
      have hu : Units.mk0 ((t2Proj2 F).toRingHom (p.coeff (k + 1)) * πT ^ (k + 1)) hk =
          t2Proj2U F (Units.mk0 (p.coeff (k + 1)) hck) * (Units.mk0 πT hπT0) ^ (k + 1) := by ext; rfl
      rw [hu, V.val_mul, V.val_pow]
      have h1 : V.val (t2Proj2U F (Units.mk0 (p.coeff (k + 1)) hck)) = 0 :=
        htriv (Units.mk0 (p.coeff (k + 1)) hck)
      have h2 : V.val (Units.mk0 πT hπT0) = 1 := hπ_ord
      rw [h1, h2]; omega
    by_cases hrest0 : rest = 0
    · rw [hrest0, zero_add] at hp_root2; exact hc0_ne hp_root2
    · obtain ⟨hsum_ne, _⟩ := V.val_add_eq_left_of_lt hc0_ne hrest0 (by have := hrest_ge hrest0; omega)
      exact hsum_ne (by linear_combination hp_root2)

/-- The unique place `w = t2Proj2Place v W : Place F` under `W` via `t2Proj2`. -/
noncomputable def t2Proj2Place {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) : Place F :=
  (Classical.choose (exists_unique_place_of_val (t2Proj2Val v W))).1

/-- The unique positive ramification index `e₂ = t2Proj2RamIdx v W : ℕ` of `W` over `t2Proj2Place v W`. -/
noncomputable def t2Proj2RamIdx {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) : ℕ :=
  (Classical.choose (exists_unique_place_of_val (t2Proj2Val v W))).2

theorem t2Proj2RamIdx_pos {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    0 < t2Proj2RamIdx v W :=
  (Classical.choose_spec (exists_unique_place_of_val (t2Proj2Val v W))).1.1

theorem t2OrdAt_t2Proj2 {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (f : (QfFuncField F)ˣ) :
    t2OrdAt v W (t2Proj2U F f) = (t2Proj2RamIdx v W : ℤ) * ordAt (t2Proj2Place v W) f :=
  (Classical.choose_spec (exists_unique_place_of_val (t2Proj2Val v W))).1.2 f

private lemma t2Swap_coe_ne_zero {F : Type*} [Field F] [CharZero F]
    {v : Place F} {a : t2IntRing v} (ha : a ≠ 0) : t2Swap F a.val ≠ 0 :=
  fun h0 => ha (Subtype.ext ((t2Swap F).injective (by simpa using h0)))

/-- Helper: every element `a ∈ t2IntRing w` has `t2OrdAt v W (t2Swap F a) ≥ 0` when `w = t2Proj2Place v W`. -/
private lemma t2OrdAt_t2Swap_nonneg {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (a : t2IntRing (t2Proj2Place v W)) (ha : t2Swap F a.val ≠ 0) :
    0 ≤ t2OrdAt v W (Units.mk0 (t2Swap F a.val) ha) := by
  let w := t2Proj2Place v W
  let V : DiscVal F (T2FuncField F) := t2PrimeDiscVal v W
  by_contra hlt; push Not at hlt
  set r : ℤ := V.val (Units.mk0 (t2Swap F a.val) ha)
  have hr_neg : r < 0 := hlt
  have hint : IsIntegral (placeValRing w) a.val := a.2
  rcases hint with ⟨P, hP_monic, hP_root⟩
  have hP_eval : (t2Swap F a.val) ^ P.natDegree +
      ∑ k ∈ Finset.range P.natDegree,
        t2Proj2 F (P.coeff k).val * (t2Swap F a.val) ^ k = 0 := by
    have h1 := congrArg (t2Swap F) hP_root
    rw [map_zero, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      hP_monic.coeff_natDegree, map_one, one_mul, map_add, map_pow, map_sum] at h1
    rw [add_comm] at h1
    convert h1 using 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow]
    congr 1
    exact (t2Swap_proj1 F (P.coeff k).val).symm
  have hlead_ne : (t2Swap F a.val) ^ P.natDegree ≠ 0 := pow_ne_zero _ ha
  have hlead_val : V.val (Units.mk0 ((t2Swap F a.val) ^ P.natDegree) hlead_ne) =
      (P.natDegree : ℤ) * r := by
    have hu : Units.mk0 ((t2Swap F a.val) ^ P.natDegree) hlead_ne =
        (Units.mk0 (t2Swap F a.val) ha) ^ P.natDegree := by ext; rfl
    rw [hu, V.val_pow]
  have hdeg_pos : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    rw [hd0, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at hP_eval
    exact one_ne_zero hP_eval
  set tail := ∑ k ∈ Finset.range P.natDegree, t2Proj2 F (P.coeff k).val * (t2Swap F a.val) ^ k
  have htail_ge : ∀ h : tail ≠ 0, ((P.natDegree : ℤ) - 1) * r ≤ V.val (Units.mk0 tail h) := fun h => by
    refine V.val_sum_ge (Finset.range P.natDegree) _ (((P.natDegree : ℤ) - 1) * r)
      (fun k hk htk => ?_) h
    have hk_lt : k < P.natDegree := Finset.mem_range.mp hk
    have hck_ne : (P.coeff k).val ≠ 0 := fun h0 => htk (by rw [h0, map_zero, zero_mul])
    have hu : Units.mk0 (t2Proj2 F (P.coeff k).val * (t2Swap F a.val) ^ k) htk =
        t2Proj2U F (Units.mk0 (P.coeff k).val hck_ne) * (Units.mk0 (t2Swap F a.val) ha) ^ k := by
      ext; rfl
    rw [hu, V.val_mul, V.val_pow]
    have hcoeff_nn : 0 ≤ V.val (t2Proj2U F (Units.mk0 (P.coeff k).val hck_ne)) := by
      change 0 ≤ t2OrdAt v W (t2Proj2U F (Units.mk0 (P.coeff k).val hck_ne))
      rw [t2OrdAt_t2Proj2]
      exact mul_nonneg (Nat.cast_nonneg _) ((mem_placeValRing_iff w hck_ne).mp (P.coeff k).2)
    have hkr : ((P.natDegree : ℤ) - 1) * r ≤ (k : ℤ) * r := by
      have hk_le : (k : ℤ) ≤ (P.natDegree : ℤ) - 1 := by omega
      nlinarith
    have hr_def : V.val (Units.mk0 (t2Swap F a.val) ha) = r := rfl
    rw [hr_def]; linarith
  by_cases htail0 : tail = 0
  · rw [htail0, add_zero] at hP_eval; exact hlead_ne hP_eval
  · obtain ⟨hsum_ne, _⟩ := V.val_add_eq_left_of_lt hlead_ne htail0
      (by have := htail_ge htail0; rw [hlead_val]; nlinarith)
    exact hsum_ne hP_eval

/-- Pairs `(v, W)` of a place `v : Place F` and a height-one prime `W` of `t2IntRing v`. -/
abbrev T2PlacePair (F : Type*) [Field F] [CharZero F] : Type _ :=
  Σ v : Place F, IsDedekindDomain.HeightOneSpectrum (t2IntRing v)

/-- The center prime `W'` of `t2IntRing (t2Proj2Place v W)` obtained by swapping `(v, W)`. -/
noncomputable def t2SwapPrime {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    IsDedekindDomain.HeightOneSpectrum (t2IntRing (t2Proj2Place v W)) := by
  let w := t2Proj2Place v W
  let P : Ideal (t2IntRing w) :=
    { carrier := {a | a = 0 ∨ ∃ ha : t2Swap F a.val ≠ 0,
        0 < t2OrdAt v W (Units.mk0 (t2Swap F a.val) ha)}
      zero_mem' := Or.inl rfl, add_mem' := by
        intro a b ha hb
        by_cases hab0 : a + b = 0
        · exact Or.inl hab0
        · right
          have habT : t2Swap F (a + b).val ≠ 0 := t2Swap_coe_ne_zero hab0
          refine ⟨habT, ?_⟩
          rcases ha with rfl | ⟨haT, ha_pos⟩
          · simp only [zero_add] at hab0 ⊢
            rcases hb with rfl | ⟨hbT, hb_pos⟩
            · exact absurd rfl hab0
            · simpa using hb_pos
          · rcases hb with rfl | ⟨hbT, hb_pos⟩
            · simpa using ha_pos
            · have hsum : t2Swap F (a + b).val = t2Swap F a.val + t2Swap F b.val := by
                exact map_add (t2Swap F) a.val b.val
              have hu : Units.mk0 (t2Swap F (a + b).val) habT =
                  Units.mk0 (t2Swap F a.val + t2Swap F b.val) (hsum ▸ habT) := Units.ext hsum
              rw [hu]
              exact lt_of_lt_of_le (lt_min ha_pos hb_pos) (t2OrdAt_ultrametric v W haT hbT _)
      smul_mem' := by
        intro c a ha
        change c * a ∈ _
        by_cases hca0 : c * a = 0
        · exact Or.inl hca0
        · right
          have hc0 : c ≠ 0 := fun h0 => hca0 (by rw [h0, zero_mul])
          have ha0 : a ≠ 0 := fun h0 => hca0 (by rw [h0, mul_zero])
          have hcT : t2Swap F c.val ≠ 0 := t2Swap_coe_ne_zero hc0
          have haT : t2Swap F a.val ≠ 0 := t2Swap_coe_ne_zero ha0
          have hcaT : t2Swap F (c * a).val ≠ 0 := t2Swap_coe_ne_zero hca0
          refine ⟨hcaT, ?_⟩
          have hu : Units.mk0 (t2Swap F (c * a).val) hcaT =
              Units.mk0 (t2Swap F c.val) hcT * Units.mk0 (t2Swap F a.val) haT := by
            ext; exact map_mul (t2Swap F) c.val a.val
          rw [hu, t2OrdAt_mul]
          rcases ha with rfl | ⟨_, ha_pos⟩
          · exact absurd rfl ha0
          · have hc_nn := t2OrdAt_t2Swap_nonneg v W c hcT
            omega }
  have hP_prime : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : t2IntRing w) ∈ P := htop ▸ Submodule.mem_top
      rcases h1 with h0 | ⟨h1T, hpos⟩
      · exact one_ne_zero h0
      · have hu : Units.mk0 (t2Swap F (1 : t2IntRing w).val) h1T = 1 := by ext; simp
        rw [hu, t2OrdAt_one] at hpos; omega
    · intro a b hab
      by_cases ha0 : a = 0
      · left; exact Or.inl ha0
      · by_cases hb0 : b = 0
        · right; exact Or.inl hb0
        · have haT : t2Swap F a.val ≠ 0 := t2Swap_coe_ne_zero ha0
          have hbT : t2Swap F b.val ≠ 0 := t2Swap_coe_ne_zero hb0
          have habT : t2Swap F (a * b).val ≠ 0 := t2Swap_coe_ne_zero (mul_ne_zero ha0 hb0)
          rcases hab with h0 | ⟨_, hpos⟩
          · exact absurd h0 (mul_ne_zero ha0 hb0)
          · have hu : Units.mk0 (t2Swap F (a * b).val) habT =
                Units.mk0 (t2Swap F a.val) haT * Units.mk0 (t2Swap F b.val) hbT := by
              ext; exact map_mul (t2Swap F) a.val b.val
            rw [hu, t2OrdAt_mul] at hpos
            have ha_nn := t2OrdAt_t2Swap_nonneg v W a haT
            have hb_nn := t2OrdAt_t2Swap_nonneg v W b hbT
            by_cases ha_p : 0 < t2OrdAt v W (Units.mk0 (t2Swap F a.val) haT)
            · left; exact Or.inr ⟨haT, ha_p⟩
            · right; exact Or.inr ⟨hbT, by omega⟩
  have hP_ne_bot : P ≠ ⊥ := by
    obtain ⟨π, hπ_ord⟩ := exists_uniformizer_place w
    have hπ_mem : π.val ∈ placeValRing w := (mem_placeValRing_iff w π.ne_zero).mpr (by
      have hu : Units.mk0 π.val π.ne_zero = π := by ext; rfl
      rw [hu, hπ_ord]; omega)
    let πS : t2IntRing w := algebraMap (placeValRing w) (t2IntRing w) ⟨π.val, hπ_mem⟩
    have hπS0 : πS ≠ 0 := fun h0 => by
      have h1 : algebraMap (QfFuncField F) (T2FuncField F) π.val = 0 := congrArg Subtype.val h0
      exact π.ne_zero ((algebraMap (QfFuncField F) (T2FuncField F)).injective (by rwa [map_zero]))
    have hπT : t2Swap F πS.val ≠ 0 := t2Swap_coe_ne_zero hπS0
    have hπS_mem : πS ∈ P := by
      right; refine ⟨hπT, ?_⟩
      have hu : Units.mk0 (t2Swap F πS.val) hπT = t2Proj2U F π := by
        ext; exact t2Swap_proj1 F π.val
      rw [hu, t2OrdAt_t2Proj2, hπ_ord, mul_one]
      exact Nat.cast_pos.mpr (t2Proj2RamIdx_pos v W)
    intro hbot; rw [hbot] at hπS_mem; exact hπS0 hπS_mem
  exact ⟨P, hP_prime, hP_ne_bot⟩

/-- **Exact Valuation Preservation Under `t2Swap`**:
`t2OrdAt (t2Proj2Place v W) (t2SwapPrime v W) z = t2OrdAt v W (t2SwapU F z)` for all `z : (T2FuncField F)ˣ`! -/
theorem t2OrdAt_t2SwapPrime {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (z : (T2FuncField F)ˣ) :
    t2OrdAt (t2Proj2Place v W) (t2SwapPrime v W) z = t2OrdAt v W (t2SwapU F z) := by
  let w := t2Proj2Place v W
  let W' := t2SwapPrime v W
  obtain ⟨π, hπ0, hπ1⟩ := exists_uniformizer_t2Prime w W'
  have hπT : t2Swap F π.val ≠ 0 := t2Swap_coe_ne_zero hπ0
  have hπ_mem : π ∈ W'.asIdeal := by
    have hfin : FiniteMultiplicity W'.asIdeal (Ideal.span ({π} : Set (t2IntRing w))) :=
      FiniteMultiplicity.of_prime_left W'.prime (mt Ideal.span_singleton_eq_bot.mp hπ0)
    have h1 : 1 ≤ multiplicity W'.asIdeal (Ideal.span ({π} : Set (t2IntRing w))) := by
      rw [t2OrdAt_algebraMap w W' hπ0] at hπ1; omega
    rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem] at h1
    exact h1
  have hπ_pos : 0 < t2OrdAt v W (Units.mk0 (t2Swap F π.val) hπT) := by
    rcases hπ_mem with h0 | ⟨_, hp⟩
    · exact absurd h0 hπ0
    · exact hp
  let c : ℕ := (t2OrdAt v W (Units.mk0 (t2Swap F π.val) hπT)).toNat
  have hc_pos : 0 < c := by dsimp [c]; omega
  have hc_eq : (c : ℤ) = t2OrdAt v W (Units.mk0 (t2Swap F π.val) hπT) :=
    Int.toNat_of_nonneg (by omega)
  have hscale_int : ∀ (n : ℕ) (a : t2IntRing w) (ha : a ≠ 0),
      multiplicity W'.asIdeal (Ideal.span ({a} : Set (t2IntRing w))) = n →
      t2OrdAt v W (Units.mk0 (t2Swap F a.val) (t2Swap_coe_ne_zero ha)) =
        (c : ℤ) * (n : ℤ) := by
    intro n
    induction n with
    | zero =>
      intro a ha hm
      have haT : t2Swap F a.val ≠ 0 := t2Swap_coe_ne_zero ha
      have ha_nmem : a ∉ W'.asIdeal := by
        intro hmem
        have hfin : FiniteMultiplicity W'.asIdeal (Ideal.span ({a} : Set (t2IntRing w))) :=
          FiniteMultiplicity.of_prime_left W'.prime (mt Ideal.span_singleton_eq_bot.mp ha)
        have h1 : 1 ≤ multiplicity W'.asIdeal (Ideal.span ({a} : Set (t2IntRing w))) := by
          rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]
          exact hmem
        omega
      have ha_nn := t2OrdAt_t2Swap_nonneg v W a haT
      have ha_np : ¬ (0 < t2OrdAt v W (Units.mk0 (t2Swap F a.val) haT)) := fun hp =>
        ha_nmem (Or.inr ⟨haT, hp⟩)
      simp only [Nat.cast_zero, mul_zero]; omega
    | succ k ih =>
      intro a ha hm
      have haT : t2Swap F a.val ≠ 0 := t2Swap_coe_ne_zero ha
      have ha_mem : a ∈ W'.asIdeal := by
        have hfin : FiniteMultiplicity W'.asIdeal (Ideal.span ({a} : Set (t2IntRing w))) :=
          FiniteMultiplicity.of_prime_left W'.prime (mt Ideal.span_singleton_eq_bot.mp ha)
        have h1 : 1 ≤ multiplicity W'.asIdeal (Ideal.span ({a} : Set (t2IntRing w))) := by omega
        rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
          Ideal.span_singleton_le_iff_mem] at h1
        exact h1
      have hπ_dvd : W'.asIdeal ∣ Ideal.span ({π} : Set (t2IntRing w)) := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hπ_mem
      rcases hπ_dvd with ⟨J, hπJ⟩
      have hJ_nle : ¬ (J ≤ W'.asIdeal) := by
        intro hle
        have h2 : W'.asIdeal ^ 2 ∣ Ideal.span ({π} : Set (t2IntRing w)) := by
          rw [sq, hπJ]; exact mul_dvd_mul_left W'.asIdeal (Ideal.dvd_iff_le.mpr hle)
        have hfin : FiniteMultiplicity W'.asIdeal (Ideal.span ({π} : Set (t2IntRing w))) :=
          FiniteMultiplicity.of_prime_left W'.prime (mt Ideal.span_singleton_eq_bot.mp hπ0)
        have hge2 : 2 ≤ multiplicity W'.asIdeal (Ideal.span ({π} : Set (t2IntRing w))) :=
          (hfin.pow_dvd_iff_le_multiplicity).mp h2
        rw [t2OrdAt_algebraMap w W' hπ0] at hπ1; omega
      rw [IsConcreteLE.not_le_iff_exists] at hJ_nle
      rcases hJ_nle with ⟨b, hbJ, hb_nmem⟩
      have hb0 : b ≠ 0 := fun h0 => hb_nmem (by rw [h0]; exact Ideal.zero_mem _)
      have hbT : t2Swap F b.val ≠ 0 := t2Swap_coe_ne_zero hb0
      have hab_mem : a * b ∈ Ideal.span ({π} : Set (t2IntRing w)) := by
        rw [hπJ]; exact Ideal.mul_mem_mul ha_mem hbJ
      rw [Ideal.mem_span_singleton] at hab_mem
      rcases hab_mem with ⟨d, hd⟩
      have hd0 : d ≠ 0 := fun h0 => mul_ne_zero ha hb0 (by rw [hd, h0, mul_zero])
      have hdT : t2Swap F d.val ≠ 0 := t2Swap_coe_ne_zero hd0
      have hb_m0 : multiplicity W'.asIdeal (Ideal.span ({b} : Set (t2IntRing w))) = 0 :=
        multiplicity_eq_zero_of_not_dvd (by
          rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hb_nmem)
      have hπ_m1 : multiplicity W'.asIdeal (Ideal.span ({π} : Set (t2IntRing w))) = 1 := by
        rw [t2OrdAt_algebraMap w W' hπ0] at hπ1; omega
      have hmul_id : Ideal.span ({a} : Set (t2IntRing w)) * Ideal.span ({b} : Set (t2IntRing w)) =
          Ideal.span ({π} : Set (t2IntRing w)) * Ideal.span ({d} : Set (t2IntRing w)) := by
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hd]
      have hfin_ab : FiniteMultiplicity W'.asIdeal
          (Ideal.span ({a} : Set (t2IntRing w)) * Ideal.span ({b} : Set (t2IntRing w))) :=
        FiniteMultiplicity.of_prime_left W'.prime
          (by rw [Ideal.span_singleton_mul_span_singleton]
              exact mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero ha hb0))
      have hfin_πd : FiniteMultiplicity W'.asIdeal
          (Ideal.span ({π} : Set (t2IntRing w)) * Ideal.span ({d} : Set (t2IntRing w))) := by
        rw [← hmul_id]; exact hfin_ab
      have hm_eq := congrArg (multiplicity W'.asIdeal) hmul_id
      rw [multiplicity_mul W'.prime hfin_ab, multiplicity_mul W'.prime hfin_πd, hm, hb_m0, hπ_m1] at hm_eq
      have hd_mk : multiplicity W'.asIdeal (Ideal.span ({d} : Set (t2IntRing w))) = k := by omega
      have hprod : Units.mk0 (t2Swap F a.val) haT * Units.mk0 (t2Swap F b.val) hbT =
          Units.mk0 (t2Swap F π.val) hπT * Units.mk0 (t2Swap F d.val) hdT := by
        ext
        change t2Swap F a.val * t2Swap F b.val = t2Swap F π.val * t2Swap F d.val
        rw [← map_mul, ← map_mul]
        exact congrArg (fun x : t2IntRing w => t2Swap F x.val) hd
      have hval_eq := congrArg (t2OrdAt v W) hprod
      rw [t2OrdAt_mul, t2OrdAt_mul] at hval_eq
      have hb_v0 : t2OrdAt v W (Units.mk0 (t2Swap F b.val) hbT) = 0 := by
        have hb_nn := t2OrdAt_t2Swap_nonneg v W b hbT
        have hb_np : ¬ (0 < t2OrdAt v W (Units.mk0 (t2Swap F b.val) hbT)) := fun hp =>
          hb_nmem (Or.inr ⟨hbT, hp⟩)
        omega
      have hd_vk := ih d hd0 hd_mk
      rw [hb_v0, add_zero, ← hc_eq, hd_vk] at hval_eq
      rw [hval_eq]; push_cast; ring
  have hscale_all : ∀ x : (T2FuncField F)ˣ, t2OrdAt v W (t2SwapU F x) = (c : ℤ) * t2OrdAt w W' x := by
    intro x
    obtain ⟨a, b, hb, hdiv⟩ := IsFractionRing.div_surjective (A := t2IntRing w) x.val
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := fun h0 => x.ne_zero (by rw [← hdiv, h0, map_zero, zero_div])
    have haK : algebraMap (t2IntRing w) (T2FuncField F) a ≠ 0 :=
      fun h0 => ha0 (t2IntRing_injective_T2 w (by rwa [map_zero]))
    have hbK : algebraMap (t2IntRing w) (T2FuncField F) b ≠ 0 :=
      fun h0 => hb0 (t2IntRing_injective_T2 w (by rwa [map_zero]))
    have hx_eq : x = Units.mk0 _ haK / Units.mk0 _ hbK := by ext; exact hdiv.symm
    have hswap_a : t2SwapU F (Units.mk0 _ haK) = Units.mk0 (t2Swap F a.val) (t2Swap_coe_ne_zero ha0) := by
      ext; rfl
    have hswap_b : t2SwapU F (Units.mk0 _ hbK) = Units.mk0 (t2Swap F b.val) (t2Swap_coe_ne_zero hb0) := by
      ext; rfl
    rw [hx_eq, map_div, t2OrdAt_div, t2OrdAt_div, hswap_a, hswap_b,
      t2OrdAt_algebraMap w W' ha0, t2OrdAt_algebraMap w W' hb0,
      hscale_int _ a ha0 rfl, hscale_int _ b hb0 rfl]
    ring
  -- Now prove `c = 1` using a uniformizer of `W` pulled back via `t2Swap`!
  have hc_one : c = 1 := by
    obtain ⟨πW, hπW0, hπW1⟩ := exists_uniformizer_t2Prime v W
    let uW : (T2FuncField F)ˣ := Units.mk0 (algebraMap (t2IntRing v) (T2FuncField F) πW)
      (fun h0 => hπW0 (t2IntRing_injective_T2 v (by rwa [map_zero])))
    have h1 := hscale_all (t2SwapU F uW)
    rw [t2SwapU_invol, hπW1] at h1
    have hdvd : (c : ℤ) ∣ 1 := ⟨t2OrdAt w W' (t2SwapU F uW), h1⟩
    have hc_le : (c : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
    omega
  rw [hscale_all z, hc_one, Nat.cast_one, one_mul]

/-- The symmetry involution `t2SwapPair : T2PlacePair F → T2PlacePair F`. -/
noncomputable def t2SwapPair {F : Type*} [Field F] [CharZero F] (p : T2PlacePair F) :
    T2PlacePair F :=
  ⟨t2Proj2Place p.1 p.2, t2SwapPrime p.1 p.2⟩

theorem t2SwapPair_ramIdx {F : Type*} [Field F] [CharZero F] (p : T2PlacePair F) :
    t2RamIdx (t2SwapPair p).1 (t2SwapPair p).2 = t2Proj2RamIdx p.1 p.2 := by
  dsimp only [t2SwapPair]
  obtain ⟨π, hπ_ord⟩ := exists_uniformizer_place (t2Proj2Place p.1 p.2)
  have h1 := t2OrdAt_t2SwapPrime p.1 p.2 (t2Proj1U F π)
  rw [t2OrdAt_t2Proj1, t2SwapU_proj1, t2OrdAt_t2Proj2, hπ_ord, mul_one, mul_one] at h1
  exact Int.ofNat.inj h1

theorem t2SwapPair_proj2Place {F : Type*} [Field F] [CharZero F] (p : T2PlacePair F) :
    t2Proj2Place (t2SwapPair p).1 (t2SwapPair p).2 = p.1 ∧
      t2Proj2RamIdx (t2SwapPair p).1 (t2SwapPair p).2 = t2RamIdx p.1 p.2 := by
  dsimp only [t2SwapPair]
  have hmul : ∀ f : (QfFuncField F)ˣ,
      (t2Proj2RamIdx (t2Proj2Place p.1 p.2) (t2SwapPrime p.1 p.2) : ℤ) *
        ordAt (t2Proj2Place (t2Proj2Place p.1 p.2) (t2SwapPrime p.1 p.2)) f =
      (t2RamIdx p.1 p.2 : ℤ) * ordAt p.1 f := fun f => by
    rw [← t2OrdAt_t2Proj2, t2OrdAt_t2SwapPrime, t2SwapU_proj2, t2OrdAt_t2Proj1]
  exact place_eq_of_ordAt_mul_eq (t2Proj2RamIdx_pos _ _) (t2RamIdx_pos p.1 p.2) hmul

theorem t2SwapPair_invol {F : Type*} [Field F] [CharZero F] (p : T2PlacePair F) :
    t2SwapPair (t2SwapPair p) = p := by
  have hv : (t2SwapPair (t2SwapPair p)).1 = p.1 := (t2SwapPair_proj2Place p).1
  refine Sigma.ext hv ?_
  have hord : ∀ (a : t2IntRing p.1) (ha : a ≠ 0),
      t2OrdAt (t2SwapPair (t2SwapPair p)).1 (t2SwapPair (t2SwapPair p)).2
        (Units.mk0 a.val (fun h0 => ha (Subtype.ext h0))) =
        t2OrdAt p.1 p.2 (Units.mk0 a.val (fun h0 => ha (Subtype.ext h0))) := fun a ha => by
    dsimp only [t2SwapPair]
    rw [t2OrdAt_t2SwapPrime, t2OrdAt_t2SwapPrime, t2SwapU_invol]
  rcases p with ⟨v, W⟩
  dsimp only at hv hord ⊢
  generalize hq : t2SwapPair (t2SwapPair ⟨v, W⟩) = q at hv hord ⊢
  rcases q with ⟨v', W'⟩
  dsimp only at hv hord ⊢
  cases hv
  refine heq_of_eq (IsDedekindDomain.HeightOneSpectrum.ext ?_)
  have hmax : W'.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime W'.ne_bot W'.isPrime
  refine hmax.eq_of_le W.isPrime.ne_top ?_
  intro a ha
  by_cases ha0 : a = 0
  · rw [ha0]; exact Ideal.zero_mem _
  · have h := hord a ha0
    rw [t2OrdAt_val v W' ha0, t2OrdAt_val v W ha0] at h
    have hfin' : FiniteMultiplicity W'.asIdeal (Ideal.span ({a} : Set (t2IntRing v))) :=
      FiniteMultiplicity.of_prime_left W'.prime (mt Ideal.span_singleton_eq_bot.mp ha0)
    have hge1 : 1 ≤ multiplicity W'.asIdeal (Ideal.span ({a} : Set (t2IntRing v))) := by
      rw [← hfin'.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem]
      exact ha
    have hfin : FiniteMultiplicity W.asIdeal (Ideal.span ({a} : Set (t2IntRing v))) :=
      FiniteMultiplicity.of_prime_left W.prime (mt Ideal.span_singleton_eq_bot.mp ha0)
    have hge2 : 1 ≤ multiplicity W.asIdeal (Ideal.span ({a} : Set (t2IntRing v))) := by omega
    rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem] at hge2
    exact hge2

/-- **Exact Degree-Inertia Symmetry**:
`placeDeg (t2SwapPair p).1 * t2InertiaDeg (t2SwapPair p).1 (t2SwapPair p).2 = placeDeg p.1 * t2InertiaDeg p.1 p.2`! -/
theorem t2SwapPair_deg {F : Type*} [Field F] [CharZero F] (p : T2PlacePair F) :
    placeDeg (t2SwapPair p).1 * t2InertiaDeg (t2SwapPair p).1 (t2SwapPair p).2 =
      placeDeg p.1 * t2InertiaDeg p.1 p.2 := by
  rw [← finrank_t2IntRing_quot (t2SwapPair p).1 (t2SwapPair p).2,
    ← finrank_t2IntRing_quot p.1 p.2]
  -- Construct an `F`-algebra isomorphism `t2IntRing w ⧸ W' ≃ₐ[F] t2IntRing v ⧸ W` via the local valuation subring `O_W`!
  let v := p.1
  let W := p.2
  let w := (t2SwapPair p).1
  let W' := (t2SwapPair p).2
  -- Valuation subring `O_W = {z ∈ T2FuncField F | z = 0 ∨ t2OrdAt v W z ≥ 0}` of `T2FuncField F`!
  let OW : Subring (T2FuncField F) :=
    { carrier := {z | z = 0 ∨ ∃ hz : z ≠ 0, 0 ≤ t2OrdAt v W (Units.mk0 z hz)}
      zero_mem' := Or.inl rfl
      one_mem' := Or.inr ⟨one_ne_zero, by
        have hu : Units.mk0 (1 : T2FuncField F) one_ne_zero = 1 := by ext; rfl
        rw [hu, t2OrdAt_one]⟩, add_mem' := by
        intro x y hx hy
        by_cases hxy : x + y = 0
        · exact Or.inl hxy
        · right; refine ⟨hxy, ?_⟩
          rcases hx with rfl | ⟨hx0, hxv⟩
          · simp only [zero_add] at hxy ⊢
            rcases hy with rfl | ⟨hy0, hyv⟩
            · exact absurd rfl hxy
            · simpa using hyv
          · rcases hy with rfl | ⟨hy0, hyv⟩
            · simpa using hxv
            · exact le_trans (le_min hxv hyv) (t2OrdAt_ultrametric v W hx0 hy0 hxy)
      neg_mem' := by
        intro x hx
        by_cases hx0 : x = 0
        · exact Or.inl (by simp [hx0])
        · right
          have hnx : -x ≠ 0 := neg_ne_zero.mpr hx0
          refine ⟨hnx, ?_⟩
          rcases hx with rfl | ⟨_, hxv⟩
          · exact absurd rfl hx0
          · have hu : Units.mk0 (-x) hnx = -(Units.mk0 x hx0) := by ext; rfl
            rw [hu]
            have hneg : t2OrdAt v W (-(Units.mk0 x hx0)) = t2OrdAt v W (Units.mk0 x hx0) :=
              (t2PrimeDiscVal v W).val_neg _
            rwa [hneg]
      mul_mem' := by
        intro x y hx hy
        by_cases hxy : x * y = 0
        · exact Or.inl hxy
        · right
          have hx0 : x ≠ 0 := fun h0 => hxy (by rw [h0, zero_mul])
          have hy0 : y ≠ 0 := fun h0 => hxy (by rw [h0, mul_zero])
          refine ⟨hxy, ?_⟩
          rcases hx with rfl | ⟨_, hxv⟩
          · exact absurd rfl hx0
          · rcases hy with rfl | ⟨_, hyv⟩
            · exact absurd rfl hy0
            · have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx0 * Units.mk0 y hy0 := by ext; rfl
              rw [hu, t2OrdAt_mul]; omega }
  let MW : Ideal OW :=
    { carrier := {x | x.val = 0 ∨ ∃ hx : x.val ≠ 0, 0 < t2OrdAt v W (Units.mk0 x.val hx)}
      zero_mem' := Or.inl rfl, add_mem' := by
        intro x y hx hy
        by_cases hxy : (x + y).val = 0
        · exact Or.inl hxy
        · right; refine ⟨hxy, ?_⟩
          rcases hx with hx0 | ⟨hx0, hxv⟩
          · have hx' : x = 0 := Subtype.ext hx0; subst hx'
            simp only [zero_add] at hxy ⊢
            rcases hy with hy0 | ⟨hy0, hyv⟩
            · exact absurd hy0 hxy
            · simpa using hyv
          · rcases hy with hy0 | ⟨hy0, hyv⟩
            · have hy' : y = 0 := Subtype.ext hy0; subst hy'
              simpa using hxv
            · exact lt_of_lt_of_le (lt_min hxv hyv) (t2OrdAt_ultrametric v W hx0 hy0 hxy)
      smul_mem' := by
        intro c x hx
        change c * x ∈ _
        by_cases hcx : (c * x).val = 0
        · exact Or.inl hcx
        · right
          have hc0 : c.val ≠ 0 := fun h0 => hcx (by change c.val * x.val = 0; rw [h0, zero_mul])
          have hx0 : x.val ≠ 0 := fun h0 => hcx (by change c.val * x.val = 0; rw [h0, mul_zero])
          refine ⟨hcx, ?_⟩
          have hu : Units.mk0 (c * x).val hcx = Units.mk0 c.val hc0 * Units.mk0 x.val hx0 := by ext; rfl
          rw [hu, t2OrdAt_mul]
          rcases c.2 with h0 | ⟨_, hcv⟩
          · exact absurd h0 hc0
          · rcases hx with h0 | ⟨_, hxv⟩
            · exact absurd h0 hx0
            · omega }
  let _ : Algebra F OW :=
    ((algebraMap F (T2FuncField F)).codRestrict OW fun c => by
      by_cases hc : algebraMap F (T2FuncField F) c = 0
      · exact Or.inl hc
      · exact Or.inr ⟨hc, by rw [t2OrdAt_algebraMap_base v W c hc]⟩).toAlgebra
  have hiso : ∀ (u : Place F) (U : IsDedekindDomain.HeightOneSpectrum (t2IntRing u))
      (f : T2FuncField F ≃ₐ[F] T2FuncField F)
      (hf_ord : ∀ z : (T2FuncField F)ˣ, t2OrdAt v W (Units.map f.toRingHom.toMonoidHom z) = t2OrdAt u U z),
      Nonempty ((t2IntRing u ⧸ U.asIdeal) ≃ₐ[F] (OW ⧸ MW)) := by
    intro u U f hf_ord
    have hmem_OW : ∀ a : t2IntRing u, f a.val ∈ OW := fun a => by
      by_cases ha0 : a = 0
      · subst ha0; exact Or.inl (by simp)
      · have haK : a.val ≠ 0 := fun h0 => ha0 (Subtype.ext h0)
        have hfa : f a.val ≠ 0 := fun h0 => haK (f.injective (by rwa [map_zero]))
        right; refine ⟨hfa, ?_⟩
        have hu : Units.mk0 (f a.val) hfa = Units.map f.toRingHom.toMonoidHom (Units.mk0 a.val haK) := by ext; rfl
        rw [hu, hf_ord, t2OrdAt_val u U ha0]
        exact Nat.cast_nonneg _
    let inc : t2IntRing u →ₐ[F] OW :=
      { toRingHom := (f.toRingHom.comp (algebraMap (t2IntRing u) (T2FuncField F))).codRestrict OW hmem_OW
        commutes' c := Subtype.ext (by
          change f (algebraMap (t2IntRing u) (T2FuncField F) (algebraMap F (t2IntRing u) c)) =
            algebraMap F (T2FuncField F) c
          rw [← IsScalarTower.algebraMap_apply F (t2IntRing u) (T2FuncField F) c, f.commutes]) }
    let φ : t2IntRing u →ₐ[F] (OW ⧸ MW) := (Ideal.Quotient.mkₐ F MW).comp inc
    have hker : ∀ a ∈ U.asIdeal, φ a = 0 := by
      intro a ha
      change Ideal.Quotient.mk MW (inc a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_cases ha0 : a = 0
      · left; simp [inc, ha0]
      · right
        have haK : a.val ≠ 0 := fun h0 => ha0 (Subtype.ext h0)
        have hfa : (inc a).val ≠ 0 := fun h0 => haK (f.injective (by simpa [inc] using h0))
        refine ⟨hfa, ?_⟩
        have hu : Units.mk0 (inc a).val hfa = Units.map f.toRingHom.toMonoidHom (Units.mk0 a.val haK) := by ext; rfl
        rw [hu, hf_ord, t2OrdAt_val u U ha0]
        have hfin : FiniteMultiplicity U.asIdeal (Ideal.span ({a} : Set (t2IntRing u))) :=
          FiniteMultiplicity.of_prime_left U.prime (mt Ideal.span_singleton_eq_bot.mp ha0)
        have h1 : 1 ≤ multiplicity U.asIdeal (Ideal.span ({a} : Set (t2IntRing u))) := by
          rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]
          exact ha
        omega
    let liftMap : (t2IntRing u ⧸ U.asIdeal) →ₐ[F] (OW ⧸ MW) := Ideal.Quotient.liftₐ U.asIdeal φ hker
    have hmaxU : U.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime U.ne_bot U.isPrime
    let _ : Field (t2IntRing u ⧸ U.asIdeal) := Ideal.Quotient.field U.asIdeal
    have hMW_ne_top : MW ≠ ⊤ := by
      intro htop
      have h1 : (1 : OW) ∈ MW := htop ▸ Submodule.mem_top
      rcases h1 with h0 | ⟨h10, hpos⟩
      · exact one_ne_zero h0
      · have hu : Units.mk0 (1 : OW).val h10 = 1 := by ext; rfl
        rw [hu, t2OrdAt_one] at hpos; omega
    have : Nontrivial (OW ⧸ MW) := Ideal.Quotient.nontrivial_iff.mpr hMW_ne_top
    refine ⟨AlgEquiv.ofBijective liftMap ⟨liftMap.injective, ?_⟩⟩
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    let y : T2FuncField F := f.symm x.val
    have hy_nn : ∀ hy0 : y ≠ 0, 0 ≤ t2OrdAt u U (Units.mk0 y hy0) := fun hy0 => by
      have hfx : x.val ≠ 0 := fun h0 => hy0 (by simp [y, h0])
      have hu : Units.map f.toRingHom.toMonoidHom (Units.mk0 y hy0) = Units.mk0 x.val hfx := by
        ext; exact f.apply_symm_apply x.val
      rw [← hf_ord, hu]
      rcases x.2 with h0 | ⟨_, hnn⟩
      · exact absurd h0 hfx
      · exact hnn
    let I : Ideal (t2IntRing u) :=
      { carrier := {r | ∃ a : t2IntRing u, r.val * y = a.val}
        zero_mem' := ⟨0, by simp⟩, add_mem' := by rintro r1 r2 ⟨a1, h1⟩ ⟨a2, h2⟩; exact ⟨a1 + a2, by change (r1.val + r2.val) * y = a1.val + a2.val; rw [add_mul, h1, h2]⟩
        smul_mem' := by rintro c r ⟨a, ha⟩; exact ⟨c * a, by change (c.val * r.val) * y = c.val * a.val; rw [mul_assoc, ha]⟩ }
    obtain ⟨a0, b0, hb0, hab0⟩ := IsFractionRing.div_surjective (A := t2IntRing u) y
    have hb0_ne : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0
    have hI_ne : I ≠ ⊥ := fun hbot => hb0_ne (by
      have hbI : b0 ∈ I := ⟨a0, by
        have hbK : b0.val ≠ 0 := fun h0 => hb0_ne (Subtype.ext h0)
        change b0.val * y = a0.val; rw [← hab0]; exact mul_div_cancel₀ a0.val hbK⟩
      rw [hbot] at hbI; exact hbI)
    have hI_not_le : ¬ (I ≤ U.asIdeal) := by
      intro hle
      have hIdvd : U.asIdeal ∣ I := Ideal.dvd_iff_le.mpr hle
      rcases hIdvd with ⟨J, hIJ⟩
      have hJ_ne : J ≠ ⊥ := fun h0 => hI_ne (by rw [hIJ, h0, Ideal.mul_bot])
      have hJ_le_I : J ≤ I := by
        intro r hr
        by_cases hry : r.val * y = 0
        · exact ⟨0, hry⟩
        · have hr0 : r ≠ 0 := fun h0 => hry (by rw [h0]; simp)
          have hy0 : y ≠ 0 := fun h0 => hry (by rw [h0, mul_zero])
          have hval_le : ∀ Q : IsDedekindDomain.HeightOneSpectrum (t2IntRing u),
              Q.valuation (T2FuncField F) (r.val * y) ≤ 1 := by
            intro Q
            have hne_val : Q.valuation (T2FuncField F) (r.val * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hry
            rw [← WithZero.exp_log hne_val, ← WithZero.exp_zero, WithZero.exp_le_exp]
            have hord_nn : 0 ≤ t2OrdAt u Q (Units.mk0 (r.val * y) hry) := by
              by_cases hQU : Q = U
              · rw [hQU]
                have hrK : r.val ≠ 0 := fun h0 => hr0 (Subtype.ext h0)
                have hu : Units.mk0 (r.val * y) hry = Units.mk0 r.val hrK * Units.mk0 y hy0 := by ext; rfl
                rw [hu, t2OrdAt_mul, t2OrdAt_val u U hr0]
                have := hy_nn hy0; omega
              · have hnotle : ¬ (U.asIdeal ≤ Q.asIdeal) := fun h =>
                  hQU (IsDedekindDomain.HeightOneSpectrum.ext (hmaxU.eq_of_le Q.isPrime.ne_top h)).symm
                rw [IsConcreteLE.not_le_iff_exists] at hnotle
                rcases hnotle with ⟨s, hsU, hsQ⟩
                have hs0 : s ≠ 0 := fun h0 => hsQ (by rw [h0]; exact Ideal.zero_mem _)
                have hsK : s.val ≠ 0 := fun h0 => hs0 (Subtype.ext h0)
                have hsrI : s * r ∈ I := by rw [hIJ]; exact Ideal.mul_mem_mul hsU hr
                rcases hsrI with ⟨c, hc⟩
                have hc0 : c ≠ 0 := fun h0 => mul_ne_zero hsK hry (by
                  rw [← mul_assoc]; change (s * r).val * y = 0; rw [hc, h0]; rfl)
                have hcK : c.val ≠ 0 := fun h0 => hc0 (Subtype.ext h0)
                have hprod : Units.mk0 s.val hsK * Units.mk0 (r.val * y) hry = Units.mk0 c.val hcK := by
                  ext; change s.val * (r.val * y) = c.val; rw [← mul_assoc]; exact hc
                have hadd := t2OrdAt_mul u Q (Units.mk0 s.val hsK) (Units.mk0 (r.val * y) hry)
                rw [hprod, t2OrdAt_val u Q hs0, t2OrdAt_val u Q hc0] at hadd
                have hndvd : ¬ Q.asIdeal ∣ Ideal.span ({s} : Set (t2IntRing u)) := by
                  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hsQ
                rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, zero_add] at hadd
                omega
            unfold t2OrdAt at hord_nn; simp only [Units.val_mk0] at hord_nn; omega
          obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
            (R := t2IntRing u) (K := T2FuncField F) _ hval_le
          exact ⟨a, ha.symm⟩
      have htop : U.asIdeal = ⊤ := by
        have h1 : U.asIdeal * J = ⊤ * J := by
          rw [← hIJ, Ideal.top_mul]
          exact le_antisymm (by rw [hIJ]; exact Ideal.mul_le_right) hJ_le_I
        exact mul_right_cancel₀ hJ_ne h1
      exact U.isPrime.ne_top htop
    rw [IsConcreteLE.not_le_iff_exists] at hI_not_le
    rcases hI_not_le with ⟨b, ⟨a, hab⟩, hb_nmem⟩
    have hb_ne : Ideal.Quotient.mk U.asIdeal b ≠ 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).not.mpr hb_nmem
    let qbar : t2IntRing u ⧸ U.asIdeal := Ideal.Quotient.mk U.asIdeal a / Ideal.Quotient.mk U.asIdeal b
    refine ⟨qbar, ?_⟩
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective qbar
    rw [← hc]
    have hcb : Ideal.Quotient.mk U.asIdeal (c * b - a) = 0 := by
      rw [RingHom.map_sub, RingHom.map_mul, hc, div_mul_cancel₀ _ hb_ne, sub_self]
    have hcb_mem : c * b - a ∈ U.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hcb
    change Ideal.Quotient.mk MW (inc c) = Ideal.Quotient.mk MW x
    rw [Ideal.Quotient.eq]
    by_cases hdiff0 : (inc c - x).val = 0
    · left; exact hdiff0
    · right; refine ⟨hdiff0, ?_⟩
      have hb0 : b ≠ 0 := fun h0 => hb_nmem (by rw [h0]; exact Ideal.zero_mem _)
      have hbK : b.val ≠ 0 := fun h0 => hb0 (Subtype.ext h0)
      have hcy : b.val * (c.val - y) = (c * b - a).val := by
        change b.val * (c.val - y) = c.val * b.val - a.val
        rw [mul_sub, mul_comm b.val c.val, hab]
      have hcy0 : c.val - y ≠ 0 := fun h0 => hdiff0 (by
        change f c.val - x.val = 0
        have : c.val = y := sub_eq_zero.mp h0
        rw [this, f.apply_symm_apply, sub_self])
      have hcb0 : c * b - a ≠ 0 := fun h0 => mul_ne_zero hbK hcy0 (by rw [hcy, h0]; rfl)
      have hcbK : (c * b - a).val ≠ 0 := fun h0 => hcb0 (Subtype.ext h0)
      have hprod : Units.mk0 b.val hbK * Units.mk0 (c.val - y) hcy0 = Units.mk0 (c * b - a).val hcbK := by
        ext; exact hcy
      have hadd := t2OrdAt_mul u U (Units.mk0 b.val hbK) (Units.mk0 (c.val - y) hcy0)
      rw [hprod, t2OrdAt_val u U hb0, t2OrdAt_val u U hcb0] at hadd
      have hndvd : ¬ U.asIdeal ∣ Ideal.span ({b} : Set (t2IntRing u)) := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hb_nmem
      rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, zero_add] at hadd
      have hfin : FiniteMultiplicity U.asIdeal (Ideal.span ({c * b - a} : Set (t2IntRing u))) :=
        FiniteMultiplicity.of_prime_left U.prime (mt Ideal.span_singleton_eq_bot.mp hcb0)
      have hge1 : 1 ≤ multiplicity U.asIdeal (Ideal.span ({c * b - a} : Set (t2IntRing u))) := by
        rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
          Ideal.span_singleton_le_iff_mem]
        exact hcb_mem
      have hfu : Units.mk0 (inc c - x).val hdiff0 = Units.map f.toRingHom.toMonoidHom (Units.mk0 (c.val - y) hcy0) := by
        ext; change f c.val - x.val = f (c.val - y); rw [map_sub, f.apply_symm_apply]
      rw [hfu, hf_ord]; omega
  obtain ⟨e1⟩ := hiso v W (AlgEquiv.refl) (fun z => rfl)
  obtain ⟨e2⟩ := hiso w W' (t2Swap F) (fun z => (t2OrdAt_t2SwapPrime v W z).symm)
  exact (e2.trans e1.symm).toLinearEquiv.finrank_eq

end Stage2
end BdmtvSplitCartan13

end MergedPart0

section MergedPart1

/-!
# Stage 2: The Hecke Correspondence `T2Div`, Endomorphism `T2Endo`, `pi7Endo`, and Base Change

Constructs on `Q_f` over any characteristic-0 field `F`:
1. `T2Place w : Div F` and the linear divisor correspondence `T2Div : Div F →+ Div F`.
2. `T2Div_nonneg`, `degDiv_T2Div : degDiv (T2Div D) = 3 * degDiv D`, and the exact closed-form
   pullback formula `T2Div_apply`.
3. `T2Div_divFuncRaw : T2Div (divFuncRaw g) = divFuncRaw (t2Norm F g)`.
4. Induced Jacobian endomorphisms `T2Endo : Pic0 F →+ Pic0 F` and
   `pi7Endo := T2Endo + (3 : ℤ) • id`.
5. Functoriality under any field homomorphism `φ : F →+* L` between characteristic-0 fields:
   `mapDiv_T2Div`, `mapPic0_T2Endo`, and `mapPic0_pi7Endo`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open scoped Polynomial Classical

/-! ## Section 1: `T2Place`, `T2Div`, Degree Formula, and Principal Divisors -/

private lemma finsupp_sum_apply {F : Type*} [Field F] {α : Type*} {s : Finset α}
    (f : α → Div F) (u : Place F) : (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- The effective degree-`3 * deg(w)` divisor `T₂*(w)` attached to a place `w : Place F`. -/
noncomputable def T2Place {F : Type*} [Field F] [CharZero F] (w : Place F) : Div F :=
  ∑ W' : IsDedekindDomain.HeightOneSpectrum (t2IntRing w),
    ((t2InertiaDeg (t2SwapPair ⟨w, W'⟩).1 (t2SwapPair ⟨w, W'⟩).2 * t2RamIdx w W' : ℕ) : ℤ) •
      Finsupp.single (t2SwapPair ⟨w, W'⟩).1 (1 : ℤ)

theorem T2Place_nonneg {F : Type*} [Field F] [CharZero F] (w : Place F) :
    0 ≤ T2Place w := by
  intro u
  simp only [T2Place, Finsupp.zero_apply, finsupp_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_nonneg fun W' _ => ?_
  by_cases hu : (t2SwapPair ⟨w, W'⟩).1 = u
  · have hs : (Finsupp.single (t2SwapPair ⟨w, W'⟩).1 (1 : ℤ)) u = 1 := by rw [hu, Finsupp.single_eq_same]
    rw [hs, mul_one]; exact Nat.cast_nonneg _
  · rw [Finsupp.single_eq_of_ne (Ne.symm hu), mul_zero]

theorem degDiv_T2Place {F : Type*} [Field F] [CharZero F] (w : Place F) :
    degDiv (T2Place w) = 3 * (placeDeg w : ℤ) := by
  simp only [T2Place, map_sum, map_zsmul, zsmul_eq_mul]
  have hsingle : ∀ u : Place F, degDiv (Finsupp.single u (1 : ℤ)) = (placeDeg u : ℤ) := fun u => by
    simp [degDiv, Finsupp.sum_single_index]
  simp_rw [hsingle]
  calc ∑ W' : IsDedekindDomain.HeightOneSpectrum (t2IntRing w),
        ((t2InertiaDeg (t2SwapPair ⟨w, W'⟩).1 (t2SwapPair ⟨w, W'⟩).2 * t2RamIdx w W' : ℕ) : ℤ) *
          (placeDeg (t2SwapPair ⟨w, W'⟩).1 : ℤ)
      = ∑ W' : IsDedekindDomain.HeightOneSpectrum (t2IntRing w),
          (t2RamIdx w W' : ℤ) *
            ((placeDeg (t2SwapPair ⟨w, W'⟩).1 *
              t2InertiaDeg (t2SwapPair ⟨w, W'⟩).1 (t2SwapPair ⟨w, W'⟩).2 : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun W' _ => by push_cast; ring
    _ = ∑ W' : IsDedekindDomain.HeightOneSpectrum (t2IntRing w),
          (t2RamIdx w W' : ℤ) * ((placeDeg w * t2InertiaDeg w W' : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun W' _ => by rw [t2SwapPair_deg ⟨w, W'⟩]
    _ = (∑ W' : IsDedekindDomain.HeightOneSpectrum (t2IntRing w),
          ((t2RamIdx w W' * t2InertiaDeg w W' : ℕ) : ℤ)) * (placeDeg w : ℤ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun W' _ => by push_cast; ring
    _ = 3 * (placeDeg w : ℤ) := by
        rw [← Nat.cast_sum, sum_t2RamIdx_mul_t2InertiaDeg w]; norm_num

/-- The Hecke divisor correspondence `T₂* : Div F →+ Div F`. -/
noncomputable def T2Div {F : Type*} [Field F] [CharZero F] : Div F →+ Div F :=
  Finsupp.liftAddHom (fun w : Place F =>
    { toFun := fun n => n • T2Place w
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul (T2Place w) a b })

theorem T2Div_single {F : Type*} [Field F] [CharZero F] (w : Place F) (n : ℤ) :
    T2Div (Finsupp.single w n) = n • T2Place w := by
  simp [T2Div]

theorem T2Div_single_one {F : Type*} [Field F] [CharZero F] (w : Place F) :
    T2Div (Finsupp.single w (1 : ℤ)) = T2Place w := by
  rw [T2Div_single, one_zsmul]

theorem T2Div_nonneg {F : Type*} [Field F] [CharZero F] {E : Div F} (hE : 0 ≤ E) :
    0 ≤ T2Div E := by
  intro u
  have hrepr : E = ∑ w ∈ E.support, Finsupp.single w (E w) := (Finsupp.sum_single E).symm
  conv_rhs => rw [hrepr]
  rw [map_sum]
  simp only [Finsupp.zero_apply, finsupp_sum_apply, T2Div_single,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (hE w) (T2Place_nonneg w u)

theorem degDiv_T2Div {F : Type*} [Field F] [CharZero F] (D : Div F) :
    degDiv (T2Div D) = 3 * degDiv D := by
  have hrepr : D = ∑ w ∈ D.support, Finsupp.single w (D w) := (Finsupp.sum_single D).symm
  conv_lhs => rw [hrepr]
  conv_rhs => rw [hrepr]
  simp only [map_sum, T2Div_single, map_zsmul, zsmul_eq_mul, degDiv_T2Place, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hsingle : degDiv (Finsupp.single w (D w)) = D w * (placeDeg w : ℤ) := by
    simp [degDiv, Finsupp.sum_single_index, mul_comm]
  rw [hsingle]; simp only [Int.cast_id]; ring

/-- Closed-form coefficient formula for `T2Div D` at any place `v : Place F`! -/
theorem T2Div_apply {F : Type*} [Field F] [CharZero F] (D : Div F) (v : Place F) :
    T2Div D v =
      ∑ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
        ((t2InertiaDeg v W * t2Proj2RamIdx v W : ℕ) : ℤ) * D (t2Proj2Place v W) := by
  -- Prove on a single place `D = Finsupp.single w 1`, then extend by additivity!
  have hsingle : ∀ w : Place F,
      T2Place w v =
        ∑ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
          ((t2InertiaDeg v W * t2Proj2RamIdx v W : ℕ) : ℤ) *
            (Finsupp.single w (1 : ℤ)) (t2Proj2Place v W) := by
    intro w
    simp only [T2Place, finsupp_sum_apply, Finsupp.smul_apply, smul_eq_mul]
    -- Restrict both sums to the matching subsets and biject via `t2SwapPair`!
    let S1 : Finset (IsDedekindDomain.HeightOneSpectrum (t2IntRing w)) :=
      Finset.univ.filter fun W' => (t2SwapPair ⟨w, W'⟩).1 = v
    let S2 : Finset (IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :=
      Finset.univ.filter fun W => t2Proj2Place v W = w
    have hL : (∑ W' : IsDedekindDomain.HeightOneSpectrum (t2IntRing w),
        ((t2InertiaDeg (t2SwapPair ⟨w, W'⟩).1 (t2SwapPair ⟨w, W'⟩).2 * t2RamIdx w W' : ℕ) : ℤ) *
          (Finsupp.single (t2SwapPair ⟨w, W'⟩).1 (1 : ℤ)) v) =
        ∑ W' ∈ S1,
          ((t2InertiaDeg (t2SwapPair ⟨w, W'⟩).1 (t2SwapPair ⟨w, W'⟩).2 * t2RamIdx w W' : ℕ) : ℤ) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun W' => (t2SwapPair ⟨w, W'⟩).1 = v) Finset.univ)]
      · refine Finset.sum_congr rfl fun W' hW' => ?_
        have hv : (t2SwapPair ⟨w, W'⟩).1 = v := (Finset.mem_filter.mp hW').2
        have hs : (Finsupp.single (t2SwapPair ⟨w, W'⟩).1 (1 : ℤ)) v = 1 := by
          rw [hv, Finsupp.single_eq_same]
        rw [hs, mul_one]
      · intro W' _ hnot
        have hne : (t2SwapPair ⟨w, W'⟩).1 ≠ v := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
    have hR : (∑ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
        ((t2InertiaDeg v W * t2Proj2RamIdx v W : ℕ) : ℤ) *
          (Finsupp.single w (1 : ℤ)) (t2Proj2Place v W)) =
        ∑ W ∈ S2, ((t2InertiaDeg v W * t2Proj2RamIdx v W : ℕ) : ℤ) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun W => t2Proj2Place v W = w) Finset.univ)]
      · refine Finset.sum_congr rfl fun W hW => ?_
        have hw : t2Proj2Place v W = w := (Finset.mem_filter.mp hW).2
        have hs : (Finsupp.single w (1 : ℤ)) (t2Proj2Place v W) = 1 := by
          rw [hw, Finsupp.single_eq_same]
        rw [hs, mul_one]
      · intro W _ hnot
        have hne : t2Proj2Place v W ≠ w := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [Finsupp.single_eq_of_ne hne, mul_zero]
    rw [hL, hR]
    have hcast_eq : ∀ {u1 u2 : Place F} (h : u1 = u2)
        (U : IsDedekindDomain.HeightOneSpectrum (t2IntRing u1)),
        t2Proj2Place u2 (cast (congrArg (fun u => IsDedekindDomain.HeightOneSpectrum (t2IntRing u)) h) U) =
          t2Proj2Place u1 U ∧
        t2InertiaDeg u2 (cast (congrArg (fun u => IsDedekindDomain.HeightOneSpectrum (t2IntRing u)) h) U) =
          t2InertiaDeg u1 U ∧
        t2Proj2RamIdx u2 (cast (congrArg (fun u => IsDedekindDomain.HeightOneSpectrum (t2IntRing u)) h) U) =
          t2Proj2RamIdx u1 U := by
      intro u1 u2 h U; subst h; exact ⟨rfl, rfl, rfl⟩
    refine Finset.sum_bij (fun W' hW' =>
        cast (congrArg (fun u => IsDedekindDomain.HeightOneSpectrum (t2IntRing u))
          (Finset.mem_filter.mp hW').2) (t2SwapPair ⟨w, W'⟩).2) ?_ ?_ ?_ ?_
    · intro W' hW'
      have hv : (t2SwapPair ⟨w, W'⟩).1 = v := (Finset.mem_filter.mp hW').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [(hcast_eq hv (t2SwapPair ⟨w, W'⟩).2).1]
      exact (t2SwapPair_proj2Place ⟨w, W'⟩).1
    · intro W1 hW1 W2 hW2 heq
      have hv1 : (t2SwapPair ⟨w, W1⟩).1 = v := (Finset.mem_filter.mp hW1).2
      have hv2 : (t2SwapPair ⟨w, W2⟩).1 = v := (Finset.mem_filter.mp hW2).2
      have hpair : t2SwapPair ⟨w, W1⟩ = t2SwapPair ⟨w, W2⟩ := by
        refine Sigma.ext (hv1.trans hv2.symm) ?_
        have hcast1 : HEq (cast (congrArg (fun u => IsDedekindDomain.HeightOneSpectrum (t2IntRing u)) hv1)
            (t2SwapPair ⟨w, W1⟩).2) (t2SwapPair ⟨w, W1⟩).2 := cast_heq _ _
        have hcast2 : HEq (cast (congrArg (fun u => IsDedekindDomain.HeightOneSpectrum (t2IntRing u)) hv2)
            (t2SwapPair ⟨w, W2⟩).2) (t2SwapPair ⟨w, W2⟩).2 := cast_heq _ _
        exact hcast1.symm.trans ((heq_of_eq heq).trans hcast2)
      have horig : (⟨w, W1⟩ : T2PlacePair F) = ⟨w, W2⟩ := by
        rw [← t2SwapPair_invol ⟨w, W1⟩, ← t2SwapPair_invol ⟨w, W2⟩, hpair]
      exact eq_of_heq (Sigma.mk.inj horig).2
    · intro W hW
      have hw : t2Proj2Place v W = w := (Finset.mem_filter.mp hW).2
      let W' : IsDedekindDomain.HeightOneSpectrum (t2IntRing w) :=
        cast (congrArg (fun u => IsDedekindDomain.HeightOneSpectrum (t2IntRing u)) hw)
          (t2SwapPair ⟨v, W⟩).2
      have hpair_eq : (⟨w, W'⟩ : T2PlacePair F) = t2SwapPair ⟨v, W⟩ := by
        refine Sigma.ext hw.symm ?_
        exact cast_heq _ _
      have hswap_back : t2SwapPair ⟨w, W'⟩ = ⟨v, W⟩ := by
        rw [hpair_eq, t2SwapPair_invol]
      have hW'_mem : W' ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Sigma.fst hswap_back⟩
      refine ⟨W', hW'_mem, ?_⟩
      apply eq_of_heq
      exact (cast_heq _ _).trans (by rw [hswap_back])
    · intro W' hW'
      have hv : (t2SwapPair ⟨w, W'⟩).1 = v := (Finset.mem_filter.mp hW').2
      rw [(hcast_eq hv (t2SwapPair ⟨w, W'⟩).2).2.1, (hcast_eq hv (t2SwapPair ⟨w, W'⟩).2).2.2,
        (t2SwapPair_proj2Place ⟨w, W'⟩).2]
  have hrepr : D = ∑ w ∈ D.support, Finsupp.single w (D w) := (Finsupp.sum_single D).symm
  conv_lhs => rw [hrepr]
  rw [map_sum]
  simp only [finsupp_sum_apply, T2Div_single, Finsupp.smul_apply, smul_eq_mul]
  simp_rw [hsingle, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun W _ => ?_
  calc ∑ w ∈ D.support, D w * (((t2InertiaDeg v W * t2Proj2RamIdx v W : ℕ) : ℤ) *
          (Finsupp.single w (1 : ℤ)) (t2Proj2Place v W))
      = ((t2InertiaDeg v W * t2Proj2RamIdx v W : ℕ) : ℤ) *
          ∑ w ∈ D.support, D w * (Finsupp.single w (1 : ℤ)) (t2Proj2Place v W) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
    _ = ((t2InertiaDeg v W * t2Proj2RamIdx v W : ℕ) : ℤ) * D (t2Proj2Place v W) := by
        congr 1
        by_cases hm : t2Proj2Place v W ∈ D.support
        · rw [Finset.sum_eq_single (t2Proj2Place v W)]
          · simp
          · intro w _ hwne; simp [Finsupp.single_eq_of_ne (Ne.symm hwne)]
          · intro hnot; exact absurd hm hnot
        · have hD0 : D (t2Proj2Place v W) = 0 := Finsupp.notMem_support_iff.mp hm
          rw [hD0]
          refine Finset.sum_eq_zero fun w hw => ?_
          have hwne : t2Proj2Place v W ≠ w := fun h => hm (h ▸ hw)
          simp [Finsupp.single_eq_of_ne hwne]

/-- **Principal Divisor Compatibility**: `T2Div (divFuncRaw g) = divFuncRaw (t2Norm F g)`! -/
theorem T2Div_divFuncRaw {F : Type*} [Field F] [CharZero F] (g : (QfFuncField F)ˣ) :
    T2Div (divFuncRaw g) = divFuncRaw (t2Norm F g) := by
  ext v
  rw [T2Div_apply, divFuncRaw_apply, t2Norm_eq_t2NormRaw_proj2, ordAt_norm_eq_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [divFuncRaw_apply, t2OrdAt_t2Proj2]
  push_cast; ring

/-! ## Section 2: Induced Jacobian Endomorphisms `T2Endo` and `pi7Endo` -/

/-- `T2Div` restricted to degree-0 divisors `Div0 F`. -/
noncomputable def T2Div0 {F : Type*} [Field F] [CharZero F] : Div0 F →+ Div0 F where
  toFun D := ⟨T2Div D.1, by change degDiv (T2Div D.1) = 0; rw [degDiv_T2Div, D.2, mul_zero]⟩
  map_zero' := Subtype.ext (map_zero T2Div)
  map_add' D1 D2 := Subtype.ext (map_add T2Div D1.1 D2.1)

/-- The Hecke endomorphism `T₂ : Pic0 F →+ Pic0 F`. -/
noncomputable def T2Endo {F : Type*} [Field F] [CharZero F] : Pic0 F →+ Pic0 F :=
  QuotientAddGroup.lift (Prin F) ((QuotientAddGroup.mk' (Prin F)).comp T2Div0) (by
    intro D hD
    rcases hD with ⟨g, hg⟩
    change QuotientAddGroup.mk (T2Div0 D) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨t2Norm F g, Subtype.ext ?_⟩
    change divFuncRaw (t2Norm F g) = T2Div D.1
    rw [← T2Div_divFuncRaw, ← hg]
    rfl)

theorem T2Endo_mkPic0 {F : Type*} [Field F] [CharZero F] (D : Div F) (hD : degDiv D = 0) :
    T2Endo (mkPic0 D hD) = mkPic0 (T2Div D) (by rw [degDiv_T2Div, hD, mul_zero]) :=
  rfl

/-- The Hecke endomorphism `π₇ = T₂ + 3 : Pic0 F →+ Pic0 F` (norm `7` in the Hecke algebra). -/
noncomputable def pi7Endo {F : Type*} [Field F] [CharZero F] : Pic0 F →+ Pic0 F :=
  T2Endo + (3 : ℤ) • AddMonoidHom.id (Pic0 F)

theorem pi7Endo_apply {F : Type*} [Field F] [CharZero F] (x : Pic0 F) :
    pi7Endo x = T2Endo x + (3 : ℤ) • x := rfl

/-! ## Section 3: Base-Change Functoriality `mapDiv_T2Div` and `mapPic0_T2Endo` -/

/-- Helper: `mapDiv φ` maps effective divisors to effective divisors and is monotone. -/
private lemma mapDiv_nonneg {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {E : Div F} (hE : 0 ≤ E) : 0 ≤ mapDiv φ E := by
  unfold mapDiv
  rw [specDiv_of_nonneg (R := F) φ hE]
  exact specEff_nonneg φ hE

private lemma mapDiv_mono {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {E1 E2 : Div F} (h12 : E1 ≤ E2) : mapDiv φ E1 ≤ mapDiv φ E2 := by
  have hsub : 0 ≤ mapDiv φ (E2 - E1) := mapDiv_nonneg φ (sub_nonneg.mpr h12)
  rw [map_sub] at hsub
  exact sub_nonneg.mp hsub

private lemma mapV_inj (d : ℕ) {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    {f : V d F} (h : mapV d φ f = 0) : f = 0 := by
  ext m
  exact φ.injective (by simpa [mapV] using congrFun h m)

private lemma evalV_mapV_three (d : ℕ) {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (f : V d F) (x y z : F) :
    evalV d (mapV d φ f) (φ x) (φ y) (φ z) = φ (evalV d f x y z) := by
  simp only [evalV, mapV, map_sum, map_mul, map_pow]

/-- Every place `u : Place L` lies over AT MOST ONE place `w : Place F` under `mapDiv φ`! -/
theorem mapDiv_single_unique {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) (u : Place L) {w1 w2 : Place F}
    (h1 : mapDiv φ (Finsupp.single w1 (1 : ℤ)) u ≠ 0)
    (h2 : mapDiv φ (Finsupp.single w2 (1 : ℤ)) u ≠ 0) : w1 = w2 := by
  have hinf_eq : ∀ p : InfPlace,
      mapDiv φ (Finsupp.single (Place.inf p) (1 : ℤ)) = Finsupp.single (Place.inf p) (1 : ℤ) := by
    intro p
    cases p with
    | P0 =>
      have h := mapDiv_ptPlace φ (P0_pt F)
      have hpL : mapPt φ (P0_pt F) = P0_pt L :=
        mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
      simpa [ptPlace_P0, hpL] using h
    | P1 =>
      have h := mapDiv_ptPlace φ (P1_pt F)
      have hpL : mapPt φ (P1_pt F) = P1_pt L :=
        mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
      simpa [ptPlace_P1, hpL] using h
    | P2 =>
      have h := mapDiv_ptPlace φ (P2_pt F)
      have hpL : mapPt φ (P2_pt F) = P2_pt L :=
        mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
      simpa [ptPlace_P2, hpL] using h
  have hfin_not_inf : ∀ (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) (p : InfPlace),
      mapDiv φ (Finsupp.single (Place.fin w) (1 : ℤ)) (Place.inf p) = 0 := by
    intro w p
    let d : ℕ := placeDeg (Place.fin w) + 10
    have hdeg_single : ∀ x : Place F, degDiv (Finsupp.single x (1 : ℤ)) = (placeDeg x : ℤ) := fun x => by
      simp [degDiv, Finsupp.sum_single_index]
    let D0 : Div F := Finsupp.single (Place.fin w) (1 : ℤ)
    have hD0_deg : degDiv D0 = (placeDeg (Place.fin w) : ℤ) := hdeg_single (Place.fin w)
    have hD0_nn : 0 ≤ D0 := fun x => by by_cases hx : x = Place.fin w <;> simp [D0, hx]
    have hsub_ne : (homSpace d (D0 + Finsupp.single (Place.inf p) (1 : ℤ))).comap (homSpace d D0).subtype ≠ ⊤ := by
      intro htop
      have hle : homSpace d D0 ≤ homSpace d (D0 + Finsupp.single (Place.inf p) (1 : ℤ)) := fun f hf => by
        have : (⟨f, hf⟩ : homSpace d D0) ∈ _ := htop.symm ▸ Submodule.mem_top
        exact this
      have h1 := finrank_homSpace_eq d hD0_nn (by rw [hD0_deg]; dsimp [d]; omega)
      have hD1_nn : 0 ≤ D0 + Finsupp.single (Place.inf p) (1 : ℤ) := fun x => by
        by_cases hx1 : x = Place.fin w <;> by_cases hx2 : x = Place.inf p <;> simp [D0, hx1, hx2]
      have hdeg_p : placeDeg (Place.inf p : Place F) = 1 := rfl
      have hD1_deg : degDiv (D0 + Finsupp.single (Place.inf p) (1 : ℤ)) = (placeDeg (Place.fin w) : ℤ) + 1 := by
        rw [map_add, hD0_deg, hdeg_single, hdeg_p]; push_cast; ring
      have h2 := finrank_homSpace_eq d hD1_nn (by rw [hD1_deg]; dsimp [d]; omega)
      have hmono := Submodule.finrank_mono hle
      rw [hD0_deg] at h1
      rw [hD1_deg] at h2
      omega
    have hex : ∃ f : homSpace d D0, f ∉ (homSpace d (D0 + Finsupp.single (Place.inf p) (1 : ℤ))).comap
        (homSpace d D0).subtype := by
      by_contra hall; push Not at hall
      exact hsub_ne (eq_top_iff.mpr fun z _ => hall z)
    rcases hex with ⟨⟨f, hf_mem⟩, hf_not⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hf_not
    dsimp only at hf_not
    have hf_ne : f ≠ 0 := fun h0 => hf_not (by rw [h0]; exact (homSpace _ _).zero_mem)
    have hf_p0 : divHom d f hf_ne (Place.inf p) = 0 := by
      have hge0 : 0 ≤ divHom d f hf_ne (Place.inf p) := by
        simpa [Finsupp.zero_apply] using divHom_nonneg d f hf_ne (Place.inf p)
      by_contra hne0
      apply hf_not
      intro hf' x
      by_cases hx1 : x = Place.fin w
      · rw [hx1]; simp [D0]; exact (by have := hf_mem hf' (Place.fin w); simpa [D0] using this)
      · by_cases hx2 : x = Place.inf p
        · rw [hx2]; simp [D0]; omega
        · simp [D0, hx1, hx2]; exact divHom_nonneg d f hf' x
    have hf_map_ne : mapV d φ f ≠ 0 := fun h0 => hf_ne (mapV_inj d φ h0)
    have hf_map_p0 : divHom d (mapV d φ f) hf_map_ne (Place.inf p) = 0 := by
      have hge0 : 0 ≤ divHom d (mapV d φ f) hf_map_ne (Place.inf p) := by
        simpa [Finsupp.zero_apply] using divHom_nonneg d (mapV d φ f) hf_map_ne (Place.inf p)
      by_contra hne0
      have hpos : 0 < divHom d (mapV d φ f) hf_map_ne (Place.inf p) := by omega
      cases p with
      | P0 =>
        have hptL : ptPlace (mkPt (1 : L) 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)) = Place.inf .P0 :=
          ptPlace_P0 L
        have h := (divHom_ptPlace_pos_iff d (mapV d φ f) hf_map_ne (x := (1 : L)) (y := 0) (z := 0)
          (Or.inl one_ne_zero) (by unfold qfPoly; ring)).mp (by rw [hptL]; exact hpos)
        have hmap := evalV_mapV_three d φ f 1 0 0
        simp only [map_one, map_zero] at hmap
        rw [hmap] at h
        have hF : evalV d f (1 : F) 0 0 = 0 := φ.injective (by rwa [map_zero])
        have hposF := (divHom_ptPlace_pos_iff d f hf_ne (x := (1 : F)) (y := 0) (z := 0)
          (Or.inl one_ne_zero) (by unfold qfPoly; ring)).mpr hF
        have hptF : ptPlace (mkPt (1 : F) 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)) = Place.inf .P0 :=
          ptPlace_P0 F
        rw [hptF] at hposF; omega
      | P1 =>
        have hptL : ptPlace (mkPt (0 : L) 1 0 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring)) = Place.inf .P1 :=
          ptPlace_P1 L
        have h := (divHom_ptPlace_pos_iff d (mapV d φ f) hf_map_ne (x := (0 : L)) (y := 1) (z := 0)
          (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring)).mp (by rw [hptL]; exact hpos)
        have hmap := evalV_mapV_three d φ f 0 1 0
        simp only [map_one, map_zero] at hmap
        rw [hmap] at h
        have hF : evalV d f (0 : F) 1 0 = 0 := φ.injective (by rwa [map_zero])
        have hposF := (divHom_ptPlace_pos_iff d f hf_ne (x := (0 : F)) (y := 1) (z := 0)
          (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring)).mpr hF
        have hptF : ptPlace (mkPt (0 : F) 1 0 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring)) = Place.inf .P1 :=
          ptPlace_P1 F
        rw [hptF] at hposF; omega
      | P2 =>
        have hptL : ptPlace (mkPt (1 : L) 1 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)) = Place.inf .P2 :=
          ptPlace_P2 L
        have h := (divHom_ptPlace_pos_iff d (mapV d φ f) hf_map_ne (x := (1 : L)) (y := 1) (z := 0)
          (Or.inl one_ne_zero) (by unfold qfPoly; ring)).mp (by rw [hptL]; exact hpos)
        have hmap := evalV_mapV_three d φ f 1 1 0
        simp only [map_one, map_zero] at hmap
        rw [hmap] at h
        have hF : evalV d f (1 : F) 1 0 = 0 := φ.injective (by rwa [map_zero])
        have hposF := (divHom_ptPlace_pos_iff d f hf_ne (x := (1 : F)) (y := 1) (z := 0)
          (Or.inl one_ne_zero) (by unfold qfPoly; ring)).mpr hF
        have hptF : ptPlace (mkPt (1 : F) 1 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring)) = Place.inf .P2 :=
          ptPlace_P2 F
        rw [hptF] at hposF; omega
    have hle := mapDiv_mono φ (hf_mem hf_ne) (Place.inf p)
    rw [mapDiv_divHom φ f hf_ne, hf_map_p0] at hle
    have hnn : 0 ≤ mapDiv φ D0 (Place.inf p) := by
      simpa [Finsupp.zero_apply] using mapDiv_nonneg φ hD0_nn (Place.inf p)
    change mapDiv φ D0 (Place.inf p) = 0
    omega
  -- Now split on `u`!
  cases u with
  | inr p =>
    cases w1 with
    | inl w1' => exact absurd (hfin_not_inf w1' p) h1
    | inr p1 =>
      cases w2 with
      | inl w2' => exact absurd (hfin_not_inf w2' p) h2
      | inr p2 =>
        change mapDiv φ (Finsupp.single (Place.inf p1) (1 : ℤ)) (Place.inf p) ≠ 0 at h1
        change mapDiv φ (Finsupp.single (Place.inf p2) (1 : ℤ)) (Place.inf p) ≠ 0 at h2
        rw [hinf_eq p1] at h1; rw [hinf_eq p2] at h2
        have hp1 : p1 = p := by
          by_contra hne
          exact h1 (Finsupp.single_eq_of_ne (fun h => hne (Sum.inr.inj h.symm)))
        have hp2 : p2 = p := by
          by_contra hne
          exact h2 (Finsupp.single_eq_of_ne (fun h => hne (Sum.inr.inj h.symm)))
        rw [hp1, hp2]
  | inl u' =>
    have hinf_fin : ∀ p : InfPlace, mapDiv φ (Finsupp.single (Place.inf p) (1 : ℤ)) (Place.fin u') = 0 := by
      intro p
      rw [hinf_eq p]
      exact Finsupp.single_eq_of_ne (by simp)
    cases w1 with
    | inr p1 => exact absurd (hinf_fin p1) h1
    | inl w1' =>
      cases w2 with
      | inr p2 => exact absurd (hinf_fin p2) h2
      | inl w2' =>
        -- Both `w1'` and `w2'` are finite places of `F` with `(mapDiv φ (single w_i 1)) (Place.fin u') > 0`!
        -- Prove `w_i.asIdeal ≤ u'.asIdeal.comap (mapAff φ)` for `i = 1, 2`, hence `w1' = w2'` by maximality!
        have hle_comap : ∀ (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F)),
            mapDiv φ (Finsupp.single (Place.fin w) (1 : ℤ)) (Place.fin u') ≠ 0 →
            w.asIdeal ≤ u'.asIdeal.comap (mapAff φ) := by
          intro w hw_ne a ha
          by_cases ha0 : a = 0
          · rw [ha0]; exact Ideal.zero_mem _
          · have haK : algebraMap (QfAffRing F) (QfFuncField F) a ≠ 0 :=
              fun h0 => ha0 (affToFuncField_injective F (by rwa [map_zero]))
            -- Choose `d : ℕ` so `algebraMap a ∈ rrSpace (d • H_Z F)`!
            let d : ℕ := max (max (-ordAt (Place.inf .P0) (Units.mk0 _ haK)).toNat
              (-ordAt (Place.inf .P1) (Units.mk0 _ haK)).toNat)
              (-ordAt (Place.inf .P2) (Units.mk0 _ haK)).toNat + 1
            have ha_rr : algebraMap (QfAffRing F) (QfFuncField F) a ∈ rrSpace (d • H_Z F) := by
              intro hne v
              cases v with
              | inl w' =>
                simp only [Finsupp.smul_apply, nsmul_eq_mul, H_Z_apply_fin, mul_zero, neg_zero]
                rw [ordAt_fin_algebraMap w' ha0]; exact Nat.cast_nonneg _
              | inr p =>
                simp only [Finsupp.smul_apply, nsmul_eq_mul]
                cases p with
                | P0 =>
                  change -((d : ℤ) * H_Z F (Place.inf .P0)) ≤ ordAt (Place.inf .P0) (Units.mk0 _ haK)
                  rw [H_Z_apply_P0]; dsimp [d]; omega
                | P1 =>
                  change -((d : ℤ) * H_Z F (Place.inf .P1)) ≤ ordAt (Place.inf .P1) (Units.mk0 _ haK)
                  rw [H_Z_apply_P1]; dsimp [d]; omega
                | P2 =>
                  change -((d : ℤ) * H_Z F (Place.inf .P2)) ≤ ordAt (Place.inf .P2) (Units.mk0 _ haK)
                  rw [H_Z_apply_P2]; dsimp [d]; omega
            obtain ⟨f, hf_eq⟩ := toFuncField_surj_rrSpace d ha_rr
            have hf_ne : f ≠ 0 := fun h0 => haK (by rw [← hf_eq, h0, map_zero])
            have hle_div : Finsupp.single (Place.fin w) (1 : ℤ) ≤ divHom d f hf_ne := by
              intro v
              by_cases hv : v = Place.fin w
              · rw [hv, Finsupp.single_eq_same, divHom, Finsupp.add_apply, divFuncRaw_apply,
                  Finsupp.smul_apply, H_Z_apply_fin, smul_zero, add_zero]
                have hu : toFuncFieldUnit d f hf_ne = Units.mk0 _ haK := Units.ext hf_eq
                rw [hu, ordAt_fin_algebraMap w ha0]
                have hfin : FiniteMultiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
                  FiniteMultiplicity.of_prime_left w.prime (mt Ideal.span_singleton_eq_bot.mp ha0)
                have hge1 : 1 ≤ multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) := by
                  rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
                    Ideal.span_singleton_le_iff_mem]
                  exact ha
                omega
              · rw [Finsupp.single_eq_of_ne hv]; exact divHom_nonneg d f hf_ne v
            have hmono := mapDiv_mono φ hle_div (Place.fin u')
            have hf_map_ne : mapV d φ f ≠ 0 := fun h0 => hf_ne (mapV_inj d φ h0)
            rw [mapDiv_divHom φ f hf_ne] at hmono
            have hpos : 0 < mapDiv φ (Finsupp.single (Place.fin w) (1 : ℤ)) (Place.fin u') := by
              have hnn : 0 ≤ mapDiv φ (Finsupp.single (Place.fin w) (1 : ℤ)) (Place.fin u') := by
                simpa [Finsupp.zero_apply] using mapDiv_nonneg φ (E := Finsupp.single (Place.fin w) (1 : ℤ))
                  (fun x => by by_cases hx : x = Place.fin w <;> simp [hx]) (Place.fin u')
              omega
            have hord_pos : 0 < ordAt (Place.fin u') (toFuncFieldUnit d (mapV d φ f) hf_map_ne) := by
              have hdiv_u : divHom d (mapV d φ f) hf_map_ne (Place.fin u') =
                  ordAt (Place.fin u') (toFuncFieldUnit d (mapV d φ f) hf_map_ne) := by
                simp [divHom, H_Z_apply_fin]
              omega
            have hma0 : mapAff φ a ≠ 0 := fun h0 => ha0 (mapAff_injective φ (by rwa [map_zero]))
            have hmaK : algebraMap (QfAffRing L) (QfFuncField L) (mapAff φ a) ≠ 0 :=
              fun h0 => hma0 (affToFuncField_injective L (by rwa [map_zero]))
            have htu_eq : toFuncFieldUnit d (mapV d φ f) hf_map_ne = Units.mk0 _ hmaK := by
              ext
              change toFuncField d (mapV d φ f) = algebraMap (QfAffRing L) (QfFuncField L) (mapAff φ a)
              rw [← mapFunc_toFuncField φ f, hf_eq, mapFunc_algebraMap_aff φ a]
            rw [htu_eq, ordAt_fin_algebraMap u' hma0] at hord_pos
            have hfin : FiniteMultiplicity u'.asIdeal (Ideal.span ({mapAff φ a} : Set (QfAffRing L))) :=
              FiniteMultiplicity.of_prime_left u'.prime (mt Ideal.span_singleton_eq_bot.mp hma0)
            have hge1 : 1 ≤ multiplicity u'.asIdeal (Ideal.span ({mapAff φ a} : Set (QfAffRing L))) := by omega
            rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
              Ideal.span_singleton_le_iff_mem] at hge1
            exact hge1
        have hle1 := hle_comap w1' h1
        have hle2 := hle_comap w2' h2
        have hcomap_ne_top : u'.asIdeal.comap (mapAff φ) ≠ ⊤ := fun htop =>
          u'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by
            have : (1 : QfAffRing F) ∈ u'.asIdeal.comap (mapAff φ) := htop ▸ Submodule.mem_top
            simpa using this) isUnit_one)
        have hmax1 : w1'.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w1'.ne_bot w1'.isPrime
        have hmax2 : w2'.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w2'.ne_bot w2'.isPrime
        have heq1 : w1'.asIdeal = u'.asIdeal.comap (mapAff φ) := hmax1.eq_of_le hcomap_ne_top hle1
        have heq2 : w2'.asIdeal = u'.asIdeal.comap (mapAff φ) := hmax2.eq_of_le hcomap_ne_top hle2
        congr 1
        exact IsDedekindDomain.HeightOneSpectrum.ext (heq1.trans heq2.symm)

/-- **Base-Change Compatibility of `T2Div`**:
For ANY field homomorphism `φ : F →+* L` between characteristic-0 fields,
`mapDiv φ (T2Div D) = T2Div (mapDiv φ D)`! -/
theorem mapDiv_T2Div {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) (D : Div F) :
    mapDiv φ (T2Div D) = T2Div (mapDiv φ D) := by
  have hsingle : ∀ v : Place F,
      mapDiv φ (T2Place v) = T2Div (mapDiv φ (Finsupp.single v (1 : ℤ))) := by
    intro v
    ext u
    -- Construct the finite set `Bad` of places `w ≠ v` that could contribute to either side at `u`!
    -- At most 1 place `v0` of `F` can satisfy `mapDiv φ (single v0 1) u ≠ 0`, and at most 3 places `w`
    -- can satisfy `T2Place w v0 ≠ 0`; similarly at most 3 places `u'` satisfy `T2Place u' u ≠ 0`!
    have hBad1_fin : {w : Place F | mapDiv φ (T2Place w) u ≠ 0}.Finite := by
      by_cases hex0 : ∃ v0 : Place F, mapDiv φ (Finsupp.single v0 (1 : ℤ)) u ≠ 0
      · rcases hex0 with ⟨v0, hv0⟩
        refine ((T2Place v0).support.finite_toSet).subset fun w hw => ?_
        -- If `mapDiv φ (T2Place w) u ≠ 0`, then `v0 ∈ (T2Place w).support`, hence `w ∈ (T2Place v0).support`!
        have hrepr : T2Place w = ∑ x ∈ (T2Place w).support, Finsupp.single x (T2Place w x) :=
          (Finsupp.sum_single _).symm
        have hne_sum : (∑ x ∈ (T2Place w).support,
            T2Place w x * mapDiv φ (Finsupp.single x (1 : ℤ)) u) ≠ 0 := by
          have h1 : mapDiv φ (T2Place w) u = ∑ x ∈ (T2Place w).support,
              T2Place w x * mapDiv φ (Finsupp.single x (1 : ℤ)) u := by
            conv_lhs => rw [hrepr]
            rw [map_sum]
            simp only [finsupp_sum_apply]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hsm : Finsupp.single x (T2Place w x) = T2Place w x • Finsupp.single x (1 : ℤ) := by
              ext y; by_cases hy : y = x <;> simp [hy]
            rw [hsm, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
          rwa [← h1]
        have hv0_mem : v0 ∈ (T2Place w).support := by
          by_contra hnot
          apply hne_sum
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxv0 : x ≠ v0 := fun h => hnot (h ▸ hx)
          have hx0 : mapDiv φ (Finsupp.single x (1 : ℤ)) u = 0 := by
            by_contra hne
            exact hxv0 (mapDiv_single_unique φ u hne hv0)
          rw [hx0, mul_zero]
        have hpos : T2Place w v0 ≠ 0 := Finsupp.mem_support_iff.mp hv0_mem
        rw [← T2Div_single_one, T2Div_apply] at hpos
        obtain ⟨W, _, hW⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
        have hw_eq : t2Proj2Place v0 W = w := by
          by_contra hne
          rw [Finsupp.single_eq_of_ne hne, mul_zero] at hW
          exact hW rfl
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        have hsum_pos : 0 < T2Place v0 w := by
          simp only [T2Place, finsupp_sum_apply, Finsupp.smul_apply, smul_eq_mul]
          refine Finset.sum_pos' (fun W' _ => ?_) ⟨W, Finset.mem_univ W, ?_⟩
          · by_cases h : (t2SwapPair ⟨v0, W'⟩).1 = w
            · have hs : (Finsupp.single (t2SwapPair ⟨v0, W'⟩).1 (1 : ℤ)) w = 1 := by
                rw [h, Finsupp.single_eq_same]
              rw [hs, mul_one]; exact Nat.cast_nonneg _
            · rw [Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]
          · change 0 < ((t2InertiaDeg _ _ * t2RamIdx v0 W : ℕ) : ℤ) *
              (Finsupp.single (t2Proj2Place v0 W) (1 : ℤ)) w
            rw [hw_eq, Finsupp.single_eq_same, mul_one]
            exact Nat.cast_pos.mpr (Nat.mul_pos (t2InertiaDeg_pos _ _) (t2RamIdx_pos v0 W))
        omega
      · push Not at hex0
        refine Set.finite_empty.subset fun w hw => ?_
        exfalso; apply hw
        have hrepr : T2Place w = ∑ x ∈ (T2Place w).support, Finsupp.single x (T2Place w x) :=
          (Finsupp.sum_single _).symm
        conv_lhs => rw [hrepr]
        rw [map_sum]
        simp only [finsupp_sum_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hsm : Finsupp.single x (T2Place w x) = T2Place w x • Finsupp.single x (1 : ℤ) := by
          ext y; by_cases hy : y = x <;> simp [hy]
        rw [hsm, map_zsmul, Finsupp.smul_apply, smul_eq_mul, hex0 x, mul_zero]
    have hBad2_fin : {w : Place F | T2Div (mapDiv φ (Finsupp.single w (1 : ℤ))) u ≠ 0}.Finite := by
      have hsub : {w : Place F | T2Div (mapDiv φ (Finsupp.single w (1 : ℤ))) u ≠ 0} ⊆
          ⋃ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing u),
            {w : Place F | mapDiv φ (Finsupp.single w (1 : ℤ)) (t2Proj2Place u W) ≠ 0} := by
        intro w hw
        rw [Set.mem_ofPred_eq, T2Div_apply] at hw
        obtain ⟨W, _, hW⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
        refine Set.mem_iUnion.mpr ⟨W, fun h0 => hW (by rw [h0, mul_zero])⟩
      refine (Set.finite_iUnion fun W => ?_).subset hsub
      exact Set.Subsingleton.finite fun w1 h1 w2 h2 => mapDiv_single_unique φ (t2Proj2Place u W) h1 h2
    let Bad : Finset (Place F) := (hBad1_fin.toFinset ∪ hBad2_fin.toFinset).erase v
    have hv_not_Bad : v ∉ Bad := Finset.notMem_erase v _
    obtain ⟨g, hg_v, hg_Bad⟩ := exists_func_ordAt_one_avoid v Bad hv_not_Bad
    have hglob : mapDiv φ (T2Div (divFuncRaw g)) = T2Div (mapDiv φ (divFuncRaw g)) := by
      rw [T2Div_divFuncRaw, mapDiv_divFuncRaw, mapFuncU_t2Norm, ← T2Div_divFuncRaw, ← mapDiv_divFuncRaw]
    have hglob_u := congrArg (fun E : Div L => E u) hglob
    have hrepr_g : divFuncRaw g = ∑ w ∈ (divFuncRaw g).support, Finsupp.single w (ordAt w g) :=
      (Finsupp.sum_single (divFuncRaw g)).symm
    have hv_supp : v ∈ (divFuncRaw g).support := by
      rw [Finsupp.mem_support_iff, divFuncRaw_apply, hg_v]; norm_num
    have hLHS : mapDiv φ (T2Div (divFuncRaw g)) u = mapDiv φ (T2Place v) u := by
      conv_lhs => rw [hrepr_g]
      rw [map_sum, map_sum]
      simp only [finsupp_sum_apply, T2Div_single, map_zsmul,
        Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single v]
      · rw [hg_v, one_mul]
      · intro w hw hwv
        have hord_ne : ordAt w g ≠ 0 := by simpa [divFuncRaw_apply] using Finsupp.mem_support_iff.mp hw
        have hw_not_Bad : w ∉ Bad := fun hB => hord_ne (hg_Bad w hB)
        have hzero : mapDiv φ (T2Place w) u = 0 := by
          by_contra hne
          exact hw_not_Bad (Finset.mem_erase.mpr ⟨hwv,
            Finset.mem_union_left _ (hBad1_fin.mem_toFinset.mpr hne)⟩)
        rw [hzero, mul_zero]
      · intro hnot; exact absurd hv_supp hnot
    have hRHS : T2Div (mapDiv φ (divFuncRaw g)) u = T2Div (mapDiv φ (Finsupp.single v (1 : ℤ))) u := by
      conv_lhs => rw [hrepr_g]
      rw [map_sum, map_sum]
      simp only [finsupp_sum_apply]
      rw [Finset.sum_eq_single v]
      · rw [hg_v]
      · intro w hw hwv
        have hord_ne : ordAt w g ≠ 0 := by simpa [divFuncRaw_apply] using Finsupp.mem_support_iff.mp hw
        have hw_not_Bad : w ∉ Bad := fun hB => hord_ne (hg_Bad w hB)
        have hzero : T2Div (mapDiv φ (Finsupp.single w (1 : ℤ))) u = 0 := by
          by_contra hne
          exact hw_not_Bad (Finset.mem_erase.mpr ⟨hwv,
            Finset.mem_union_right _ (hBad2_fin.mem_toFinset.mpr hne)⟩)
        have hsm : Finsupp.single w (ordAt w g) = ordAt w g • Finsupp.single w (1 : ℤ) := by
          ext y; by_cases hy : y = w <;> simp [hy]
        rw [hsm, map_zsmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, hzero, mul_zero]
      · intro hnot; exact absurd hv_supp hnot
    rw [← hLHS, ← hRHS, hglob_u]
  have hrepr : D = ∑ v ∈ D.support, Finsupp.single v (D v) := (Finsupp.sum_single D).symm
  conv_lhs => rw [hrepr]
  conv_rhs => rw [hrepr]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hsm : Finsupp.single v (D v) = D v • Finsupp.single v (1 : ℤ) := by
    ext y; by_cases hy : y = v <;> simp [hy]
  rw [hsm, map_zsmul, map_zsmul, map_zsmul, map_zsmul, T2Div_single_one, hsingle v]

/-- Base-change functoriality of `T2Endo : Pic0 F →+ Pic0 F`. -/
theorem mapPic0_T2Endo {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) (x : Pic0 F) :
    mapPic0 φ (T2Endo x) = T2Endo (mapPic0 φ x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    have hD : degDiv D.1 = 0 := D.2
    change mapPic0 φ (T2Endo (mkPic0 D.1 hD)) = T2Endo (mapPic0 φ (mkPic0 D.1 hD))
    rw [T2Endo_mkPic0, mapPic0, specPic0_mkPic0, specPic0_mkPic0, T2Endo_mkPic0]
    congr 1
    exact mapDiv_T2Div φ D.1

/-- Base-change functoriality of `pi7Endo : Pic0 F →+ Pic0 F`. -/
theorem mapPic0_pi7Endo {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    (φ : F →+* L) (x : Pic0 F) :
    mapPic0 φ (pi7Endo x) = pi7Endo (mapPic0 φ x) := by
  simp only [pi7Endo_apply, map_add, map_zsmul, mapPic0_T2Endo]

end Stage2
end BdmtvSplitCartan13

end MergedPart1
