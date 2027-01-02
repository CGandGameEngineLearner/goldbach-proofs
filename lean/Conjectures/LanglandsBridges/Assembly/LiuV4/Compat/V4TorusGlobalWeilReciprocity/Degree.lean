-- Adapted from the community proof Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Degree in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 9d4e8d8242259d6ee10b351e6fe0f3af2aeb1cf3.
-- Import paths point to the compatible assembly copies. Liuxiv is named LB4Liuxiv to keep the two degree constructions distinct.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.DegreeBase

-- Adapted from Conjectures.Liuxiv.FunctionFieldIdeleDivisor
section
noncomputable section

namespace LB4Liuxiv.DiscreteValuationOrder

open Valuation.IsRankOneDiscrete

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) [v.IsRankOneDiscrete]

/-- Every nonzero value is a power of the generator strictly below one. -/
theorem exists_order (x : Kˣ) : ∃ n : ℤ, (generator v : Γ) ^ n = v x.val := by
  let y := Units.map (v : K →*₀ Γ).toMonoidHom x
  have h : y ∈ Subgroup.zpowers (generator v) := by
    rw [generator_zpowers_eq_valueGroup]
    exact MonoidWithZeroHom.mem_valueGroup _ ⟨x.val, rfl⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h
  exact ⟨n, (Units.val_zpow_eq_zpow_val (generator v) n).symm.trans (congrArg Units.val hn)⟩

def ord (x : Kˣ) : ℤ := (exists_order v x).choose

theorem pow_ord (x : Kˣ) : (generator v : Γ) ^ ord v x = v x.val :=
  (exists_order v x).choose_spec

theorem pow_strictAnti : StrictAnti (fun n : ℤ => (generator v : Γ) ^ n) :=
  zpow_right_strictAnti₀ (Units.zero_lt _) (generator_lt_one v)

theorem ord_eq_iff (x : Kˣ) (n : ℤ) :
    ord v x = n ↔ v x.val = (generator v : Γ) ^ n := by
  rw [← pow_ord]
  exact (pow_strictAnti v).injective.eq_iff.symm

theorem ord_one : ord v 1 = 0 := by rw [ord_eq_iff, zpow_zero, Units.val_one, map_one]

theorem ord_mul (x y : Kˣ) : ord v (x * y) = ord v x + ord v y := by
  rw [ord_eq_iff, zpow_add₀ (generator_ne_zero v), pow_ord, pow_ord, Units.val_mul, map_mul]

theorem ord_inv (x : Kˣ) : ord v x⁻¹ = -ord v x := by
  rw [eq_neg_iff_add_eq_zero, ← ord_mul, inv_mul_cancel, ord_one]

def ordHom : Kˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (ord v x)
  map_one' := congrArg Multiplicative.ofAdd (ord_one v)
  map_mul' x y := congrArg Multiplicative.ofAdd (ord_mul v x y)

theorem ord_zpow (x : Kˣ) (n : ℤ) : ord v (x ^ n) = n * ord v x := by
  have h := congrArg Multiplicative.toAdd (map_zpow (ordHom v) x n)
  simpa only [ordHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    toAdd_zpow, zsmul_eq_mul, Int.cast_id] using h

theorem ord_nonneg_iff (x : Kˣ) : 0 ≤ ord v x ↔ v x.val ≤ 1 := by
  have h := (pow_strictAnti v).le_iff_ge (a := ord v x) (b := 0)
  simpa only [pow_ord, zpow_zero] using h.symm

theorem ord_pos_iff (x : Kˣ) : 0 < ord v x ↔ v x.val < 1 := by
  have h := (pow_strictAnti v).lt_iff_gt (a := ord v x) (b := 0)
  simpa only [pow_ord, zpow_zero] using h.symm

theorem ord_eq_zero_iff (x : Kˣ) : ord v x = 0 ↔ v x.val = 1 := by
  rw [ord_eq_iff, zpow_zero]

theorem ord_eq_one_iff (x : Kˣ) : ord v x = 1 ↔ v.IsUniformizer x.val := by
  rw [ord_eq_iff, zpow_one, Valuation.IsUniformizer.iff]

theorem exists_order_one : ∃ π : Kˣ, ord v π = 1 := by
  obtain ⟨x, hx⟩ := generator_mem_range K v
  have hx0 : x ≠ 0 := by
    intro he
    exact generator_ne_zero v (hx.symm.trans (he ▸ map_zero _))
  exact ⟨Units.mk0 x hx0, (ord_eq_one_iff v _).2 hx⟩

theorem ord_surjective : Function.Surjective (ord v) := by
  obtain ⟨x, hx⟩ := exists_order_one v
  intro n
  exact ⟨x ^ n, by rw [ord_zpow, hx, mul_one]⟩

theorem ord_eq_zero_iff_mem_units (x : Kˣ) :
    ord v x = 0 ↔ x ∈ v.valuationSubring.toSubmonoid.units := by
  change _ ↔ v x.val ≤ 1 ∧ v (x⁻¹).val ≤ 1
  rw [← ord_nonneg_iff, ← ord_nonneg_iff, ord_inv, neg_nonneg]
  exact le_antisymm_iff.trans and_comm

/-- A local unit times a prescribed uniformizer power, uniquely at the level of orders. -/
theorem decomposition_iff (π x : Kˣ) (hπ : v.IsUniformizer π.val) (n : ℤ) :
    ord v x = n ↔ x / π ^ n ∈ v.valuationSubring.toSubmonoid.units := by
  rw [← ord_eq_zero_iff_mem_units, div_eq_mul_inv, ord_mul, ord_inv, ord_zpow,
      (ord_eq_one_iff v π).2 hπ, mul_one, ← sub_eq_add_neg, sub_eq_zero]

theorem ordHom_ker : (ordHom v).ker = v.valuationSubring.toSubmonoid.units := by
  ext x
  change ord v x = 0 ↔ _
  exact ord_eq_zero_iff_mem_units v x

end LB4Liuxiv.DiscreteValuationOrder
end

noncomputable section
namespace LB4Liuxiv.FunctionFieldIdeleDivisor

open Filter Topology FunctionFieldIdeleTopology DiscreteValuationOrder
open scoped RestrictedProduct

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)

abbrev valuationAt := (Valued.v : Valuation v.localField v.valSubring.ValueGroup)

def ordAt (u : v.localFieldˣ) : ℤ :=
  letI := v.localValuation_discrete h
  ord (valuationAt v) u

theorem ordAt_one : ordAt h v 1 = 0 := by
  have := v.localValuation_discrete h
  exact ord_one (valuationAt v)

theorem ordAt_mul (u z : v.localFieldˣ) :
    ordAt h v (u * z) = ordAt h v u + ordAt h v z := by
  have := v.localValuation_discrete h
  exact ord_mul (valuationAt v) u z

theorem ordAt_zpow (u : v.localFieldˣ) (n : ℤ) :
    ordAt h v (u ^ n) = n * ordAt h v u := by
  have := v.localValuation_discrete h
  exact ord_zpow (valuationAt v) u n

theorem ordAt_eq_one_iff (u : v.localFieldˣ) :
    ordAt h v u = 1 ↔ @Valuation.IsUniformizer _ _ _ _ (valuationAt v)
      (v.localValuation_discrete h) u.val := by
  have := v.localValuation_discrete h
  exact ord_eq_one_iff (valuationAt v) u

theorem ordAt_eq_zero_iff (u : v.localFieldˣ) :
    ordAt h v u = 0 ↔ u ∈ localUnits v := by
  have := v.localValuation_discrete h
  exact ord_eq_zero_iff_mem_units (valuationAt v) u

theorem ordAt_pos_iff (u : v.localFieldˣ) :
    0 < ordAt h v u ↔ valuationAt v u.val < 1 := by
  have := v.localValuation_discrete h
  exact ord_pos_iff (valuationAt v) u

theorem ordAt_nonneg_iff (u : v.localFieldˣ) :
    0 ≤ ordAt h v u ↔ u.val ∈ v.localIntegers := by
  have := v.localValuation_discrete h
  exact ord_nonneg_iff (valuationAt v) u

theorem exists_ordAt_one : ∃ π : v.localFieldˣ, ordAt h v π = 1 := by
  have := v.localValuation_discrete h
  exact exists_order_one (valuationAt v)

variable (x y : (FunctionFieldAdeleRing k F)ˣ)

theorem finite_ord_support :
    (Function.support fun w : GlobalFunctionFieldPlace k F =>
      ordAt h w (ideleGroupEquiv k F x w)).Finite := by
  apply (eventually_cofinite.mp (ideleGroupEquiv k F x).2).subset
  exact fun w hw hw' => hw ((ordAt_eq_zero_iff h w _).2 hw')

def divisor : GlobalFunctionFieldPlace k F →₀ ℤ :=
  Finsupp.ofSupportFinite _ (finite_ord_support h x)

theorem divisor_apply : divisor h x v = ordAt h v (ideleGroupEquiv k F x v) := rfl

theorem divisor_one : divisor h 1 = 0 := by
  ext w
  rw [divisor_apply, map_one]
  exact ordAt_one h w

theorem divisor_mul : divisor h (x * y) = divisor h x + divisor h y := by
  ext w
  rw [Finsupp.add_apply, divisor_apply, divisor_apply, divisor_apply, map_mul]
  exact ordAt_mul h w _ _

theorem divisor_inv : divisor h x⁻¹ = -divisor h x := by
  rw [eq_neg_iff_add_eq_zero, ← divisor_mul, inv_mul_cancel, divisor_one]

def divisorHom : (FunctionFieldAdeleRing k F)ˣ →* Multiplicative (GlobalFunctionFieldPlace k F →₀ ℤ) where
  toFun z := Multiplicative.ofAdd (divisor h z)
  map_one' := congrArg Multiplicative.ofAdd (divisor_one h)
  map_mul' z t := congrArg Multiplicative.ofAdd (divisor_mul h z t)

theorem divisor_eq_zero_iff : divisor h x = 0 ↔ x ∈ integralUnits k F := by
  rw [integralUnits, Subgroup.mem_comap, RestrictedProductLevelSplit.mem_fullLevel,
    DFunLike.ext_iff]
  exact forall_congr' (fun w => ordAt_eq_zero_iff h w _)

theorem divisorHom_ker : (divisorHom h).ker = integralUnits k F := by
  ext z
  exact divisor_eq_zero_iff h z

theorem divisor_locallyConstant :
    IsLocallyConstant (divisor h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have ho : IsOpen {t : (FunctionFieldAdeleRing k F)ˣ | t * z⁻¹ ∈ integralUnits k F} :=
    (integralUnits_open k F).preimage (continuous_id.mul continuous_const)
  filter_upwards [ho.mem_nhds (show z * z⁻¹ ∈ integralUnits k F by simp)] with t ht
  rw [← sub_eq_zero, sub_eq_add_neg, ← divisor_inv, ← divisor_mul]
  exact (divisor_eq_zero_iff h _).2 ht

/-- Fix one uniformizer at each place, including the places over infinity. -/
def uniformizerAt : v.localFieldˣ := (exists_ordAt_one h v).choose

theorem ordAt_uniformizerAt : ordAt h v (uniformizerAt h v) = 1 :=
  (exists_ordAt_one h v).choose_spec

variable (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

def lift : (FunctionFieldAdeleRing k F)ˣ :=
  (ideleGroupEquiv k F).symm ⟨fun w => uniformizerAt h w ^ D w, by
    apply eventually_cofinite.mpr
    apply D.support.finite_toSet.subset
    intro w hw
    change w ∈ D.support
    rw [Finsupp.mem_support_iff]
    intro he
    apply hw
    change uniformizerAt h w ^ D w ∈ localUnits w
    rw [he, zpow_zero]
    exact (localUnits w).one_mem⟩

theorem lift_apply : ideleGroupEquiv k F (lift h D) v = uniformizerAt h v ^ D v := by
  unfold lift
  erw [MulEquiv.apply_symm_apply]
  rfl

theorem lift_add : lift h (D + E) = lift h D * lift h E := by
  apply (ideleGroupEquiv k F).injective
  rw [map_mul]
  ext w
  rw [RestrictedProduct.mul_apply, lift_apply, lift_apply, lift_apply,
    Finsupp.add_apply, zpow_add]

theorem divisor_lift : divisor h (lift h D) = D := by
  ext w
  rw [divisor_apply, lift_apply, ordAt_zpow, ordAt_uniformizerAt, mul_one]

theorem divisor_surjective : Function.Surjective (divisor h) :=
  fun D => ⟨lift h D, divisor_lift h D⟩

theorem quotient_integral_iff :
    x / y ∈ integralUnits k F ↔ divisor h x = divisor h y := by
  rw [← divisor_eq_zero_iff h, div_eq_mul_inv, divisor_mul, divisor_inv,
    ← sub_eq_add_neg, sub_eq_zero]

theorem quotient_lift : x / lift h (divisor h x) ∈ integralUnits k F :=
  (quotient_integral_iff h _ _).2 (divisor_lift h _).symm

/-- The full group of divisors is the quotient by the integral units.
No choice of a global generator of the divisor group is needed. -/
def quotientEquiv :
    ((FunctionFieldAdeleRing k F)ˣ ⧸ integralUnits k F) ≃*
      Multiplicative (GlobalFunctionFieldPlace k F →₀ ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq (divisorHom_ker h).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (divisorHom h) (fun D =>
      ⟨lift h D.toAdd, congrArg Multiplicative.ofAdd (divisor_lift h D.toAdd)⟩))

theorem quotientEquiv_mk :
    quotientEquiv h (QuotientGroup.mk' (integralUnits k F) x) =
      Multiplicative.ofAdd (divisor h x) := rfl

theorem quotientEquiv_symm :
    (quotientEquiv h).symm (Multiplicative.ofAdd D) =
      QuotientGroup.mk' (integralUnits k F) (lift h D) := by
  apply (quotientEquiv h).injective
  rw [MulEquiv.apply_symm_apply, quotientEquiv_mk, divisor_lift]

omit [Algebra (RatFunc k) F] in
theorem discrete_quotient :
    DiscreteTopology ((FunctionFieldAdeleRing k F)ˣ ⧸ integralUnits k F) :=
  QuotientGroup.discreteTopology (integralUnits_open k F)

include h in
/-- A compact subgroup has trivial image at *every* order, including
the orders at the places above infinity. -/
theorem compact_le_integralUnits (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hc : IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    L ≤ integralUnits k F := by
  intro z hz
  rw [← divisor_eq_zero_iff h]
  ext w
  let f : (FunctionFieldAdeleRing k F)ˣ → ℤ := fun t => divisor h t w
  have hcont : Continuous f := ((divisor_locallyConstant h).comp (fun D => D w)).continuous
  have hf := (hc.image hcont).finite_of_discrete
  change f z = 0
  by_contra hn
  have hi : Function.Injective (fun n : ℤ => n * f z) :=
    fun _ _ e => mul_right_cancel₀ hn e
  apply Set.infinite_univ (α := ℤ)
  apply (hf.preimage hi.injOn).subset
  intro n _
  refine ⟨z ^ n, L.zpow_mem hz n, ?_⟩
  change ordAt h w (ideleGroupEquiv k F (z ^ n) w) =
    n * ordAt h w (ideleGroupEquiv k F z w)
  rw [map_zpow]
  exact ordAt_zpow h w _ n

include h in
/-- For a closed subgroup the converse holds, with no open hypothesis. -/
theorem compact_iff_le_integralUnits (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hc : IsClosed (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ) ↔ L ≤ integralUnits k F :=
  ⟨compact_le_integralUnits h L, fun hle =>
    (integralUnits_compact k F h).of_isClosed_subset hc hle⟩

end LB4Liuxiv.FunctionFieldIdeleDivisor
end
end

-- Adapted from Conjectures.Liuxiv.FunctionFieldLocalDegreeBound
section
noncomputable section
namespace LB4Liuxiv.FunctionFieldLocalDegreeBound

open Polynomial IntermediateField Module IsLocalRing
open FunctionFieldWeakApproximation FunctionFieldIdeleDivisor FunctionFieldIdeleTopology
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {R A : Type*} [CommRing R] [IsDomain R] [Algebra k R] [CommRing A] [Algebra k A]

/-- A polynomial relation lifts coefficient by coefficient because t maps to zero. -/
theorem coefficient_vanishing (f : R →ₐ[k] A) {t : R} (ht : f t = 0) (ht0 : t ≠ 0)
    {ι : Type*} {x : ι → R} (hx : LinearIndependent k (f ∘ x))
    (s : Finset ι) (p : ι → k[X]) (hp : ∑ i ∈ s, aeval t (p i) * x i = 0)
    (n : ℕ) (j : ι) (hj : j ∈ s) : (p j).coeff n = 0 := by
  have low (q : ι → k[X]) (hq : ∑ i ∈ s, aeval t (q i) * x i = 0) :
      ∀ i ∈ s, (q i).coeff 0 = 0 := by
    have red (a : k[X]) : f (aeval t a) = algebraMap k A (a.coeff 0) := by
      have he := congrArg (fun b => f (aeval t b)) (X_mul_divX_add a)
      simpa only [map_add, map_mul, aeval_X, aeval_C, ht, zero_mul, zero_add,
        AlgHom.commutes] using he.symm
    apply linearIndependent_iff'.mp hx s (fun i => (q i).coeff 0)
    simpa only [map_sum, map_mul, red, map_zero, Function.comp_apply, Algebra.smul_def]
      using congrArg f hq
  induction n generalizing p with
  | zero => exact low p hp j hj
  | succ n ih =>
    rw [← coeff_divX]
    apply ih (fun i => (p i).divX)
    apply mul_left_cancel₀ ht0
    rw [mul_zero, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hp
    have he : X * (p i).divX = p i := by
      simpa only [low p hp i hi, map_zero, add_zero] using X_mul_divX_add (p i)
    rw [← mul_assoc]
    exact congrArg (· * x i) (by simpa only [map_mul, aeval_X] using congrArg (aeval t) he)

theorem independent_lifts (S : Subalgebra k F) (f : S →ₐ[k] A)
    {t : S} (ht : f t = 0) (ht0 : t ≠ 0) {ι : Type*} {x : ι → S}
    (hx : LinearIndependent k (f ∘ x)) :
    LinearIndependent k⟮(t : F)⟯ (fun i => (x i : F)) := by
  apply (LinearIndependent.iff_fractionRing (Algebra.adjoin k {(t : F)}) k⟮(t : F)⟯).mp
  rw [linearIndependent_iff']
  intro s g hg j hj
  have hex (i : ι) : ∃ p : k[X], aeval (t : F) p = (g i : F) := by
    have he : (g i : F) ∈ (aeval (R := k) (t : F)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (g i).property
    exact he
  choose p hp using hex
  have hrel : ∑ i ∈ s, aeval t (p i) * x i = 0 := by
    apply (show Function.Injective S.val from Subtype.val_injective)
    rw [map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hg
    change (S.val (aeval t (p i))) * (x i : F) = _
    rw [← aeval_algHom_apply, Subalgebra.val_apply, hp]
    rfl
  have hzero : p j = 0 := by
    ext n
    exact (coefficient_vanishing f ht ht0 hx s p hrel n j hj).trans (coeff_zero n).symm
  apply Subtype.ext
  rw [← hp, hzero, map_zero]
  rfl


theorem finrank_bound (S : Subalgebra k F) (f : S →ₐ[k] A) (hf : Function.Surjective f)
    {t : S} (ht : f t = 0) (ht0 : t ≠ 0) [FiniteDimensional k⟮(t : F)⟯ F] :
    FiniteDimensional k A ∧ finrank k A ≤ finrank k⟮(t : F)⟯ F := by
  let b := Basis.ofVectorSpace k A
  choose x hx using fun i => hf (b i)
  have hi : LinearIndependent k (f ∘ x) := by
    simp only [Function.comp_def, hx]
    exact b.linearIndependent
  have hl := independent_lifts S f ht ht0 hi
  have := hl.finite
  let := Fintype.ofFinite (Basis.ofVectorSpaceIndex k A)
  exact ⟨b.finiteDimensional_of_finite,
    (finrank_eq_card_basis b).trans_le hl.fintype_card_le_finrank⟩

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
variable (v : GlobalFunctionFieldPlace k F)

include h in
theorem quotient_card (n : ℕ) :
    Nat.card (v.localIntegers ⧸ (maximalIdeal v.localIntegers ^ n : Ideal v.localIntegers)) =
      Nat.card k ^ (v.degree * n) := by
  have := v.localIntegers_dvr h
  rw [← Submodule.cardQuot_apply, cardQuot_pow_of_prime
    (IsDiscreteValuationRing.not_a_field _), Submodule.cardQuot_apply, pow_mul]
  exact congrArg (· ^ n) (v.localResidueField_card h)

include h in
theorem quotient_finite (n : ℕ) :
    Finite (v.localIntegers ⧸ (maximalIdeal v.localIntegers ^ n : Ideal v.localIntegers)) := by
  have : Finite k := h.1
  apply Nat.finite_of_card_ne_zero
  rw [quotient_card h]
  exact pow_ne_zero _ Nat.card_pos.ne'

include h in
theorem quotient_dimension (n : ℕ) :
    finrank k (v.localIntegers ⧸ (maximalIdeal v.localIntegers ^ n : Ideal v.localIntegers)) =
      v.degree * n := by
  have : Finite k := h.1
  have := quotient_finite h v n
  have e := quotient_card h v n
  rw [Module.natCard_eq_pow_finrank (K := k)] at e
  exact Nat.pow_right_injective (Finite.one_lt_card (α := k)) e


theorem mem_power_of_order (n : ℕ) (u : v.localFieldˣ) (a : v.localIntegers)
    (ha : a.val = u.val) (hn : (n : ℤ) ≤ ordAt h v u) :
    a ∈ maximalIdeal v.localIntegers ^ n := by
  induction n generalizing u a with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n ih =>
    let π := uniformizerAt h v
    have hp : ordAt h v π = 1 := ordAt_uniformizerAt h v
    let b : v.localIntegers := ⟨π.val, (ordAt_nonneg_iff h v π).mp (by omega)⟩
    have hb : b ∈ maximalIdeal v.localIntegers := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        Valuation.Integer.not_isUnit_iff_valuation_lt_one]
      exact (ordAt_pos_iff h v π).mp (by omega)
    let z := u / π
    have hz : (n : ℤ) ≤ ordAt h v z := by
      have e := ordAt_mul h v z π
      rw [show z * π = u from div_mul_cancel u π] at e
      omega
    let c : v.localIntegers := ⟨z.val, (ordAt_nonneg_iff h v z).mp (by omega)⟩
    have hc := ih z c rfl hz
    have he : a = c * b := by
      apply Subtype.ext
      exact ha.trans (congrArg Units.val (div_mul_cancel u π).symm)
    rw [he, pow_succ]
    exact Ideal.mul_mem_mul hc hb

variable {ι : Type*} [Fintype ι] (P : ι → GlobalFunctionFieldPlace k F)
variable (n : ι → ℕ)

include h in
theorem local_product_dimension :
    finrank k (∀ i, (P i).localIntegers ⧸
      (maximalIdeal (P i).localIntegers ^ n i : Ideal (P i).localIntegers)) =
      ∑ i, (P i).degree * n i := by
  have hf (i : ι) := quotient_finite h (P i) (n i)
  have hm (i : ι) : Module.Finite k ((P i).localIntegers ⧸
      (maximalIdeal (P i).localIntegers ^ n i : Ideal (P i).localIntegers)) :=
    Module.Finite.of_finite
  rw [finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => quotient_dimension h (P i) (n i)


theorem multiplicity_bound (hp : Function.Injective P)
    (x : Fˣ) (ht : Transcendental k x.val)
    (hn : ∀ i, (n i : ℤ) ≤ divisor h (diagonalUnitsEmbedding h x) (P i)) :
    ∑ i, (P i).degree * n i ≤ finrank k⟮x.val⟯ F := by
  let S := integral P
  let I := fun i => (maximalIdeal (P i).localIntegers ^ n i : Ideal (P i).localIntegers)
  let u := fun i => ideleGroupEquiv k F (diagonalUnitsEmbedding h x) (P i)
  have hx : x.val ∈ S := by
    apply (mem_integral P _).mpr
    intro i
    apply ((P i).mem_localIntegers_iff _).mp
    exact (ordAt_nonneg_iff h (P i) (u i)).mp ((Int.natCast_nonneg _).trans (hn i))
  let t : S := ⟨x.val, hx⟩
  have ht0 : t ≠ 0 := fun e => x.ne_zero (congrArg Subtype.val e)
  have hi (i : ι) : I i ≠ ⊥ := by
    have := (P i).localIntegers_dvr h
    exact pow_ne_zero _ (IsDiscreteValuationRing.not_a_field _)
  have hsur := reduction_surjective P h I hp hi
  have he : reduction P I t = 0 := by
    funext i
    rw [reduction_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_power_of_order h (P i) (n i) (u i) _ rfl (hn i)
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  rw [← local_product_dimension h P n]
  exact (finrank_bound S _ hsur he ht0).2


/-- Every finite collection of zeros counts with its residue degree
and the full order of vanishing, with no separability hypothesis. -/
theorem zero_sum_le (x : Fˣ) (ht : Transcendental k x.val)
    (s : Finset (GlobalFunctionFieldPlace k F))
    (hs : ∀ w ∈ s, 0 ≤ divisor h (diagonalUnitsEmbedding h x) w) :
    ∑ w ∈ s, (w.degree : ℤ) * divisor h (diagonalUnitsEmbedding h x) w ≤
      (finrank k⟮x.val⟯ F : ℤ) := by
  let D := divisor h (diagonalUnitsEmbedding h x)
  let m := fun i : s => (D i.val).toNat
  have e (i : s) : (m i : ℤ) = D i.val := Int.toNat_of_nonneg (hs i.val i.property)
  have hm := multiplicity_bound h (fun i : s => i.val) m Subtype.val_injective x ht
    (fun i => (e i).le)
  have hc := (Nat.cast_le (α := ℤ)).mpr hm
  rw [Nat.cast_sum] at hc
  rw [← Finset.sum_coe_sort]
  refine le_trans (le_of_eq ?_) hc
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul, e]

theorem individual_bound (x : Fˣ) (ht : Transcendental k x.val)
    (hv : 0 ≤ divisor h (diagonalUnitsEmbedding h x) v) :
    (v.degree : ℤ) * divisor h (diagonalUnitsEmbedding h x) v ≤
      (finrank k⟮x.val⟯ F : ℤ) := by
  classical
  have e := zero_sum_le h x ht {v} (by simpa using hv)
  rwa [Finset.sum_singleton] at e

end LB4Liuxiv.FunctionFieldLocalDegreeBound
end
end

-- Adapted from Conjectures.Liuxiv.FunctionFieldUnramifiedCharacter
section
noncomputable section
namespace LB4Liuxiv.FunctionFieldIdeleDegree

open FunctionFieldIdeleDivisor FunctionFieldIdeleTopology
open scoped BigOperators

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

def weight (v : GlobalFunctionFieldPlace k F) : ℤ →+ ℤ where
  toFun n := (v.degree : ℤ) * n
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

def weighted : (GlobalFunctionFieldPlace k F →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom weight

theorem weighted_apply (D : GlobalFunctionFieldPlace k F →₀ ℤ) :
    weighted D = ∑ v ∈ D.support, (v.degree : ℤ) * D v := rfl

theorem weighted_single (v : GlobalFunctionFieldPlace k F) (n : ℤ) :
    weighted (Finsupp.single v n) = (v.degree : ℤ) * n :=
  Finsupp.liftAddHom_apply_single weight v n

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)
variable (x y : (FunctionFieldAdeleRing k F)ˣ)

def degree : ℤ := weighted (divisor h x)

theorem degree_eq_sum :
    degree h x = ∑ v ∈ (divisor h x).support,
      (v.degree : ℤ) * ordAt h v (ideleGroupEquiv k F x v) := rfl

theorem degree_one : degree h 1 = 0 := by rw [degree, divisor_one, map_zero]

theorem degree_mul : degree h (x * y) = degree h x + degree h y := by
  simp only [degree, divisor_mul, map_add]

theorem degree_inv : degree h x⁻¹ = -degree h x := by
  simp only [degree, divisor_inv, map_neg]

end LB4Liuxiv.FunctionFieldIdeleDegree
end
end

-- Adapted from Conjectures.Liuxiv.PrincipalAdeleDiscreteness
section
noncomputable section

namespace LB4Liuxiv.PrincipalAdeleDiscreteness
open FunctionFieldIdeleTopology

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

/-- A nonconstant has a pole. Separate it from the integral closure of k
    by a valuation subring, then use finiteness of k to get a place. -/
theorem exists_pole (h : IsGlobalFunctionField k F) (x : F)
    (hx : x ∉ Set.range (algebraMap k F)) :
    ∃ v : GlobalFunctionFieldPlace k F, x ∉ v.valSubring := by
  have hn : x ∉ (integralClosure k F).toSubring :=
    fun hi => hx (h.2.2.2 x (show IsIntegral k x from hi).isAlgebraic)
  obtain ⟨B, _, hb⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  have hB : B ≠ ⊤ := by
    intro he
    apply hb
    rw [he]
    trivial
  have : Finite k := h.1
  exact ⟨⟨B, hB, by infer_instance⟩, hb⟩

theorem all_integral_iff (h : IsGlobalFunctionField k F) (x : F) :
    (∀ v : GlobalFunctionFieldPlace k F, x ∈ v.valSubring) ↔ x ∈ Set.range (algebraMap k F) := by
  constructor
  · intro hx
    by_contra hn
    obtain ⟨v, hv⟩ := exists_pole h x hn
    exact hv (hx v)
  · rintro ⟨a, rfl⟩ v
    exact v.valSubring.algebraMap_mem_of_isTrivialOn a

theorem principal_integral_iff (h : IsGlobalFunctionField k F) (x : F) :
    diagonalEmbedding h x ∈ Set.range (integralAdelesHom k F) ↔
      x ∈ Set.range (algebraMap k F) :=
  (diagonal_mem_range_iff h x).trans (all_integral_iff h x)

abbrev constantUnits (k F : Type*) [Field k] [Field F] [Algebra k F] : kˣ →* Fˣ :=
  Units.map (algebraMap k F).toMonoidHom

theorem principal_unit_integral_iff (h : IsGlobalFunctionField k F) (x : Fˣ) :
    diagonalUnitsEmbedding h x ∈ integralUnits k F ↔ x ∈ Set.range (constantUnits k F) := by
  rw [mem_integralUnits]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (principal_integral_iff h x.val).mp hx.1
    have h0 : a ≠ 0 := by
      rintro rfl
      exact x.ne_zero (ha.symm.trans (map_zero _))
    exact ⟨Units.mk0 a h0, Units.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(principal_integral_iff h _).mpr ⟨a.val, rfl⟩,
      (principal_integral_iff h _).mpr ⟨a.inv, rfl⟩⟩

def principalAdeles (h : IsGlobalFunctionField k F) : AddSubgroup (FunctionFieldAdeleRing k F) :=
  (diagonalEmbedding h).toAddMonoidHom.range

def principalIdeles (h : IsGlobalFunctionField k F) : Subgroup (FunctionFieldAdeleRing k F)ˣ :=
  (diagonalUnitsEmbedding h).range

theorem integral_principalAdeles (h : IsGlobalFunctionField k F) :
    (principalAdeles h : Set (FunctionFieldAdeleRing k F)) ∩ Set.range (integralAdelesHom k F) =
      Set.range (fun a : k => diagonalEmbedding h (algebraMap k F a)) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨a, rfl⟩ := (principal_integral_iff h y).mp hy
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨algebraMap k F a, rfl⟩, (principal_integral_iff h _).mpr ⟨a, rfl⟩⟩

theorem integral_principalIdeles (h : IsGlobalFunctionField k F) :
    (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ) ∩
      (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) =
        Set.range (fun a : kˣ => diagonalUnitsEmbedding h (constantUnits k F a)) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨a, rfl⟩ := (principal_unit_integral_iff h y).mp hy
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨constantUnits k F a, rfl⟩, (principal_unit_integral_iff h _).mpr ⟨a, rfl⟩⟩

private theorem isolated {X : Type*} [TopologicalSpace X] [T1Space X] {D A : Set X}
    (hA : IsOpen A) (hf : (D ∩ A).Finite) (x : D) (hx : x.val ∈ A) :
    IsOpen ({x} : Set D) := by
  have hU : IsOpen (Subtype.val ⁻¹' A : Set D) := hA.preimage continuous_subtype_val
  apply isOpen_singleton_of_finite_mem_nhds x (hU.mem_nhds hx)
  exact (hf.preimage (Subtype.val_injective.injOn (s := _))).subset
    fun y hy => ⟨y.property, hy⟩

theorem principalAdeles_discrete (h : IsGlobalFunctionField k F) :
    DiscreteTopology (principalAdeles h) := by
  have : Finite k := h.1
  apply discreteTopology_of_isOpen_singleton_zero
  refine isolated (D := ↑(principalAdeles h)) (isOpen_range_integralAdelesHom k F) ?_ 0 ?_
  · rw [integral_principalAdeles]
    exact Set.finite_range _
  · exact ⟨0, map_zero _⟩

theorem principalIdeles_discrete (h : IsGlobalFunctionField k F) :
    DiscreteTopology (principalIdeles h) := by
  have : Finite k := h.1
  apply discreteTopology_of_isOpen_singleton_one
  refine isolated (D := ↑(principalIdeles h)) (integralUnits_open k F) ?_ 1 ?_
  · rw [integral_principalIdeles]
    exact Set.finite_range _
  · exact (integralUnits k F).one_mem

theorem principalAdeles_closed (h : IsGlobalFunctionField k F) :
    IsClosed (principalAdeles h : Set (FunctionFieldAdeleRing k F)) := by
  have := principalAdeles_discrete h
  exact AddSubgroup.isClosed_of_discreteTopology

theorem principalIdeles_closed (h : IsGlobalFunctionField k F) :
    IsClosed (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ) := by
  have := principalIdeles_discrete h
  exact Subgroup.isClosed_of_discreteTopology

theorem finite_principalAdeles_in_compact (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) :
    (C ∩ (principalAdeles h : Set (FunctionFieldAdeleRing k F))).Finite := by
  apply (hC.inter_right (principalAdeles_closed h)).finite
  exact (isDiscrete_iff_discreteTopology.mpr (principalAdeles_discrete h)).mono Set.inter_subset_right

theorem finite_principalIdeles_in_compact (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) :
    (C ∩ (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ)).Finite := by
  apply (hC.inter_right (principalIdeles_closed h)).finite
  exact (isDiscrete_iff_discreteTopology.mpr (principalIdeles_discrete h)).mono Set.inter_subset_right

/-- A compact set contains the diagonal images of only finitely many scalars. -/
theorem finite_diagonal_preimage (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) :
    (diagonalEmbedding h ⁻¹' C).Finite := by
  have hi := (finite_principalAdeles_in_compact h hC).preimage
    (diagonalEmbedding_injective h).injOn
  exact hi.subset fun x hx => ⟨hx, ⟨x, rfl⟩⟩

/-- A compact set of ideles contains only finitely many principal ideles. -/
theorem finite_diagonalUnits_preimage (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) :
    (diagonalUnitsEmbedding h ⁻¹' C).Finite := by
  have hi := (finite_principalIdeles_in_compact h hC).preimage
    (diagonalUnitsEmbedding_injective h).injOn
  exact hi.subset fun x hx => ⟨hx, ⟨x, rfl⟩⟩

/-- Only finitely many translates of a compact set by principal ideles
can meet a second compact set. -/
theorem finite_meeting_translates (h : IsGlobalFunctionField k F)
    {C D : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) (hD : IsCompact D) :
    {x : Fˣ | ∃ y ∈ C, diagonalUnitsEmbedding h x * y ∈ D}.Finite := by
  have hd : IsCompact ((fun z => z.1 * z.2⁻¹) ''
      (D ×ˢ C : Set ((FunctionFieldAdeleRing k F)ˣ × (FunctionFieldAdeleRing k F)ˣ))) :=
    (hD.prod hC).image (continuous_fst.mul continuous_snd.inv)
  apply (finite_diagonalUnits_preimage h hd).subset
  rintro x ⟨y, hy, hx⟩
  exact ⟨(diagonalUnitsEmbedding h x * y, y), ⟨hx, hy⟩, mul_inv_cancel_right _ _⟩

theorem finite_meeting_add_translates (h : IsGlobalFunctionField k F)
    {C D : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) (hD : IsCompact D) :
    {x : F | ∃ y ∈ C, diagonalEmbedding h x + y ∈ D}.Finite := by
  have hd : IsCompact ((fun z => z.1 - z.2) ''
      (D ×ˢ C : Set (FunctionFieldAdeleRing k F × FunctionFieldAdeleRing k F))) :=
    (hD.prod hC).image (continuous_fst.sub continuous_snd)
  apply (finite_diagonal_preimage h hd).subset
  rintro x ⟨y, hy, hx⟩
  exact ⟨(diagonalEmbedding h x + y, y), ⟨hx, hy⟩, add_sub_cancel_right _ _⟩

variable (h : IsGlobalFunctionField k F) (a b : (FunctionFieldAdeleRing k F)ˣ)

/-- Rational functions satisfying a simultaneous adelic bound. When
a represents D, the condition is div(x) + D ≥ 0 for nonzero x. -/
def boundedSpace : Submodule k F := by
  refine Submodule.ofLinearComb
    {x | a.val * diagonalEmbedding h x ∈ Set.range (integralAdelesHom k F)} ?_ ?_
  · refine ⟨0, 0, ?_⟩
    rw [map_zero, map_zero, mul_zero]
  · rintro x ⟨u, hu⟩ y ⟨w, hw⟩ c d
    obtain ⟨r, hr⟩ := (principal_integral_iff h _).2 ⟨c, rfl⟩
    obtain ⟨s, hs⟩ := (principal_integral_iff h _).2 ⟨d, rfl⟩
    refine ⟨r * u + s * w, ?_⟩
    rw [RingHom.map_add, RingHom.map_mul, RingHom.map_mul, hr, hu, hs, hw,
      Algebra.smul_def, Algebra.smul_def, RingHom.map_add, RingHom.map_mul,
      RingHom.map_mul, mul_add, mul_left_comm a.val,
      mul_left_comm a.val (diagonalEmbedding h (algebraMap k F d))]

theorem mem_boundedSpace (x : F) :
    x ∈ boundedSpace h a ↔ ∀ v : GlobalFunctionFieldPlace k F,
      a.val v * algebraMap F v.localField x ∈ v.localIntegers :=
  mem_range_integralAdelesHom k F _

theorem boundedSpace_finite : (boundedSpace h a : Set F).Finite := by
  have hc := (isCompact_range_integralAdelesHom h).image
    (continuous_const.mul continuous_id : Continuous fun z => a.inv * z)
  apply (finite_diagonal_preimage h hc).subset
  intro x hx
  refine ⟨a.val * diagonalEmbedding h x, hx, ?_⟩
  change a.inv * (a.val * diagonalEmbedding h x) = _
  rw [← mul_assoc, a.inv_val, one_mul]

theorem boundedSpace_finiteDimensional : FiniteDimensional k (boundedSpace h a) := by
  have : Finite (boundedSpace h a) := (boundedSpace_finite h a).to_subtype
  exact Module.Finite.of_finite

theorem boundedSpace_one :
    boundedSpace h 1 = Submodule.span k {(1 : F)} := by
  ext x
  change (1 : FunctionFieldAdeleRing k F) * diagonalEmbedding h x ∈
    Set.range (integralAdelesHom k F) ↔ _
  rw [one_mul, principal_integral_iff, Submodule.mem_span_singleton]
  simp only [Algebra.smul_def, mul_one, Set.mem_range]

theorem boundedSpace_one_finrank : Module.finrank k (boundedSpace h 1) = 1 := by
  rw [boundedSpace_one, finrank_span_singleton one_ne_zero]

/-- Comparison works for arbitrary ideles, without a chosen splitting of orders. -/
theorem boundedSpace_mono (hab : (b / a).val ∈ Set.range (integralAdelesHom k F)) :
    boundedSpace h a ≤ boundedSpace h b := by
  rintro x ⟨u, hu⟩
  obtain ⟨v, hv⟩ := hab
  refine ⟨v * u, ?_⟩
  rw [map_mul, hv, hu, ← mul_assoc, ← Units.val_mul, div_mul_cancel]

theorem boundedSpace_eq_of_unit (hab : b / a ∈ integralUnits k F) :
    boundedSpace h a = boundedSpace h b := by
  have hp := (mem_integralUnits k F _).1 hab
  exact le_antisymm (boundedSpace_mono h a b hp.1)
    (boundedSpace_mono h b a (by rw [← inv_div]; exact hp.2))

theorem mem_principal_translate (c : Fˣ) (x : F) :
    x ∈ boundedSpace h (a * diagonalUnitsEmbedding h c) ↔
      c.val * x ∈ boundedSpace h a := by
  rw [mem_boundedSpace, mem_boundedSpace]
  apply forall_congr'
  intro v
  change (a.val v * algebraMap F v.localField c.val) * _ ∈ _ ↔ _
  rw [mul_assoc, map_mul]

/-- Translation by a principal idele does not change the dimension. -/
def translateEquiv (c : Fˣ) :
    boundedSpace h (a * diagonalUnitsEmbedding h c) ≃ₗ[k] boundedSpace h a where
  toFun x := ⟨c.val * x.val, (mem_principal_translate h a c _).1 x.property⟩
  invFun y := ⟨c.inv * y.val, (mem_principal_translate h a c _).2 (by
    rw [← mul_assoc, c.val_inv, one_mul]; exact y.property)⟩
  left_inv x := Subtype.ext (by change c.inv * (c.val * x.val) = _; rw [← mul_assoc, c.inv_val, one_mul])
  right_inv y := Subtype.ext (by change c.val * (c.inv * y.val) = _; rw [← mul_assoc, c.val_inv, one_mul])
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' r x := Subtype.ext (mul_smul_comm _ _ _)

theorem finrank_principal_translate (c : Fˣ) :
    Module.finrank k (boundedSpace h (a * diagonalUnitsEmbedding h c)) =
      Module.finrank k (boundedSpace h a) :=
  (translateEquiv h a c).finrank_eq

theorem finrank_principal (c : Fˣ) :
    Module.finrank k (boundedSpace h (diagonalUnitsEmbedding h c)) = 1 := by
  have e := finrank_principal_translate h 1 c
  rw [one_mul] at e
  exact e.trans (boundedSpace_one_finrank h)

end LB4Liuxiv.PrincipalAdeleDiscreteness
end
end

-- Adapted from Conjectures.Liuxiv.FunctionFieldRiemannRochBounds
section
noncomputable section
namespace LB4Liuxiv.FunctionFieldRiemannRochBounds

open FunctionFieldIdeleDivisor FunctionFieldIdeleDegree
open PrincipalAdeleDiscreteness FunctionFieldIdeleTopology

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)
variable (D E : GlobalFunctionFieldPlace k F →₀ ℤ)
variable (v : GlobalFunctionFieldPlace k F)

/-- Rational sections, with zero included. -/
def space : Submodule k F := boundedSpace h (lift h D)

def ell : ℕ := Module.finrank k (space h D)

theorem space_finite : (space h D : Set F).Finite :=
  boundedSpace_finite h _

theorem space_finiteDimensional : FiniteDimensional k (space h D) :=
  boundedSpace_finiteDimensional h _

theorem space_divisor (a : (FunctionFieldAdeleRing k F)ˣ) :
    space h (divisor h a) = boundedSpace h a :=
  boundedSpace_eq_of_unit h _ _ (quotient_lift h a)

theorem space_zero : space h 0 = Submodule.span k {(1 : F)} := by
  rw [← divisor_one h, space_divisor, boundedSpace_one]

theorem ell_zero : ell h 0 = 1 := by
  rw [ell, ← divisor_one h, space_divisor, boundedSpace_one_finrank]

theorem ell_principal_translate (x : Fˣ) :
    ell h (D + divisor h (diagonalUnitsEmbedding h x)) = ell h D := by
  have e : divisor h (lift h D * diagonalUnitsEmbedding h x) =
      D + divisor h (diagonalUnitsEmbedding h x) := by
    rw [divisor_mul, divisor_lift]
  rw [ell, ← e, space_divisor, finrank_principal_translate]
  rfl

theorem ell_principal (x : Fˣ) :
    ell h (divisor h (diagonalUnitsEmbedding h x)) = 1 := by
  rw [ell, space_divisor, finrank_principal]

theorem mem_space_unit (x : Fˣ) :
    x.val ∈ space h D ↔
      ∀ w, 0 ≤ D w + divisor h (diagonalUnitsEmbedding h x) w := by
  rw [space, mem_boundedSpace]
  apply forall_congr'
  intro w
  have e := ordAt_nonneg_iff h w
    (ideleGroupEquiv k F (lift h D * diagonalUnitsEmbedding h x) w)
  rw [← divisor_apply, divisor_mul, Finsupp.add_apply, divisor_lift] at e
  exact e.symm

theorem space_mono (he : D ≤ E) : space h D ≤ space h E := by
  intro x hx
  by_cases hz : x = 0
  · exact hz.symm ▸ (space h E).zero_mem
  let u := Units.mk0 x hz
  have hu := (mem_space_unit h D u).mp hx
  exact (mem_space_unit h E u).mpr (fun w => (hu w).trans (add_le_add (he w) le_rfl))

theorem ell_mono (he : D ≤ E) : ell h D ≤ ell h E := by
  have := space_finiteDimensional h E
  exact Submodule.finrank_mono (space_mono h D E he)

/-- Local coefficient after multiplying by a lift of D. -/
def localEntry : space h D →ₗ[k] v.localIntegers where
  toFun x := ⟨(lift h D).val v * algebraMap F v.localField x.val,
    (mem_boundedSpace h (lift h D) x.val).mp x.property v⟩
  map_add' x y := by
    apply Subtype.ext
    change (lift h D).val v * algebraMap F v.localField (x.val + y.val) =
      (lift h D).val v * algebraMap F v.localField x.val +
        (lift h D).val v * algebraMap F v.localField y.val
    rw [RingHom.map_add, mul_add]
  map_smul' c x := by
    apply Subtype.ext
    change (lift h D).val v * algebraMap F v.localField (c • x.val) =
      algebraMap F v.localField (algebraMap k F c) *
        ((lift h D).val v * algebraMap F v.localField x.val)
    rw [Algebra.smul_def, RingHom.map_mul, mul_left_comm]

/-- The leading coefficient, valued in the actual local residue field. -/
def evaluation : space h D →ₗ[k] v.localResidueField :=
  (IsScalarTower.toAlgHom k v.localIntegers v.localResidueField).toLinearMap.comp
    (localEntry h D v)

theorem evaluation_apply (x : space h D) :
    evaluation h D v x = IsLocalRing.residue v.localIntegers (localEntry h D v x) :=
  rfl

theorem mem_space_sub_single (x : Fˣ) (hx : x.val ∈ space h D) :
    x.val ∈ space h (D - Finsupp.single v 1) ↔
      0 < D v + divisor h (diagonalUnitsEmbedding h x) v := by
  classical
  rw [mem_space_unit]
  constructor
  · intro H
    have hp := H v
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at hp
    omega
  · intro hp w
    rw [Finsupp.sub_apply]
    by_cases hw : v = w
    · subst w
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm hw), sub_zero]
      exact (mem_space_unit h D x).mp hx w

theorem evaluation_eq_zero_iff (x : space h D) :
    evaluation h D v x = 0 ↔ x.val ∈ space h (D - Finsupp.single v 1) := by
  by_cases hz : x.val = 0
  · have h0 : x = 0 := Subtype.ext hz
    subst x
    exact iff_of_true (map_zero _) (space h _).zero_mem
  let y := Units.mk0 x.val hz
  have e := ordAt_pos_iff h v
    (ideleGroupEquiv k F (lift h D * diagonalUnitsEmbedding h y) v)
  rw [← divisor_apply, divisor_mul, Finsupp.add_apply, divisor_lift] at e
  have eq := mem_space_sub_single h D v y x.property
  rw [evaluation_apply, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  exact e.symm.trans eq.symm

theorem space_sub_single_le : space h (D - Finsupp.single v 1) ≤ space h D := by
  apply space_mono
  apply sub_le_self
  exact Finsupp.single_nonneg.mpr zero_le_one

def kernelEquiv :
    LinearMap.ker (evaluation h D v) ≃ₗ[k] space h (D - Finsupp.single v 1) where
  toFun x := ⟨x.val.val, (evaluation_eq_zero_iff h D v x.val).mp x.property⟩
  invFun y :=
    ⟨⟨y.val, space_sub_single_le h D v y.property⟩,
      (evaluation_eq_zero_iff h D v _).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact dimension jump, valid also when the residue image is proper. -/
theorem ell_sub_single_eq :
    ell h D = ell h (D - Finsupp.single v 1) +
      Module.finrank k (LinearMap.range (evaluation h D v)) := by
  have := space_finiteDimensional h D
  have eq := (evaluation h D v).finrank_range_add_finrank_ker
  rw [(kernelEquiv h D v).finrank_eq, add_comm] at eq
  exact eq.symm

theorem ell_sub_single_le :
    ell h D ≤ ell h (D - Finsupp.single v 1) + v.degree := by
  have : Finite v.localResidueField := v.localResidueField_finite h
  have : FiniteDimensional k v.localResidueField := Module.Finite.of_finite
  rw [ell_sub_single_eq h D v, ← v.localResidueField_finrank]
  exact Nat.add_le_add_left (Submodule.finrank_le _) _

theorem ell_add_single_le :
    ell h (D + Finsupp.single v 1) ≤ ell h D + v.degree := by
  have e := ell_sub_single_le h (D + Finsupp.single v 1) v
  rw [add_sub_cancel_right] at e
  exact e

theorem ell_add_single_nat (n : ℕ) :
    (ell h (D + Finsupp.single v (n : ℤ)) : ℤ) ≤
      ell h D + (v.degree : ℤ) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Finsupp.single_add, ← add_assoc, mul_add, mul_one]
    have hle := ell_add_single_le h (D + Finsupp.single v (n : ℤ)) v
    omega

/-- Removing the support one point at a time costs at most the
residue degree per unit of multiplicity. -/
theorem ell_add_effective_le (hE : 0 ≤ E) :
    (ell h (D + E) : ℤ) ≤ ell h D + weighted E := by
  classical
  induction E using Finsupp.induction₂ with
  | zero => simp
  | add_single w b E hw _ ih =>
    have h0 : E w = 0 := Finsupp.notMem_support_iff.mp hw
    have hb : 0 ≤ b := by
      have hp := hE w
      rwa [Finsupp.add_apply, Finsupp.single_eq_same, h0, Finsupp.zero_apply, zero_add] at hp
    have hE' : 0 ≤ E := by
      intro u
      by_cases he : u = w
      · subst u
        rw [Finsupp.zero_apply, h0]
      · have hp := hE u
        rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne he, add_zero] at hp
    have hl := ell_add_single_nat h (D + E) w b.toNat
    rw [Int.toNat_of_nonneg hb] at hl
    rw [← add_assoc, map_add, weighted_single]
    have hi := ih hE'
    omega

theorem ell_effective_le (hD : 0 ≤ D) :
    (ell h D : ℤ) ≤ 1 + weighted D := by
  simpa only [zero_add, ell_zero, Nat.cast_one] using ell_add_effective_le h 0 D hD

theorem ell_le_of_le (hDE : D ≤ E) :
    (ell h E : ℤ) ≤ ell h D + (weighted E - weighted D) := by
  have e := ell_add_effective_le h D (E - D) (sub_nonneg.mpr hDE)
  rwa [add_comm D, sub_add_cancel, map_sub] at e

/-- The constant functions belong to the bounded space exactly for effective divisors. -/
theorem one_mem_space_iff : (1 : F) ∈ space h D ↔ 0 ≤ D := by
  have hh := mem_space_unit h D 1
  rw [map_one, divisor_one] at hh
  change (1 : F) ∈ space h D ↔ ∀ w, 0 ≤ D w
  simpa only [Units.val_one, Finsupp.zero_apply, add_zero] using hh

theorem ell_effective_pos (hD : 0 ≤ D) : 0 < ell h D := by
  have e := ell_mono h 0 D hD
  rw [ell_zero] at e
  exact e

theorem ell_principal_upper (x : Fˣ)
    (hx : 0 ≤ D + divisor h (diagonalUnitsEmbedding h x)) :
    (ell h D : ℤ) ≤ 1 + weighted D + degree h (diagonalUnitsEmbedding h x) := by
  have e := ell_effective_le h _ hx
  rw [ell_principal_translate, map_add, ← add_assoc] at e
  exact e


/-- Equality in the one-place bound is equivalent to prescribing an arbitrary
residue while keeping all the other bounds. -/
theorem ell_sub_single_max_iff :
    ell h D = ell h (D - Finsupp.single v 1) + v.degree ↔
      Function.Surjective (evaluation h D v) := by
  have : Finite v.localResidueField := v.localResidueField_finite h
  have : FiniteDimensional k v.localResidueField := Module.Finite.of_finite
  rw [ell_sub_single_eq h D v, Nat.add_right_inj, ← v.localResidueField_finrank,
    ← LinearMap.range_eq_top]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun e => by rw [e, finrank_top]⟩

theorem space_eq_bot_of_neg (hD : D < 0) : space h D = ⊥ := by
  apply bot_unique
  intro x hx
  have h0 := space_mono h D 0 hD.le hx
  rw [space_zero, Submodule.mem_span_singleton] at h0
  obtain ⟨c, rfl⟩ := h0
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact (⊥ : Submodule k F).zero_mem
  · have hm := (space h D).smul_mem c⁻¹ hx
    rw [inv_smul_smul₀ hc] at hm
    exact False.elim (hD.not_ge ((one_mem_space_iff h D).mp hm))

theorem ell_eq_zero_of_neg (hD : D < 0) : ell h D = 0 := by
  rw [ell, space_eq_bot_of_neg h D hD, finrank_bot]

theorem ell_neg_single :
    ell h (-Finsupp.single v 1) = 0 := by
  apply ell_eq_zero_of_neg
  apply neg_lt_zero.mpr
  refine lt_of_le_of_ne (Finsupp.single_nonneg.mpr zero_le_one) ?_
  intro e
  have he := DFunLike.congr_fun e v
  rw [Finsupp.zero_apply, Finsupp.single_eq_same] at he
  exact zero_ne_one he

theorem evaluation_zero_surjective_iff :
    Function.Surjective (evaluation h 0 v) ↔ v.degree = 1 := by
  rw [← ell_sub_single_max_iff, ell_zero, zero_sub, ell_neg_single, zero_add, eq_comm]

/-- The contribution of an effective divisor not accounted for by the
dimension jump from L(0). This expression also makes sense for arbitrary D. -/
def defect : ℤ := 1 + weighted D - (ell h D : ℤ)

theorem defect_zero : defect h 0 = 0 := by
  simp [defect, ell_zero]

theorem defect_mono (hDE : D ≤ E) : defect h D ≤ defect h E := by
  have e := ell_le_of_le h D E hDE
  unfold defect
  omega

theorem defect_principal_translate (c : Fˣ) :
    defect h (D + divisor h (diagonalUnitsEmbedding h c)) =
      defect h D + degree h (diagonalUnitsEmbedding h c) := by
  rw [defect, defect, ell_principal_translate, map_add, degree]
  omega

end LB4Liuxiv.FunctionFieldRiemannRochBounds
end
end

-- Adapted from Conjectures.Liuxiv.FunctionFieldPrincipalDegree
section
noncomputable section
namespace LB4Liuxiv.FunctionFieldPrincipalDegree

open IntermediateField Module
open FunctionFieldIdeleDivisor FunctionFieldIdeleDegree FunctionFieldIdeleTopology
open FunctionFieldRiemannRochBounds FunctionFieldLocalDegreeBound

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)

/- The rational function algebra is kept as a binder to match the public
signature. The argument itself only uses the field tower through k(x). -/
omit [Algebra (RatFunc k) F] in
theorem powers_independent [Algebra (RatFunc k) F] (x : Fˣ) (ht : Transcendental k x.val)
    {ι : Type*} (b : ι → F) (hb : LinearIndependent k⟮x.val⟯ b) (m : ℕ) :
    LinearIndependent k (fun p : Fin m × ι => x.val ^ p.1.val * b p.2) := by
  let t : k⟮x.val⟯ := ⟨x.val, mem_adjoin_simple_self _ _⟩
  have ht' : LinearIndependent k (fun i : Fin m => t ^ i.val) := by
    apply LinearIndependent.of_comp k⟮x.val⟯.val.toLinearMap
    let e := (Polynomial.aeval (R := k) x.val).toLinearMap
    have hinj : Function.Injective e := transcendental_iff_injective.mp ht
    have hli := ((Polynomial.basisMonomials k).linearIndependent.map' e
      (LinearMap.ker_eq_bot.mpr hinj)).comp (fun i : Fin m => i.val) Fin.val_injective
    convert hli using 1
    funext i
    change ((t ^ i.val : k⟮x.val⟯) : F) =
      Polynomial.aeval x.val (Polynomial.monomial i.val (1 : k))
    rw [IntermediateField.coe_pow, ← Polynomial.X_pow_eq_monomial, map_pow, Polynomial.aeval_X]
  exact linearIndependent_smul ht' hb

private theorem principal_pow (x : Fˣ) (m : ℕ) :
    divisor h (diagonalUnitsEmbedding h (x ^ m)) =
      m • divisor h (diagonalUnitsEmbedding h x) := by
  induction m with
  | zero => rw [pow_zero, map_one, divisor_one, zero_smul]
  | succ m ih => rw [pow_succ, map_mul, divisor_mul, ih, succ_nsmul]

/-- A single effective divisor bounds all basis vectors. Each new power of
the parameter adds a further independent block of sections. -/
theorem pole_growth (x : Fˣ) (ht : Transcendental k x.val) :
    ∃ D : GlobalFunctionFieldPlace k F →₀ ℤ, 0 ≤ D ∧ ∀ m : ℕ,
      m * finrank k⟮x.val⟯ F ≤
        ell h (D + m • (-divisor h (diagonalUnitsEmbedding h x) ⊔ 0)) := by
  classical
  have : FunctionField k F := h.2.2.1
  have : IsScalarTower k (RatFunc k) F := h.2.1
  have := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  let N := finrank k⟮x.val⟯ F
  let b := finBasis k⟮x.val⟯ F
  let u : Fin N → Fˣ := fun i => Units.mk0 (b i) (b.ne_zero i)
  let A (i : Fin N) := -divisor h (diagonalUnitsEmbedding h (u i)) ⊔ 0
  let D := ∑ i, A i
  have ha (i : Fin N) : 0 ≤ A i := le_sup_right
  refine ⟨D, Finset.sum_nonneg (fun i _ => ha i), ?_⟩
  intro m
  let P := -divisor h (diagonalUnitsEmbedding h x) ⊔ 0
  let L := space h (D + m • P)
  have hm (p : Fin m × Fin N) : x.val ^ p.1.val * b p.2 ∈ L := by
    apply (mem_space_unit h _ (x ^ p.1.val * u p.2)).mpr
    intro v
    have hd : -divisor h (diagonalUnitsEmbedding h (u p.2)) ≤ D :=
      le_sup_left.trans (Finset.single_le_sum (f := A) (fun i _ => ha i) (Finset.mem_univ _))
    have h1 := hd v
    have h2 := (show -divisor h (diagonalUnitsEmbedding h x) ≤ P from le_sup_left) v
    have h3 := (show 0 ≤ P from le_sup_right) v
    have h4 : (p.1.val : ℤ) ≤ m := by exact_mod_cast p.1.isLt.le
    rw [map_mul, divisor_mul, principal_pow]
    simp only [Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.add_apply, Finsupp.smul_apply,
      nsmul_eq_mul] at h1 h2 h3 ⊢
    have h5 := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg p.1.val)
    have h6 := mul_le_mul_of_nonneg_right h4 h3
    linarith
  have hl : LinearIndependent k
      (fun p : Fin m × Fin N => (⟨x.val ^ p.1.val * b p.2, hm p⟩ : L)) :=
    LinearIndependent.of_comp L.subtype (powers_independent x ht b b.linearIndependent m)
  have : FiniteDimensional k L := space_finiteDimensional h _
  change m * N ≤ finrank k L
  simpa only [Fintype.card_prod, Fintype.card_fin] using hl.fintype_card_le_finrank

/-- Comparing the slopes needs only the finite test m = ℓ(D) + 1. -/
theorem pole_lower_bound (x : Fˣ) (ht : Transcendental k x.val) :
    (finrank k⟮x.val⟯ F : ℤ) ≤ weighted (-divisor h (diagonalUnitsEmbedding h x) ⊔ 0) := by
  obtain ⟨D, _, hg⟩ := pole_growth h x ht
  let m := ell h D + 1
  let P := -divisor h (diagonalUnitsEmbedding h x) ⊔ 0
  have hu := ell_add_effective_le h D (m • P)
    (smul_nonneg (Nat.zero_le _) (show 0 ≤ P from le_sup_right))
  rw [map_nsmul, nsmul_eq_mul] at hu
  have hl := (Nat.cast_le (α := ℤ)).mpr (hg m)
  rw [Nat.cast_mul] at hl
  have hle : (m : ℤ) * finrank k⟮x.val⟯ F ≤ (ell h D : ℤ) + m * weighted P :=
    hl.trans hu
  change (finrank k⟮x.val⟯ F : ℤ) ≤ weighted P
  by_contra! hs
  have hh := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hs) (Int.natCast_nonneg m)
  have hm : (m : ℤ) = (ell h D : ℤ) + 1 := by simp [m]
  linarith

/-- Use the support of the positive part, so every zero is counted. -/
theorem zero_upper_bound (x : Fˣ) (ht : Transcendental k x.val) :
    weighted (divisor h (diagonalUnitsEmbedding h x) ⊔ 0) ≤ (finrank k⟮x.val⟯ F : ℤ) := by
  let D := divisor h (diagonalUnitsEmbedding h x)
  have hpos (v) (hv : v ∈ (D ⊔ 0).support) : 0 ≤ D v := by
    have hh := Finsupp.mem_support_iff.mp hv
    rw [Finsupp.sup_apply, Finsupp.zero_apply] at hh
    exact le_of_not_ge fun he => hh (sup_eq_right.mpr he)
  rw [weighted_apply]
  refine le_trans (le_of_eq ?_) (zero_sum_le h x ht (D ⊔ 0).support hpos)
  refine Finset.sum_congr rfl fun v hv => ?_
  change (v.degree : ℤ) * (D ⊔ 0) v = (v.degree : ℤ) * D v
  rw [Finsupp.sup_apply, Finsupp.zero_apply, sup_eq_left.mpr (hpos v hv)]

private theorem degree_split (x : Fˣ) :
    degree h (diagonalUnitsEmbedding h x) =
      weighted (divisor h (diagonalUnitsEmbedding h x) ⊔ 0) -
      weighted (-divisor h (diagonalUnitsEmbedding h x) ⊔ 0) := by
  rw [degree, ← map_sub]
  congr 1
  ext v
  simp only [Finsupp.sub_apply, Finsupp.sup_apply, Finsupp.neg_apply,
    Finsupp.zero_apply]
  omega

private theorem degree_nonpos (x : Fˣ) :
    degree h (diagonalUnitsEmbedding h x) ≤ 0 := by
  by_cases ht : IsAlgebraic k x.val
  · obtain ⟨a, ha⟩ := h.2.2.2 x.val ht
    have ha0 : a ≠ 0 := by
      intro hz
      rw [hz, map_zero] at ha
      exact x.ne_zero ha.symm
    have : Finite k := h.1
    let f : kˣ →* Fˣ := Units.map (algebraMap k F).toMonoidHom
    have hx : f (Units.mk0 a ha0) = x := Units.ext ha
    let N := Nat.card kˣ
    have hn : 0 < N := Nat.card_pos
    have hpow : x ^ N = 1 := by
      rw [← hx, ← map_pow, pow_card_eq_one', map_one]
    have he := congrArg weighted (principal_pow h x N)
    rw [hpow, map_one, divisor_one, map_zero, map_nsmul, nsmul_eq_mul] at he
    exact ((mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hn.ne')).le
  · rw [degree_split]
    exact sub_nonpos.mpr ((zero_upper_bound h x ht).trans (pole_lower_bound h x ht))

/-- The product formula, including all places and without a separability hypothesis. -/
theorem degree_principal (x : Fˣ) :
    degree h (diagonalUnitsEmbedding h x) = 0 := by
  have hn := degree_nonpos h x⁻¹
  rw [map_inv, degree_inv] at hn
  exact le_antisymm (degree_nonpos h x) (neg_nonpos.mp hn)

end LB4Liuxiv.FunctionFieldPrincipalDegree
end
end
