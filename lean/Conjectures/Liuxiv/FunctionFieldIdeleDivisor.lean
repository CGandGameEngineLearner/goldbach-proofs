import Conjectures.Liuxiv.FunctionFieldIdeleTopology

/-!
# Normalized orders and the divisor group of ideles

Liu, 2612.0205v2, Set-up 2.1(1),(7), pp. 7 and 9.
All closed places contribute, including those over infinity.
-/

noncomputable section
namespace Liuxiv.DiscreteValuationOrder
open Valuation.IsRankOneDiscrete

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

variable (v : Valuation K Γ) [v.IsRankOneDiscrete]

theorem exists_order (x : Kˣ) : ∃ n : ℤ, (generator v : Γ) ^ n = v x.val := by
  have h : v x.val ∈ Units.val '' Subgroup.zpowers (generator v) := by
    rw [generator_zpowers_eq_range]
    exact ⟨⟨x.val, rfl⟩, show v x.val ≠ 0 from ((map_ne_zero v).mpr x.ne_zero)⟩
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  exact ⟨n, (Units.val_zpow_eq_zpow_val _ _).symm.trans he⟩

def ord (v : Valuation K Γ) [v.IsRankOneDiscrete] (x : Kˣ) : ℤ :=
  (exists_order v x).choose

theorem pow_ord (x : Kˣ) : (generator v : Γ) ^ ord v x = v x.val :=
  (exists_order v x).choose_spec

theorem pow_strictAnti : StrictAnti (fun n : ℤ => (generator v : Γ) ^ n) :=
  zpow_right_strictAnti₀ (pos_of_ne_zero (generator_ne_zero v)) (generator_lt_one v)

theorem ord_eq_iff (x : Kˣ) (n : ℤ) :
    ord v x = n ↔ v x.val = (generator v : Γ) ^ n := by
  rw [← pow_ord, (pow_strictAnti v).injective.eq_iff]

theorem ord_one : ord v 1 = 0 := by
  rw [ord_eq_iff, zpow_zero, Units.val_one, map_one]

theorem ord_mul (x y : Kˣ) : ord v (x * y) = ord v x + ord v y := by
  rw [ord_eq_iff, zpow_add₀ (generator_ne_zero v), pow_ord, pow_ord, Units.val_mul, map_mul]

theorem ord_inv (x : Kˣ) : ord v x⁻¹ = -ord v x := by
  have he := ord_mul v x⁻¹ x
  rw [inv_mul_cancel, ord_one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

def ordHom (v : Valuation K Γ) [v.IsRankOneDiscrete] : Kˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (ord v x)
  map_one' := by rw [ord_one]; rfl
  map_mul' x y := by rw [ord_mul]; rfl

theorem ord_zpow (x : Kˣ) (n : ℤ) : ord v (x ^ n) = n * ord v x := by
  have h := congrArg Multiplicative.toAdd (map_zpow (ordHom v) x n)
  change ord v (x ^ n) = n • ord v x at h
  rwa [zsmul_eq_mul] at h

theorem ord_nonneg_iff (x : Kˣ) : 0 ≤ ord v x ↔ v x.val ≤ 1 := by
  rw [← (pow_strictAnti v).le_iff_ge, zpow_zero, pow_ord]

theorem ord_pos_iff (x : Kˣ) : 0 < ord v x ↔ v x.val < 1 := by
  rw [← (pow_strictAnti v).lt_iff_gt, zpow_zero, pow_ord]

theorem ord_eq_zero_iff (x : Kˣ) : ord v x = 0 ↔ v x.val = 1 := by
  rw [ord_eq_iff, zpow_zero]

theorem ord_eq_one_iff (x : Kˣ) : ord v x = 1 ↔ v.IsUniformizer x.val := by
  rw [ord_eq_iff, zpow_one, Valuation.IsUniformizer.iff]

theorem exists_order_one : ∃ π : Kˣ, ord v π = 1 := by
  obtain ⟨x, hx⟩ := generator_mem_range K v
  have hn : x ≠ 0 := by
    intro he
    rw [he, map_zero] at hx
    exact generator_ne_zero v hx.symm
  exact ⟨Units.mk0 x hn, (ord_eq_one_iff v _).mpr (Valuation.IsUniformizer.iff.mpr hx)⟩

theorem ord_surjective : Function.Surjective (ord v) := by
  obtain ⟨π, hπ⟩ := exists_order_one v
  exact fun n => ⟨π ^ n, by rw [ord_zpow, hπ, mul_one]⟩

theorem ord_eq_zero_iff_mem_units (x : Kˣ) :
    ord v x = 0 ↔ x ∈ v.valuationSubring.toSubmonoid.units := by
  change _ ↔ v x.val ≤ 1 ∧ v (x⁻¹).val ≤ 1
  rw [← ord_nonneg_iff, ← ord_nonneg_iff, ord_inv]
  omega

theorem decomposition_iff (π x : Kˣ) (hπ : v.IsUniformizer π.val) (n : ℤ) :
    ord v x = n ↔ x / π ^ n ∈ v.valuationSubring.toSubmonoid.units := by
  rw [← ord_eq_zero_iff_mem_units, div_eq_mul_inv, ord_mul, ord_inv, ord_zpow,
    (ord_eq_one_iff v π).mpr hπ, mul_one, ← sub_eq_add_neg, sub_eq_zero]

theorem ordHom_ker : (ordHom v).ker = v.valuationSubring.toSubmonoid.units := by
  ext x
  exact ord_eq_zero_iff_mem_units v x
end Liuxiv.DiscreteValuationOrder
end

noncomputable section
namespace Liuxiv.FunctionFieldIdeleDivisor
open Filter Topology FunctionFieldIdeleTopology DiscreteValuationOrder
open scoped RestrictedProduct

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

variable (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
abbrev valuationAt := (Valued.v : Valuation v.localField v.valSubring.ValueGroup)

def ordAt (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) (u : v.localFieldˣ) : ℤ := by
  have := v.localValuation_discrete h
  exact ord (valuationAt v) u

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
  apply ((Filter.eventually_cofinite.mp (ideleGroupEquiv k F x).2)).subset
  exact fun w hw hm => hw ((ordAt_eq_zero_iff h w _).mpr hm)

def divisor (h : IsGlobalFunctionField k F) (x : (FunctionFieldAdeleRing k F)ˣ) : GlobalFunctionFieldPlace k F →₀ ℤ :=
  Finsupp.ofSupportFinite _ (finite_ord_support h x)

theorem divisor_apply : divisor h x v = ordAt h v (ideleGroupEquiv k F x v) := rfl

theorem divisor_one : divisor h 1 = 0 := by
  ext w
  rw [divisor_apply, map_one]
  exact ordAt_one h w

theorem divisor_mul : divisor h (x * y) = divisor h x + divisor h y := by
  ext w
  rw [divisor_apply, map_mul, Finsupp.add_apply, divisor_apply, divisor_apply]
  exact ordAt_mul h w _ _

theorem divisor_inv : divisor h x⁻¹ = -divisor h x := by
  have he := divisor_mul h x⁻¹ x
  rw [inv_mul_cancel, divisor_one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

def divisorHom (h : IsGlobalFunctionField k F) : (FunctionFieldAdeleRing k F)ˣ →* Multiplicative (GlobalFunctionFieldPlace k F →₀ ℤ) where
  toFun x := Multiplicative.ofAdd (divisor h x)
  map_one' := by rw [divisor_one]; rfl
  map_mul' x y := by rw [divisor_mul]; rfl

theorem divisor_eq_zero_iff : divisor h x = 0 ↔ x ∈ integralUnits k F := by
  change _ ↔ ideleGroupEquiv k F x ∈ RestrictedProductLevelSplit.fullLevel localUnits
  rw [RestrictedProductLevelSplit.mem_fullLevel, Finsupp.ext_iff]
  exact forall_congr' fun w => ordAt_eq_zero_iff h w _

theorem divisorHom_ker : (divisorHom h).ker = integralUnits k F := by
  ext x
  exact divisor_eq_zero_iff h x

theorem divisor_locallyConstant :
    IsLocallyConstant (divisor h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have ho := (integralUnits_open k F).preimage
    (show Continuous (fun y : (FunctionFieldAdeleRing k F)ˣ => y / z) by
      simp only [div_eq_mul_inv]
      exact continuous_id.mul continuous_const)
  have hm : z / z ∈ integralUnits k F := by rw [div_eq_mul_inv, mul_inv_cancel]; exact Subgroup.one_mem _
  filter_upwards [ho.mem_nhds (x := z) hm] with y hy
  have he := (divisor_eq_zero_iff h (y / z)).mpr hy
  rwa [div_eq_mul_inv, divisor_mul, divisor_inv, ← sub_eq_add_neg, sub_eq_zero] at he

def uniformizerAt (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) : v.localFieldˣ :=
  (exists_ordAt_one h v).choose

theorem ordAt_uniformizerAt : ordAt h v (uniformizerAt h v) = 1 :=
  (exists_ordAt_one h v).choose_spec

variable (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

def lift (h : IsGlobalFunctionField k F) (D : GlobalFunctionFieldPlace k F →₀ ℤ) : (FunctionFieldAdeleRing k F)ˣ :=
  (ideleGroupEquiv k F).symm ⟨fun w => uniformizerAt h w ^ D w, by
    have hev : ∀ᶠ w in cofinite, D w = 0 := by
      rw [Filter.eventually_cofinite]
      exact D.support.finite_toSet.subset (fun w hw => Finsupp.mem_support_iff.mpr hw)
    filter_upwards [hev] with w hz
    rw [hz, zpow_zero]
    exact (localUnits w).one_mem⟩

theorem lift_apply : ideleGroupEquiv k F (lift h D) v = uniformizerAt h v ^ D v := by
  unfold lift
  erw [MulEquiv.apply_symm_apply]
  rfl

theorem lift_add : lift h (D + E) = lift h D * lift h E := by
  apply (ideleGroupEquiv k F).injective
  rw [map_mul]
  ext w : 1
  change _ = ideleGroupEquiv k F (lift h D) w * ideleGroupEquiv k F (lift h E) w
  rw [lift_apply, lift_apply, lift_apply, Finsupp.add_apply, zpow_add]

theorem divisor_lift : divisor h (lift h D) = D := by
  ext w
  rw [divisor_apply, lift_apply, ordAt_zpow, ordAt_uniformizerAt, mul_one]

theorem divisor_surjective : Function.Surjective (divisor h) :=
  fun D => ⟨lift h D, divisor_lift h D⟩

theorem quotient_integral_iff :
    x / y ∈ integralUnits k F ↔ divisor h x = divisor h y := by
  rw [← divisor_eq_zero_iff, div_eq_mul_inv, divisor_mul, divisor_inv,
    ← sub_eq_add_neg, sub_eq_zero]

theorem quotient_lift : x / lift h (divisor h x) ∈ integralUnits k F :=
  (quotient_integral_iff h x _).mpr (divisor_lift h _).symm

def quotientEquiv (h : IsGlobalFunctionField k F) :
    ((FunctionFieldAdeleRing k F)ˣ ⧸ integralUnits k F) ≃*
      Multiplicative (GlobalFunctionFieldPlace k F →₀ ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq (divisorHom_ker h).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (divisorHom h) (by
      intro m
      exact ⟨lift h m.toAdd, congrArg Multiplicative.ofAdd (divisor_lift h _)⟩))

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
  QuotientGroup.discreteTopology_iff.mpr (integralUnits_open k F)

include h in
theorem compact_le_integralUnits (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hc : IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    L ≤ integralUnits k F := by
  have := discrete_quotient (k := k) (F := F)
  let q := QuotientGroup.mk' (integralUnits k F)
  have hf : Finite (L.map q) :=
    Set.finite_coe_iff.mpr (hc.image (show Continuous q from continuous_quot_mk)).finite_of_discrete
  intro z hz
  let y : L.map q := ⟨q z, z, hz, rfl⟩
  have hn : 0 < orderOf y := orderOf_pos _
  have he : q z ^ orderOf y = 1 := congrArg Subtype.val (pow_orderOf_eq_one y)
  have hd := congrArg (quotientEquiv h) he
  rw [map_pow, map_one] at hd
  have hnz : orderOf y • divisor h z = 0 := congrArg Multiplicative.toAdd hd
  apply (divisor_eq_zero_iff h z).mp
  ext w
  have hw := DFunLike.congr_fun hnz w
  change orderOf y • divisor h z w = (0 : ℤ) at hw
  rw [nsmul_eq_mul] at hw
  exact (mul_eq_zero.mp hw).resolve_left (Int.ofNat_ne_zero.mpr hn.ne')

include h in
theorem compact_iff_le_integralUnits (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hc : IsClosed (L : Set (FunctionFieldAdeleRing k F)ˣ)) :
    IsCompact (L : Set (FunctionFieldAdeleRing k F)ˣ) ↔ L ≤ integralUnits k F :=
  ⟨compact_le_integralUnits h L, fun hl =>
    (integralUnits_compact k F h).of_isClosed_subset hc hl⟩
end Liuxiv.FunctionFieldIdeleDivisor
end
