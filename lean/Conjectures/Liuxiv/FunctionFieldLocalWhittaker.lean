import Conjectures.Liuxiv.FunctionFieldWhittakerFunctional
import Conjectures.Liuxiv.WhittakerHeckeVectors

/-!
# Local Whittaker detection for function field completions

Liu, 2612.0205v1, pp. 62–63, Theorem 4.11 (Type A). Construct
residue representatives and a discrete factorization for the actual
complete valued fields. The common half-conductor twist gives the
required conductor at every place, including in characteristic two.
-/

noncomputable section
namespace Liuxiv.FunctionFieldLocalWhittaker

open Matrix FunctionFieldIdeleDivisor FunctionFieldIdeleTopology FunctionFieldUnipotentPeriod
open FunctionFieldWhittakerFunctional FunctionFieldCharacterDivisor
open WhittakerHeckeVectors RestrictedProductFixedVectors LocalFactorExtraction
open WhittakerSphericalTransfer SpecialLinearWhittakerDescent
open LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)

theorem order_inverse (x : v.localFieldˣ) : ordAt h v x⁻¹ = -ordAt h v x := by
  have he := ordAt_mul h v x x⁻¹
  rw [mul_inv_cancel,ordAt_one] at he
  omega

theorem uniformizer_integral : (uniformizerAt h v).val ∈ v.localIntegers :=
  (ordAt_nonneg_iff h v _).mp (by rw [ordAt_uniformizerAt]; decide)

theorem inverse_out : (uniformizerAt h v).val⁻¹ ∉ v.localIntegers := by
  rw [← Units.val_inv_eq_inv_val]
  rw [← ordAt_nonneg_iff h v,order_inverse,ordAt_uniformizerAt]
  decide

theorem positive (x : v.localField) :
    valuationAt v x < 1 ↔ (uniformizerAt h v).val⁻¹ * x ∈ v.localIntegers := by
  by_cases hx : x = 0
  · rw [hx,map_zero,mul_zero]
    exact iff_of_true zero_lt_one v.localIntegers.zero_mem
  let u := Units.mk0 x hx
  rw [← Units.val_inv_eq_inv_val]
  change valuationAt v u.val < 1 ↔ ((uniformizerAt h v)⁻¹ * u).val ∈ v.localIntegers
  rw [← ordAt_pos_iff h v,← ordAt_nonneg_iff h v,ordAt_mul,order_inverse,ordAt_uniformizerAt]
  omega

theorem digit_criterion (x y : v.localIntegers) :
    IsLocalRing.residue v.localIntegers x = IsLocalRing.residue v.localIntegers y ↔
    (uniformizerAt h v).val⁻¹ * (x.val - y.val) ∈ v.localIntegers := by
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff,Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  exact positive h v (x.val - y.val)

theorem unit_of_outer (x : v.localField) (hx : x ∈ v.localIntegers)
    (hn : (uniformizerAt h v).val⁻¹ * x ∉ v.localIntegers) : x⁻¹ ∈ v.localIntegers := by
  have hz : x ≠ 0 := fun e => hn (by rw [e,mul_zero]; exact v.localIntegers.zero_mem)
  let u := Units.mk0 x hz
  have hl : 0 ≤ ordAt h v u := (ordAt_nonneg_iff h v u).mpr hx
  have hh : ¬0 < ordAt h v u :=
    fun ht => hn ((positive h v x).mp ((ordAt_pos_iff h v u).mp ht))
  change u.val⁻¹ ∈ v.localIntegers
  rw [← Units.val_inv_eq_inv_val,← ordAt_nonneg_iff h v,order_inverse]
  omega

theorem digits : ∃ c : Fin (Nat.card v.localResidueField) → v.localField,
    Residues (O k F v) (uniformizerAt h v).val c := by
  have := v.localResidueField_finite h
  let e := (Finite.equivFin v.localResidueField).symm
  choose f hf using (IsLocalRing.residue_surjective (R := v.localIntegers))
  refine ⟨fun i => (f (e i)).val,uniformizer_integral h v,inverse_out h v,unit_of_outer h v,
    fun i => (f (e i)).property,?_,?_⟩
  · intro x hx
    let y : v.localIntegers := ⟨x,hx⟩
    refine ⟨e.symm (IsLocalRing.residue v.localIntegers y),?_⟩
    apply (digit_criterion h v y _).mp
    rw [hf,e.apply_symm_apply]
  · intro i j hij
    apply e.injective
    have he := (digit_criterion h v (f (e i)) (f (e j))).mpr hij
    rwa [hf,hf] at he

theorem decomposition (x : v.localFieldˣ) :
    x / (uniformizerAt h v) ^ ordAt h v x ∈ localUnits v := by
  rw [← ordAt_eq_zero_iff h v,div_eq_mul_inv,ordAt_mul,order_inverse,ordAt_zpow,
    ordAt_uniformizerAt,mul_one,add_neg_cancel]

theorem discrete_at : discrete (O k F v) (uniformizerAt h v).val := by
  intro x hx
  let u := Units.mk0 x hx
  let a := u / (uniformizerAt h v) ^ ordAt h v u
  have ha : a ∈ localUnits v := decomposition h v u
  refine ⟨ordAt h v u,a.val,?_,ha.1,?_⟩
  · rw [← Units.val_zpow_eq_zpow_val,← Units.val_mul]
    exact congrArg Units.val (div_mul_cancel u _).symm
  · rw [← Units.val_inv_eq_inv_val]
    exact ha.2

open UnitriangularWhittakerCharacter LocalFactorIsotypy

variable (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (B : GlobalFunctionFieldPlace k F →₀ ℤ)
    [DecidableEq (GlobalFunctionFieldPlace k F)]
    (hd : FunctionFieldCharacterDivisor.conductor h χ (B+B))

include hd in
theorem integral_trivial : ∀ x ∈ O k F v, value (additive h χ B v) x = 1 := by
  intro x hx
  have hh := (additive_conductor h χ B v hd 1).mpr v.localIntegers.one_mem x hx
  rw [one_mul] at hh
  exact congrArg Units.val hh

include hd in
theorem negative_nontrivial : ∃ b ∈ O k F v,
    value (additive h χ B v) (b * (uniformizerAt h v).val⁻¹) ≠ 1 := by
  by_contra! he
  apply inverse_out h v
  apply (additive_conductor h χ B v hd _).mp
  intro t ht
  rw [mul_comm]
  exact Units.ext (he t ht)

variable (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) v.localField) V)

include hd in
theorem at_place [ρ.IsIrreducible] (hs : fixed ρ (integralGL (O k F) (Fin n) v)) :
    WhittakerSphericalTransfer.detects ρ (upper n v.localField)
      (integralGL (O k F) (Fin n) v) (simpleCharacter h n χ B v) := by
  obtain ⟨_,hr⟩ := digits h v
  exact detect_integral (uniformizerAt h v).ne_zero hr (additive h χ B v) ρ
    (integral_trivial h v χ B hd) (negative_nontrivial h v χ B hd) (discrete_at h v) hs

variable (ξ : ∀ w : GlobalFunctionFieldPlace k F, w.localFieldˣ →* ℂˣ)

include hd in
theorem twisted [ρ.IsIrreducible]
    (hs : fixed (characterTwist ρ (byDet ξ (Fin n) v)) (integralGL (O k F) (Fin n) v)) :
    WhittakerSphericalTransfer.detects (characterTwist ρ (byDet ξ (Fin n) v))
      (upper n v.localField) (integralGL (O k F) (Fin n) v) (simpleCharacter h n χ B v) := by
  have := (irreducible_twist ρ (byDet ξ (Fin n) v)).mpr (inferInstance : ρ.IsIrreducible)
  exact at_place h v χ B hd n _ hs

omit [Algebra (RatFunc k) F] [DecidableEq (GlobalFunctionFieldPlace k F)] in
theorem trivial_upper (u : upper n v.localField) : byDet ξ (Fin n) v u.val = 1 :=
  trivial_det ξ v _ (Units.ext (UnitriangularWhittakerCharacter.det_one u))

include hd in
theorem eigenvector [ρ.IsIrreducible]
    (hs : fixed (characterTwist ρ (byDet ξ (Fin n) v)) (integralGL (O k F) (Fin n) v))
    (f : V →ₗ[ℂ] ℂ) (hf : functional ρ (upper n v.localField) (simpleCharacter h n χ B v) f)
    (hn : f ≠ 0) (z : ℂ) :
    ∃ x : V, f x = z ∧ ∀ g ∈ integralGL (O k F) (Fin n) v,
      ρ g x = (byDet ξ (Fin n) v g : ℂ)⁻¹ • x := by
  have hf' := twist_functional ρ _ _ (byDet ξ (Fin n) v) (trivial_upper v n ξ) f hf
  obtain ⟨y,hy,he⟩ := twisted h v χ B hd n ρ ξ hs f hf' hn
  refine ⟨(z / f y) • y,?_,?_⟩
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ z he]
  · exact (fixed_iff_eigen ρ _ (byDet ξ (Fin n) v) _).mp (Submodule.smul_mem _ _ hy)

include hd in
theorem preserve [ρ.IsIrreducible]
    (hs : fixed (characterTwist ρ (byDet ξ (Fin n) v)) (integralGL (O k F) (Fin n) v))
    (f : V →ₗ[ℂ] ℂ) (hf : functional ρ (upper n v.localField) (simpleCharacter h n χ B v) f)
    (x : V) (hx : f x ≠ 0) :
    ∃ y : V, f y = f x ∧ y ≠ 0 ∧ ∀ g ∈ integralGL (O k F) (Fin n) v,
      GeneralLinearGroup.det g = 1 → ρ g y = y := by
  have hn : f ≠ 0 := fun e => hx (by rw [e]; rfl)
  obtain ⟨y,hy,ht⟩ := eigenvector h v χ B hd n ρ ξ hs f hf hn (f x)
  refine ⟨y,hy,fun e => hx (by rw [← hy,e,map_zero]),?_⟩
  intro g hg he
  rw [ht g hg,trivial_det ξ v g he,Units.val_one,inv_one,one_smul]

variable (D : Set (GlobalFunctionFieldPlace k F))
    {X : GlobalFunctionFieldPlace k F → Type*}
    [∀ w, AddCommGroup (X w)] [∀ w, Module ℂ (X w)]
    (s : ∀ w, Representation ℂ (GL (Fin n) w.localField) (X w))

include hd in
theorem all_places (hi : ∀ w, (s w).IsIrreducible)
    (hs : ∀ w ∈ D,
      fixed (characterTwist (s w) (byDet ξ (Fin n) w)) (integralGL (O k F) (Fin n) w)) :
    ∀ w ∈ D, WhittakerSphericalTransfer.detects (characterTwist (s w) (byDet ξ (Fin n) w))
      (upper n w.localField) (integralGL (O k F) (Fin n) w) (simpleCharacter h n χ B w) := by
  intro w hw
  have := hi w
  exact twisted h w χ B hd n (s w) ξ (hs w hw)

end Liuxiv.FunctionFieldLocalWhittaker
end
