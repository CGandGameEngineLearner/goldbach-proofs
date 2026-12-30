import Conjectures.Liuxiv.GlobalFunctionFieldPlace
import Conjectures.Liuxiv.WeilGroupDegree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius on the residue field of a closed place

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1), p. 7.

The arithmetic Frobenius raises elements to the cardinality of the constant field.
The geometric action uses the negative of the signed Weil degree. This action
factors through the degree map and does not choose a lift to a local Weil group.
-/

namespace Liuxiv.GlobalFunctionFieldPlace

open Liuxiv.WeilGroupDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable {Γ : Type*} [Group Γ]

theorem residueField_card (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F) :
    Nat.card v.residueField = Nat.card k ^ v.degree := by
  have := finiteDimensional_residueField v h
  exact Module.natCard_eq_pow_finrank (K := k) (V := v.residueField)

/-- Arithmetic Frobenius of the residue extension over the full constant field. -/
noncomputable def residueFrob (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F) :
    v.residueField ≃ₐ[k] v.residueField := by
  have : Finite k := h.1
  let := Fintype.ofFinite k
  have := finiteDimensional_residueField v h
  exact FiniteField.frobeniusAlgEquivOfAlgebraic k v.residueField

theorem residueFrob_apply (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F)
    (x : v.residueField) : v.residueFrob h x = x ^ Nat.card k := by
  have : Finite k := h.1
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  rfl

theorem orderOf_residueFrob (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F) :
    orderOf (v.residueFrob h) = v.degree := by
  have : Finite k := h.1
  let := Fintype.ofFinite k
  have := finiteDimensional_residueField v h
  have : Finite v.residueField := Module.finite_of_finite k
  exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k v.residueField

theorem residueField_pow_eq_self_iff (v : GlobalFunctionFieldPlace k F)
    (h : IsGlobalFunctionField k F) (n : ℕ) :
    (∀ x : v.residueField, x ^ (Nat.card k ^ n) = x) ↔ v.degree ∣ n := by
  have hpow : ⇑(v.residueFrob h ^ n) = (fun x => x ^ (Nat.card k ^ n)) := by
    rw [AlgEquiv.coe_pow, show ⇑(v.residueFrob h) = (fun x => x ^ Nat.card k) from
      funext (v.residueFrob_apply h)]
    exact pow_iterate (Nat.card k) n
  rw [← v.orderOf_residueFrob h, orderOf_dvd_iff_pow_eq_one, DFunLike.ext_iff, hpow]
  rfl

/-- The geometric action through the signed Weil degree. -/
noncomputable def weilResidueAction (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F)
    (c : Γ →* Multiplicative ProfiniteInt) : weilSubgroup c →* (v.residueField ≃ₐ[k] v.residueField) where
  toFun w := v.residueFrob h ^ (-degInt c w)
  map_one' := by rw [degInt_one, neg_zero, zpow_zero]
  map_mul' x y := by rw [degInt_mul, neg_add, zpow_add]

theorem weilResidueAction_apply (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F)
    (c : Γ →* Multiplicative ProfiniteInt) (w : weilSubgroup c) :
    v.weilResidueAction h c w = v.residueFrob h ^ (-degInt c w) := rfl

theorem weilResidueAction_eq_one_iff (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F)
    (c : Γ →* Multiplicative ProfiniteInt) (w : weilSubgroup c) :
    v.weilResidueAction h c w = 1 ↔ (v.degree : ℤ) ∣ degInt c w := by
  rw [weilResidueAction_apply, ← orderOf_dvd_iff_zpow_eq_one, orderOf_residueFrob, dvd_neg]

theorem weilResidueAction_eq_one_iff_coordinate (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F)
    (c : Γ →* Multiplicative ProfiniteInt) (w : weilSubgroup c) :
    v.weilResidueAction h c w = 1 ↔
      residue ⟨v.degree, degree_pos v h⟩ (c w.val).toAdd = 0 := by
  rw [weilResidueAction_eq_one_iff, ← intCast_degInt, map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

theorem weilResidueAction_surjective (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F)
    (c : Γ →* Multiplicative ProfiniteInt) (h₁ : ∃ w : weilSubgroup c, degInt c w = 1) :
    Function.Surjective (v.weilResidueAction h c) := by
  have : Finite k := h.1
  let := Fintype.ofFinite k
  have : FiniteDimensional k v.residueField := finiteDimensional_residueField v h
  have : Finite v.residueField := Module.finite_of_finite k
  obtain ⟨w, hw⟩ := h₁
  intro σ
  obtain ⟨n, hn⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k v.residueField).2 σ
  -- Inverting the degree-one element gives arithmetic Frobenius.
  refine ⟨w⁻¹ ^ n.val, ?_⟩
  rw [map_pow, weilResidueAction_apply, degInt_inv, hw, neg_neg, zpow_one]
  exact hn

/-- Positive geometric degree gives the inverse residue cardinality. -/
theorem weilResidueAction_and_norm (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F)
    (c : Γ →* Multiplicative ProfiniteInt) (w : weilSubgroup c) (hd : degInt c w = (v.degree : ℤ)) :
    v.weilResidueAction h c w = 1 ∧
      weilNorm (Nat.card k : ℝ) c w = (Nat.card v.residueField : ℝ)⁻¹ := by
  refine ⟨(v.weilResidueAction_eq_one_iff h c w).mpr (dvd_of_eq hd.symm), ?_⟩
  rw [weilNorm_frob c _ w v.degree hd, v.residueField_card h, Nat.cast_pow]

/-- Unlike the residue action, the norm determines the signed degree exactly. -/
theorem weilNorm_eq_residueField_inv_iff (v : GlobalFunctionFieldPlace k F) (h : IsGlobalFunctionField k F)
    (c : Γ →* Multiplicative ProfiniteInt) (w : weilSubgroup c) :
    weilNorm (Nat.card k : ℝ) c w = (Nat.card v.residueField : ℝ)⁻¹ ↔
      degInt c w = (v.degree : ℤ) := by
  have : Finite k := h.1
  have hq : 1 < (Nat.card k : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card k)
  rw [weilNorm, zpow_neg, v.residueField_card h, Nat.cast_pow, inv_inj, ← zpow_natCast]
  exact (zpow_right_strictMono₀ hq).injective.eq_iff

end Liuxiv.GlobalFunctionFieldPlace
