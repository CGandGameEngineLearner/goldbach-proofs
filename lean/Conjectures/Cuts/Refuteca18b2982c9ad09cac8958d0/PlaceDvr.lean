import Mathlib

namespace TS

theorem dvrGenerator {F : Type} [Field F] (v : ValuationSubring F) [IsDiscreteValuationRing v] :
    ∃ π : F, π ∈ v ∧ π ≠ 0 ∧ π⁻¹ ∉ v ∧
      (∀ x : F, x ≠ 0 → ∃ a : ℤ, x / π ^ a ∈ v ∧ (x / π ^ a)⁻¹ ∈ v) ∧
      (∀ x : F, x ∈ v → x⁻¹ ∉ v → x / π ∈ v) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible v
  have hn : π.val ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  refine ⟨π.val,π.property,hn,?_,?_,?_⟩
  · intro h
    apply hπ.not_isUnit
    exact isUnit_of_dvd_one ⟨⟨π.val⁻¹,h⟩,Subtype.ext (mul_inv_cancel₀ hn).symm⟩
  · intro x hx
    obtain ⟨n,u,he⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
    rw [Units.smul_def,Algebra.smul_def] at he
    change x = u.val.val * π.val ^ n at he
    refine ⟨n,?_⟩
    rw [he,mul_div_cancel_right₀ _ (zpow_ne_zero n hn)]
    have hu : u.val.val * u.inv.val = 1 := congrArg Subtype.val u.val_inv
    have he' : u.val.val⁻¹ = u.inv.val := inv_eq_of_mul_eq_one_right hu
    exact ⟨u.val.property,he' ▸ u.inv.property⟩
  · intro x hx hi
    have hm : (⟨x,hx⟩ : v) ∈ IsLocalRing.maximalIdeal v :=
      (v.valuation_lt_one_iff _).mpr (v.mem_nonunits_iff.mp (v.mem_nonunits_iff_or.mpr (Or.inr hi)))
    rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at hm
    obtain ⟨u,hu⟩ := hm
    have e : x = π.val * u.val := congrArg Subtype.val hu
    rw [e,mul_comm,mul_div_cancel_right₀ _ hn]
    exact u.property

end TS
