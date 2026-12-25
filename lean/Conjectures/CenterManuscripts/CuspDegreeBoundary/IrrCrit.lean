import Mathlib

/-! An irreducibility criterion: odd constant, all other coefficients even,
leading coefficient exactly divisible by 2, constant coprime to leading coefficient. -/

open Polynomial

namespace CDB

theorem prim_of_coprime (p : ℤ[X]) (h : IsCoprime (p.coeff 0) p.leadingCoeff) :
    p.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  exact h.isUnit_of_dvd' (hr 0) (hr _)

theorem lead_even_of_map (a : ℤ[X]) (ha : 0 < a.natDegree)
    (hu : (a.map (Int.castRingHom (ZMod 2))).natDegree = 0) : (2 : ℤ) ∣ a.leadingCoeff := by
  have h : (a.map (Int.castRingHom (ZMod 2))).coeff a.natDegree = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_map, eq_intCast] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h

theorem irr_crit (p : ℤ[X]) (hd : 0 < p.natDegree)
    (hc : IsCoprime (p.coeff 0) p.leadingCoeff)
    (hm : p.map (Int.castRingHom (ZMod 2)) = 1)
    (h4 : ¬ (4 : ℤ) ∣ p.leadingCoeff) : Irreducible p := by
  have prim := prim_of_coprime p hc
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have hmab : a.map (Int.castRingHom (ZMod 2)) * b.map (Int.castRingHom (ZMod 2)) = 1 := by
    rw [← Polynomial.map_mul, ← hab, hm]
  have ua := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ hmab)
  have ub := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ hmab)
  have unit_of_const : ∀ c : ℤ[X], c ∣ p → c.natDegree = 0 → IsUnit c := by
    intro c hc0 h0
    rw [eq_C_of_natDegree_eq_zero h0] at hc0 ⊢
    exact isUnit_C.mpr (prim _ hc0)
  by_cases ha : a.natDegree = 0
  · exact Or.inl (unit_of_const a ⟨b, hab⟩ ha)
  by_cases hb : b.natDegree = 0
  · exact Or.inr (unit_of_const b ⟨a, by rw [hab, mul_comm]⟩ hb)
  exfalso
  apply h4
  obtain ⟨x, hx⟩ := lead_even_of_map a (by omega) ua
  obtain ⟨y, hy⟩ := lead_even_of_map b (by omega) ub
  exact ⟨x * y, by rw [hab, leadingCoeff_mul, hx, hy]; ring⟩

end CDB
