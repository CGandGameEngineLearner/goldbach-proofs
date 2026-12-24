import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

structure CubicData (K M : Type*) [Field K] [Field M] [Algebra K M] where
  u : M
  w : M
  f : K[X]
  deg : f.natDegree = 3
  eqn : w ^ 2 = aeval u f
  tr : Transcendental K u
  repr : ∀ z : M, ∃ p q d : K[X], d ≠ 0 ∧
    z = (aeval u p + aeval u q * w) / aeval u d

namespace CubicData

variable (C : CubicData K M)

def overInfinity (V : ValuationSubring M) : Prop :=
  (∀ k : K, algebraMap K M k ∈ V) ∧ C.u ∉ V

theorem pow_value (V : ValuationSubring M) (h : C.overInfinity V)
    {p : K[X]} (hp : p ≠ 0) :
    V.valuation (aeval C.u p) = V.valuation C.u ^ p.natDegree := by
  have : V.valuation.IsTrivialOn K := .of_le_one _ fun k =>
    (V.valuation_le_one_iff _).mpr (h.1 k)
  exact valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _
    (lt_of_not_ge fun he => h.2 ((V.valuation_le_one_iff _).mp he)) hp

theorem w_value (V : ValuationSubring M) (h : C.overInfinity V) :
    V.valuation C.w ^ 2 = V.valuation C.u ^ 3 := by
  have hf : C.f ≠ 0 := by
    intro he
    have := C.deg
    simp [he] at this
  rw [← map_pow, C.eqn, C.pow_value V h hf, C.deg]

theorem mem_criterion (V : ValuationSubring M) (h : C.overInfinity V)
    (p q d : K[X]) (hd : d ≠ 0) :
    (aeval C.u p + aeval C.u q * C.w) / aeval C.u d ∈ V ↔
      (p = 0 ∨ p.natDegree ≤ d.natDegree) ∧
      (q = 0 ∨ 2 * q.natDegree + 3 ≤ 2 * d.natDegree) := by
  have hu : 1 < V.valuation C.u :=
    lt_of_not_ge fun he => h.2 ((V.valuation_le_one_iff _).mp he)
  have hu0 := zero_lt_one.trans hu
  have hs : V.valuation (aeval C.u p + aeval C.u q * C.w) =
      max (V.valuation (aeval C.u p)) (V.valuation (aeval C.u q * C.w)) := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    apply Valuation.map_add_of_distinct_val
    intro he
    have he' := congrArg (fun a => a ^ 2) he
    rw [C.pow_value V h hp, map_mul, C.pow_value V h hq, mul_pow, C.w_value V h,
      ← pow_mul, ← pow_mul, ← pow_add] at he'
    have := (pow_right_strictMono₀ hu).injective he'
    omega
  rw [← V.valuation_le_one_iff, map_div₀, hs, C.pow_value V h hd,
    div_le_one₀ (pow_pos hu0 _), max_le_iff]
  apply and_congr
  · by_cases hp : p = 0
    · simp [hp]
    rw [C.pow_value V h hp, pow_le_pow_iff_right₀ hu, or_iff_right hp]
  · by_cases hq : q = 0
    · simp [hq]
    rw [or_iff_right hq, ← pow_le_pow_iff_left₀ zero_le zero_le (show 2 ≠ 0 by decide),
      map_mul, C.pow_value V h hq, mul_pow, C.w_value V h, ← pow_mul, ← pow_mul,
      ← pow_add, pow_le_pow_iff_right₀ hu]
    omega

theorem uniform_side (t : M) :
    (∀ V, C.overInfinity V → t ∈ V) ∨ (∀ V, C.overInfinity V → t⁻¹ ∈ V) := by
  obtain ⟨p, q, d, hd, rfl⟩ := C.repr t
  by_cases ha : (p = 0 ∨ p.natDegree ≤ d.natDegree) ∧
      (q = 0 ∨ 2 * q.natDegree + 3 ≤ 2 * d.natDegree)
  · exact Or.inl fun V hv => (C.mem_criterion V hv p q d hd).mpr ha
  · exact Or.inr fun V hv => (V.mem_or_inv_mem _).resolve_left
      (fun hm => ha ((C.mem_criterion V hv p q d hd).mp hm))

theorem remove_poles (z : M) :
    ∃ (a b : K[X]) (c : K) (r : M),
      z = aeval C.u a + aeval C.u b * C.w + c • (C.w / C.u) + r ∧
      ∀ V, C.overInfinity V → r ∈ V := by
  obtain ⟨p, q, d, hd, rfl⟩ := C.repr z
  let l := (X * q) / d
  let r := p % d
  let s := (X * q) % d
  have hud : C.u ≠ 0 := C.tr.ne_zero
  have hdd : aeval C.u d ≠ 0 := fun he => C.tr ⟨d, hd, he⟩
  refine ⟨p / d, l.divX, l.coeff 0,
    (aeval C.u (X * r) + aeval C.u s * C.w) / aeval C.u (X * d), ?_, ?_⟩
  · have hp : aeval C.u d * aeval C.u (p / d) + aeval C.u r = aeval C.u p := by
      rw [← map_mul, ← map_add, show d * (p / d) + r = p from EuclideanDomain.div_add_mod p d]
    have hq : aeval C.u d *
        (C.u * aeval C.u l.divX + algebraMap K M (l.coeff 0)) + aeval C.u s =
        C.u * aeval C.u q := by
      have he : d * (X * l.divX + Polynomial.C (l.coeff 0)) + s = X * q := by
        rw [X_mul_divX_add]
        exact EuclideanDomain.div_add_mod (X * q) d
      simpa only [map_mul, map_add, aeval_X, aeval_C] using congrArg (aeval C.u) he
    rw [map_mul, map_mul, aeval_X, Algebra.smul_def, ← hp,
      show aeval C.u s = C.u * aeval C.u q - aeval C.u d *
        (C.u * aeval C.u l.divX + algebraMap K M (l.coeff 0)) from
        eq_sub_of_add_eq' hq]
    field_simp
    ring
  · intro V hv
    apply (C.mem_criterion V hv _ _ _ (mul_ne_zero X_ne_zero hd)).mpr
    rw [natDegree_mul X_ne_zero hd, natDegree_X]
    constructor
    · by_cases hr : r = 0
      · exact Or.inl (by rw [hr, mul_zero])
      · have hl : r.natDegree < d.natDegree := natDegree_lt_natDegree hr (degree_mod_lt p hd)
        right
        rw [natDegree_mul X_ne_zero hr, natDegree_X]
        omega
    · by_cases hs : s = 0
      · exact Or.inl hs
      · have hl : s.natDegree < d.natDegree :=
          natDegree_lt_natDegree hs (degree_mod_lt (X * q) hd)
        right
        omega

end CubicData
end Conjectures.CenterManuscripts.PlaneHighAux
