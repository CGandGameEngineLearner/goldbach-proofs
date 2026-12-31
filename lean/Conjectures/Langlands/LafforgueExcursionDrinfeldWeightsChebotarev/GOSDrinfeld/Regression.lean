
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Curves
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Intersections

/-! # From local equations to the trace models

The geometric group in the Kummer calculation is cyclic after adjoining the
roots of unity. At infinity we apply the calculation to inverse coordinates.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Representation
variable {K k : Type*} [Field K] [Field k] [CharZero k]
  {p n m e : ℕ} [Fact p.Prime] [CharP K p] {t y : K}

theorem as_translation (eq : y^p - y = t^m) (c : K) (hc : c^p = c) :
    (y+c)^p - (y+c) = t^m := by
  rw [add_pow_char, hc, add_sub_add_right_eq_sub, eq]

theorem as_regression (P : Place K) (hm : 0 < m) (hpm : p.Coprime m)
    (he : 0 < e) (bound : e ≤ p) (ht : t ≠ 0)
    (vt : P.v t = -(e : ℤ)) (eq : y^p - y = t^m)
    (ψ : AddChar (ZMod p) k) (hne : ψ ≠ 1) :
    e = p ∧
    (∃ (a : ℤ) (b : ℕ), P.v (t^a*y^b) = 1 ∧
      ∀ c : K, c ≠ 0 → c^p = c → ∀ i : ℕ,
        i < P.v (t^a*(y+c)^b - t^a*y^b) ↔ i ≤ m) ∧
    (jump (Cyclic p) m).different = (m+1)*(p-1) ∧
    2 * asGenus p m = (p-1)*(m-1) ∧
    (jump (Cyclic p) m).swan (lineRep ψ.toMonoidHom).character = (m : k) ∧
    twistEuler (lineRep ψ.toMonoidHom) (constantRep k (Cyclic p) 1)
      (middle k (Cyclic p) m) = 1 - (m : k) := by
  obtain ⟨ep, a, b, hπ, depth⟩ := P.artin_schreier hm hpm he bound ht vt eq
  have genus := as_genus hpm hm (as_model k hm hpm)
  refine ⟨ep, ⟨a,b,hπ,?_⟩, by rw [jump_different, cyclic_size], ?_,
    as_euler hm hpm ψ hne⟩
  · intro c hc hcp i
    rw [(depth c hc hcp).2]
    omega
  · rw [genus]
    exact parity Fact.out hpm

theorem kummer_infinity (P : Place K) (hpn : p.Coprime n)
    (he : 0 < e) (bound : e ≤ n) (ht : t ≠ 0)
    (vt : P.v t = -(e : ℤ)) (eq : y^n = t) :
    e = n ∧ P.v y⁻¹ = 1 ∧ ∀ ζ : K, ζ ≠ 1 → ζ^n = 1 →
      (ζ*y)⁻¹ - y⁻¹ ≠ 0 ∧ P.v ((ζ*y)⁻¹ - y⁻¹) = 1 := by
  obtain ⟨en, vu, h⟩ := P.kummer hpn he bound (inv_ne_zero ht)
    (by rw [P.inv ht, vt, neg_neg]) (show (y⁻¹)^n = t⁻¹ by rw [inv_pow, eq])
  refine ⟨en, vu, fun ζ hz hζ => ?_⟩
  rw [mul_inv]
  exact h _ (inv_ne_one.mpr hz) (by rw [inv_pow, hζ, inv_one])

theorem kummer_regression [NeZero n] (P : Place K) (hpn : p.Coprime n)
    (he : 0 < e) (bound : e ≤ n) (ht : t ≠ 0)
    (vt : P.v t = e) (eq : y^n = t) (χ : Cyclic n →* k) :
    e = n ∧ P.v y = 1 ∧
    (∀ ζ : K, ζ ≠ 1 → ζ^n = 1 → ∀ i : ℕ, i < P.v (ζ*y-y) ↔ i = 0) ∧
    (jump (Cyclic n) 0).different = n-1 ∧
    (jump (Cyclic n) 0).swan (lineRep χ).character = 0 ∧
    twistEuler (lineRep χ) (constantRep k (Cyclic n) 1)
      (constantRep k (Cyclic n) 1) = 0 := by
  obtain ⟨en, vy, h⟩ := P.kummer hpn he bound ht vt eq
  refine ⟨en, vy, ?_, by simp [jump_different], kummer_euler χ⟩
  intro ζ hz hζ i
  rw [(h ζ hz hζ).2]
  omega

end LanglandsGaloisGeo.GOSDrinfeld
