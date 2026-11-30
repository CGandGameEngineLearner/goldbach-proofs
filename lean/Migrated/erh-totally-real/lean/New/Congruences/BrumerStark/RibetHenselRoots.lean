import Mathlib.RingTheory.Henselian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Ordering the Hecke eigenvalues at the separating element

The integral Hecke algebra is local Henselian, while the congruence quotient can have
zero divisors. Distinct labels in the residue field select the correct roots in the
entire congruence quotient, as required in Dasgupta–Kakde (118)–(120). -/

namespace ERH.DKRibet

open Matrix Polynomial IsLocalRing

/-- Hensel separates a quadratic in the local Hecke algebra. The first root lifts the
first specified unit even in the congruence quotient, and the second is its trace
complement. Both roots and their difference are units. -/
theorem ordered_hecke_roots {T W : Type*} [CommRing T] [HenselianLocalRing T]
    [CommRing W] [Nontrivial W] (φ : T →+* W) (t d : T) (a b : Tˣ)
    (hu : IsUnit ((a : T) - b)) (ht : φ t = φ a + φ b) (hd : φ d = φ a * φ b) :
    ∃ x y : Tˣ, (x : T) + y = t ∧ (x : T) * y = d ∧ IsUnit ((x : T) - y) ∧
      φ x = φ a ∧ φ y = φ b := by
  let B : Matrix (Fin 2) (Fin 2) T := !![0,-d;1,t]
  have hB : B.charpoly = X^2 - C t * X + C d := by
    simp [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, B]
  let r := residue T
  have hker : RingHom.ker φ ≤ maximalIdeal T := le_maximalIdeal (RingHom.ker_ne_top φ)
  have transfer {z z' : T} (h : φ z = φ z') : r z = r z' := by
    apply sub_eq_zero.mp
    rw [← map_sub, residue_eq_zero_iff]
    exact hker (by change φ (z-z') = 0; rw [map_sub, h, sub_self])
  have ht' : r t = r a + r b := (transfer (ht.trans (map_add φ _ _).symm)).trans (map_add r _ _)
  have hab : r a - r b ≠ 0 := by simpa only [← map_sub] using (residue_ne_zero_iff_isUnit _).2 hu
  have hf : B.charpoly.eval (a : T) ∈ maximalIdeal T := by
    apply hker
    change φ (B.charpoly.eval ↑a) = 0
    simp [hB, ht, hd]
    ring
  have hder : IsUnit (B.charpoly.derivative.eval (a : T)) := by
    apply (residue_ne_zero_iff_isUnit _).1
    change r (B.charpoly.derivative.eval (a : T)) ≠ 0
    suffices r (B.charpoly.derivative.eval (a : T)) = r a - r b by rwa [this]
    simp [hB, ht', Polynomial.derivative_sub]
    ring
  obtain ⟨x, hx, hxa⟩ := HenselianLocalRing.is_henselian B.charpoly B.charpoly_monic (a:T) hf hder
  have hxr : r x = r a := sub_eq_zero.mp (by
    rw [← map_sub]
    exact (residue_eq_zero_iff _).2 hxa)
  let y := t-x
  have hyr : r y = r b := by simp [y, ht', hxr]
  have hux : IsUnit x := (residue_ne_zero_iff_isUnit _).1
    (hxr ▸ (residue_ne_zero_iff_isUnit _).2 a.isUnit)
  have huy : IsUnit y := (residue_ne_zero_iff_isUnit _).1
    (hyr ▸ (residue_ne_zero_iff_isUnit _).2 b.isUnit)
  have hxy : IsUnit (x-y) := (residue_ne_zero_iff_isUnit _).1 (by
    change r (x-y) ≠ 0
    rwa [map_sub, hxr, hyr])
  have hxb : IsUnit (φ (x-(b:T))) := IsUnit.map φ ((residue_ne_zero_iff_isUnit _).1 (by
    change r (x-(b:T)) ≠ 0
    rwa [map_sub, hxr]))
  have heq : x^2 - t*x + d = 0 := by simpa [Polynomial.IsRoot.def, hB] using hx
  have hprod : φ (x-(a:T)) * φ (x-(b:T)) = 0 := by
    have hp := congrArg φ heq
    simp only [map_zero, map_add, map_sub, map_pow, map_mul, ht, hd] at hp ⊢
    linear_combination hp
  have hφx : φ x = φ a := sub_eq_zero.mp (by
    rw [← map_sub]
    exact hxb.mul_left_inj.1 (hprod.trans (zero_mul _).symm))
  refine ⟨hux.unit, huy.unit, ?_, ?_, ?_, ?_, ?_⟩
  · change x + (t-x) = t
    abel
  · change x*(t-x) = d
    linear_combination -heq
  · exact hxy
  · exact hφx
  · change φ (t-x) = φ b
    rw [map_sub, ht, hφx, add_sub_cancel_left]

end ERH.DKRibet
