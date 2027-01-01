import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedHecke

/-! The weight lattice and its pairing with the dual torus. -/


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory
open scoped Classical MonoidalCategory
open Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded

abbrev Lat (n : ℕ) := Fin n → ℤ
abbrev Tor (n : ℕ) (k : Type) [Field k] := Fin n → kˣ

namespace TorusIC
variable {k : Type} [Field k] {n : ℕ}

/-- Negative weights are allowed in every coordinate. -/
def monomial (a : Lat n) : Tor n k →* k where
  toFun z := ∏ i, (z i : k) ^ a i
  map_one' := by simp
  map_mul' z w := by simp [mul_zpow, Finset.prod_mul_distrib]

def pairing (k : Type) [Field k] (n : ℕ) : Pairing k (Lat n) (Tor n k) where
  χ := monomial
  unit z := by simp [monomial]
  mul a b z := by
    simp only [monomial, MonoidHom.coe_mk, OneHom.coe_mk, Pi.add_apply]
    simp_rw [zpow_add₀ (Units.ne_zero _)]
    rw [Finset.prod_mul_distrib]

abbrev eval (z : Tor n k) := (pairing k n).evaluate z
abbrev e (i : Fin n) : Lat n := Pi.single i 1

theorem coordinate (z : Tor n k) (i : Fin n) :
    monomial (e i) z = (z i : k) := by
  change ∏ j, (z j : k) ^ (e i j) = _
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [e]
  intro j _ h
  simp [e, h]

theorem read (a : Lat n) (z : Tor n k) :
    ((pairing k n).onHeart.obj (point k a)).character z = monomial a z := by
  rw [← Pairing.read, trace_point, Pairing.integral]
  rfl

theorem fusion (a b : Lat n) (z : Tor n k) :
    traceFn (point k a ⊗ point k b) = delta k (a+b) ∧
    ((pairing k n).onHeart.obj (point k a ⊗ point k b)).character z =
      monomial a z * monomial b z := by
  rw [trace_conv, trace_point, trace_point, delta_add, Pairing.fusion, read, read]
  exact ⟨rfl,rfl⟩

end TorusIC
end LFInfra.StratifiedSixFunctors
end
