
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.IntegralActionSL3
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.IntegralActionSp4


/-! # Integral Chevalley and Steinberg relations

Representative strings in the complete tables `A2.commutator` and `C2.commutator`.
The complementary formulas are `A2.commutator_opp` and `C2.commutator_opp`.
-/

namespace LFInfra.RootTits

open scoped commutatorElement

variable {R : Type*} [CommRing R]

namespace A2

theorem simple_commutator (t u : R) :
    ⁅x .r12 t, x .r23 u⁆ = x .r13 (t * u) := by
  rw [commutator _ _ (by intro h; cases h)]
  exact mul_one _

theorem x_eq_one (a : A2) (t : R) : x a t = 1 ↔ t = 0 := by
  rw [← x_zero a, (x_injective a).eq_iff]

end A2

namespace C2

theorem short_commutator (t u : R) :
    ⁅x .sub t, x .add u⁆ = x .longOne (2 * t * u) := by
  rw [commutator _ _ (by intro h; cases h)]
  exact mul_one _

theorem mixed_commutator (t u : R) :
    ⁅x .sub t, x .longTwo u⁆ = x .add (t * u) * x .longOne (t ^ 2 * u) := by
  rw [commutator _ _ (by intro h; cases h)]
  change _ * (_ * 1) = _
  rw [mul_one]

theorem x_eq_one (a : C2) (t : R) : x a t = 1 ↔ t = 0 := by
  rw [← x_zero a, (x_injective a).eq_iff]

/-- The obstruction to commutation is precisely the element `2tu`. -/
theorem short_commute_iff (t u : R) :
    Commute (x .sub t) (x .add u) ↔ 2 * t * u = 0 := by
  rw [← commutatorElement_eq_one_iff_commute, short_commutator, x_eq_one]

def Short : C2 → Prop
  | .sub | .negSub | .add | .negAdd => True
  | _ => False

/-- In characteristic two every pair of non-opposite short roots commutes. -/
theorem short_commute_of_two_eq_zero (h₂ : (2 : R) = 0) (a b : C2)
    (ha : a.Short) (hb : b.Short) (hab : b ≠ a.opp) (t u : R) :
    Commute (x a t) (x b u) := by
  rw [← commutatorElement_eq_one_iff_commute, commutator _ _ hab]
  cases a <;> cases b <;> simp [Short, opp] at ha hb hab
  all_goals simp [product, factors, h₂, x_zero]

end C2
end LFInfra.RootTits
