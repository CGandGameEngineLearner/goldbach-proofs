import Mathlib.NumberTheory.FunctionField
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Global function fields and their constants

Base field convention in Jihao Liu, *Global Langlands functoriality over function fields*,
liuxiv 2612.0205v1, §1.1, p. 2 (before Theorem 1.1).

The chosen embedding of `k(t)` supplies a parameter. The tower condition identifies its
restriction to the constants with the given `k`-algebra structure on `F`.
-/

namespace Liuxiv

variable (k F : Type*) [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

/-- A finite extension of `k(t)` with finite full constant field `k`. -/
def IsGlobalFunctionField : Prop :=
  Finite k ∧ IsScalarTower k (RatFunc k) F ∧ FunctionField k F ∧
    ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x

/-- The elements algebraic over `k` are precisely the images of constants. -/
theorem constants_eq_range (h : IsGlobalFunctionField k F) :
    {x : F | IsAlgebraic k x} = Set.range (algebraMap k F) := by
  ext x
  constructor
  · exact h.2.2.2 x
  · rintro ⟨a, rfl⟩
    exact isAlgebraic_algebraMap a

/-- The chosen parameter remains transcendental in `F`. -/
theorem parameter_transcendental (h : IsGlobalFunctionField k F) :
    Transcendental k (algebraMap (RatFunc k) F RatFunc.X) := by
  have hTower : IsScalarTower k (RatFunc k) F := h.2.1
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).2
    RatFunc.transcendental_X

/-- The rational function field over a finite field has that field as its full constants. -/
theorem ratFunc_isGlobalFunctionField (h : Finite k) :
    IsGlobalFunctionField k (RatFunc k) := by
  refine ⟨h, inferInstance, inferInstance, ?_⟩
  intro x hx
  by_contra hn
  apply x.transcendental_of_ne_C _ hx
  rintro ⟨c, rfl⟩
  exact hn ⟨c, rfl⟩

end Liuxiv
