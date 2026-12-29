import Mathlib.NumberTheory.FunctionField
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Global function fields with a full constant field

Liu, *Global Langlands functoriality over function fields*, liuxiv 2612.0205v1, p. 2, §1.1,
first sentence before Theorem 1.1: `F` is a global function field with field of constants `k`.

The data are an embedding of `k(t)` into `F` compatible with the `k`-algebra structure.
`IsGlobalFunctionField k F` asks that `k` is finite, that `F` is a finite extension of `k(t)`,
and that `k` is algebraically closed in `F`, so `k` is the full field of constants.
-/

namespace Liuxiv

/-- `F` is a global function field whose full field of constants is `k`, relative to the
given embedding of `RatFunc k`. -/
def IsGlobalFunctionField (k F : Type*) [Field k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] : Prop :=
  Finite k ∧ IsScalarTower k (RatFunc k) F ∧ FunctionField k F ∧
    ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x

section
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

/-- The elements of `F` algebraic over `k` are exactly the constants. -/
theorem constants_eq_range (h : IsGlobalFunctionField k F) :
    {x : F | IsAlgebraic k x} = Set.range (algebraMap k F) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := h.2.2.2 x hx
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact isAlgebraic_algebraMap a

/-- The image of the parameter `t` of `k(t)` is transcendental over `k`. -/
theorem parameter_transcendental (h : IsGlobalFunctionField k F) :
    Transcendental k (algebraMap (RatFunc k) F RatFunc.X) := by
  have := h.2.1
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).mpr
    RatFunc.transcendental_X

end

/-- For every finite field `k`, the rational function field `k(t)` is a global function field
with full field of constants `k`. -/
theorem ratFunc_isGlobalFunctionField {k : Type*} [Field k] (hk : Finite k) :
    IsGlobalFunctionField k (RatFunc k) := by
  refine ⟨hk, inferInstance, inferInstance, fun x hx => ?_⟩
  by_contra hne
  have hC : ¬∃ c, x = RatFunc.C c := by
    rintro ⟨c, hc⟩
    exact hne ⟨c, by rw [hc]; rfl⟩
  exact RatFunc.transcendental_of_ne_C x hC hx

end Liuxiv
