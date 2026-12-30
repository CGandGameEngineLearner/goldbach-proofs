import Value158
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

open Field IsLocalRing
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F] (v : Ramanujan.Place F)

variable (x : v.val) (hx : Irreducible x)
include hx in
theorem small_value : Valued.v (embedLocal v x.val) < 1 := by
  rw [localValue,← v.val.valuation_lt_one_iff]
  exact hx.not_isUnit

def placeDisc (hx : Irreducible x) : Disc (LocalField v) where
  O := (LocalIntegers v).toSubring
  op := Valued.isOpen_valuationSubring (LocalField v)
  cmp := InnerForms.integers_compact k v
  p := embedLocal v x.val
  nonzero := (map_ne_zero_iff _ (embedLocal v).injective).mpr fun e => hx.ne_zero (Subtype.ext e)
  integral := (small_value v x hx).le
  decay := by
    have := value_arch k v
    exact Valued.tendsto_zero_pow_of_v_lt_one (small_value v x hx)

#print axioms placeDisc
