import Contract158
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

include k in
theorem value_arch : MulArchimedean v.val.ValueGroup := by
  let w := Valued.v (R := LocalField v)
  have hs : Function.Surjective w := by
    intro a
    obtain ⟨x,rfl⟩ := v.val.valuation_surjective a
    exact ⟨embedLocal v x,localValue v x⟩
  have hm : MulArchimedean (MonoidHom.mrange w) :=
    Valued.integer.mulArchimedean_mrange_of_isCompact_integer
      (K := LocalField v) (InnerForms.integers_compact k v)
  let f : v.val.ValueGroup →* MonoidHom.mrange w :=
    { toFun := fun a => ⟨a,hs a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact MulArchimedean.comap f (fun _ _ h => h)

theorem has_uniformizer : ∃ x : v.val, Irreducible x := by
  let : IsDiscreteValuationRing v.val := v.property
  exact IsDiscreteValuationRing.exists_irreducible _

#print axioms value_arch
#print axioms has_uniformizer
