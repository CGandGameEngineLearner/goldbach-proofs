import OrbitBlock
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

namespace BlockMap
variable (A : BlockMap below U)

theorem continuous_assemble : Continuous A.assemble := by
  let L (w : Ramanujan.Place E) := (LocalIntegers w : Set (LocalField w))
  let M (v : Ramanujan.Place F) := (U.level v : Set (U.localPoints v))
  rw [RestrictedProduct.continuous_dom]
  intro S hS
  let T := {v : Ramanujan.Place F |
    (∀ x : Block below v, (∀ w, x w ∈ LocalIntegers w.val) → A.atV v x ∈ U.level v) ∧
    ∀ w, below w = v → w ∈ S}
  have ht : cofinite ≤ 𝓟 T := by
    rw [le_principal_iff] at hS ⊢
    exact A.integral.and (over_cofinite below hS)
  let j := RestrictedProduct.inclusion LocalField L hS
  let e (x : RestrictedProduct LocalField L (𝓟 S)) :
      RestrictedProduct (fun v => U.localPoints v) M (𝓟 T) :=
    ⟨(A.assemble (j x)).val,by
      rw [eventually_principal]
      intro v hv
      exact hv.1 (block below v (j x)) (fun w =>
        eventually_principal.mp x.2 _ (hv.2 _ w.property))⟩
  change Continuous (RestrictedProduct.inclusion (fun v => U.localPoints v) M ht ∘ e)
  apply (RestrictedProduct.continuous_inclusion ht).comp
  rw [RestrictedProduct.continuous_rng_of_principal]
  apply continuous_pi
  intro v
  change Continuous (fun x => A.atV v (block below v (j x)))
  exact (A.continuous v).comp ((continuous_block v).comp
    (RestrictedProduct.continuous_inclusion hS))

end BlockMap
