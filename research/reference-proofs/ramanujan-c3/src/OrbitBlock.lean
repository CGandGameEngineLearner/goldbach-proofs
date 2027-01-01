import OrbitPeriodAgreement
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

theorem over_cofinite {I J : Type} (b : I → J) {p : I → Prop} (h : ∀ᶠ i in cofinite, p i) :
    ∀ᶠ j in cofinite, ∀ i, b i = j → p i := by
  rw [eventually_cofinite] at h ⊢
  apply (h.image b).subset
  intro j hj
  by_contra he
  exact hj (fun i e => by by_contra hi; exact he ⟨i,hi,e⟩)

abbrev Fiber (below : Ramanujan.Place E → Ramanujan.Place F) (v : Ramanujan.Place F) :=
  {w : Ramanujan.Place E // below w = v}

abbrev Block (below : Ramanujan.Place E → Ramanujan.Place F) (v : Ramanujan.Place F) :=
  ∀ w : Fiber below v, LocalField w.val

def block (below : Ramanujan.Place E → Ramanujan.Place F)
    (v : Ramanujan.Place F) (x : Adeles E) : Block below v := fun w => x w.val

theorem continuous_block (v : Ramanujan.Place F) : Continuous (block below v) :=
  continuous_pi fun w => RestrictedProduct.continuous_eval w.val

structure BlockMap (below : Ramanujan.Place E → Ramanujan.Place F) (U : GroupModel F n) where
  atV : ∀ v, Block below v → U.localPoints v
  continuous : ∀ v, Continuous (atV v)
  integral : ∀ᶠ v in cofinite, ∀ x : Block below v, (∀ w, x w ∈ LocalIntegers w.val) → atV v x ∈ U.level v

namespace BlockMap
variable (A : BlockMap below U)

def assemble (x : Adeles E) : U.adelic :=
  ⟨fun v => A.atV v (block below v x),by
    filter_upwards [A.integral,over_cofinite below x.property] with v hv hx
    exact hv _ (fun w => hx _ w.property)⟩

end BlockMap
