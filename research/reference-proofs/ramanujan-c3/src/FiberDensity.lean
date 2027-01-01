import RationalBall
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

def PlaceRestriction (below : Ramanujan.Place E → Ramanujan.Place F) : Prop :=
  ∀ w, w.val.comap (algebraMap F E) = (below w).val

omit [FiniteDimensional F E] in
include k in
theorem finite_block (hb : PlaceRestriction below) (v : Ramanujan.Place F) :
    Finite (Fiber below v) := by
  let := v.property
  obtain ⟨a,ha⟩ : ∃ a : F, a ∉ v.val := by
    by_contra! h
    exact properDVR v.val (top_unique (fun a _ => h a))
  have h := integralAlmostEverywhere k (algebraMap F E a)
  rw [eventually_cofinite] at h
  change Finite ↥{w | below w = v}
  apply Set.finite_coe_iff.mpr
  apply h.subset
  intro w hw e
  apply ha
  have eq : w.val.comap (algebraMap F E) = v.val := (hb w).trans (congrArg Subtype.val hw)
  rw [← eq]
  exact (embed_integral w _).mp e

def fiberEmbed (below : Ramanujan.Place E → Ramanujan.Place F) (v : Ramanujan.Place F) :
    E →+ Block below v where
  toFun x w := embedLocal w.val x
  map_add' x y := funext fun w => map_add (embedLocal w.val) x y
  map_zero' := funext fun w => map_zero (embedLocal w.val)

omit [Algebra F E] [FiniteDimensional F E] in
include k in
theorem fiber_dense (v : Ramanujan.Place F) (hf : Finite (Fiber below v))
    (hs : ∃ w, below w ≠ v) : DenseRange (fiberEmbed below v) := by
  obtain ⟨w,hw⟩ := hs
  intro x
  obtain ⟨y,rfl,_⟩ := extend_block hf x
  refine map_mem_closure (continuous_block v) (adelicStrongApproximation w k y) ?_
  rintro _ ⟨_,⟨a,rfl⟩,t,rfl⟩
  refine ⟨a,?_⟩
  funext i
  change embedLocal i.val a = embedLocal i.val a + singleLocal w t i.val
  rw [singleLocal_other w t (by intro h; exact hw (h ▸ i.property)),add_zero]
