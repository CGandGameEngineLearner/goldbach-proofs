import OrbitBlocks
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

namespace OrbitBlocks
variable (A : OrbitBlocks k Q U below)

def chart : OrbitChart k Q U E where
  parabolic := A.parabolic
  proper := A.proper
  standard := A.standard
  radical := A.radical
  unipotent := A.unipotent
  inside := A.inside
  derived := A.derived
  comm := A.comm
  lift := A.toBlockMap.assemble
  continuous := A.toBlockMap.continuous_assemble
  add := fun x y => patch_derived _ _ _ fun v => A.addition v (block below v x) (block below v y)
  rational := by
    intro a
    obtain ⟨u,h⟩ := A.diagonal a
    exact ⟨u,patch_derived _ _ _ h⟩
  cover := A.local_span

theorem respects : RespectsPlaces A.chart below := by
  intro i x y he
  have eq : block below i x = block below i y := funext fun w => he _ w.property
  refine ⟨1,?_⟩
  rw [map_one,mul_one]
  exact congrArg (A.atV i) eq

def axis (w : Ramanujan.Place E) (t : LocalField w) :=
  A.atV (below w) (Pi.single (⟨w,rfl⟩ : Fiber below (below w)) t)

theorem axis_eq (w : Ramanujan.Place E) (t : LocalField w) :
    A.axis w t = A.chart.lift (singleLocal w t) (below w) := by
  apply congrArg (A.atV (below w))
  funext j
  by_cases h : j = (⟨w,rfl⟩ : Fiber below (below w))
  · subst j
    rw [Pi.single_eq_same]
    exact (singleLocal_at w t).symm
  rw [Pi.single_eq_of_ne h]
  exact (singleLocal_other w t (fun e => h (Subtype.ext e))).symm

theorem axis_coordinate (w : Ramanujan.Place E) : Coordinate A.chart (below w) w (A.axis w) := by
  rw [show A.axis w = _ from funext (A.axis_eq w)]
  exact fiber_coordinate A.chart A.respects w
end OrbitBlocks
