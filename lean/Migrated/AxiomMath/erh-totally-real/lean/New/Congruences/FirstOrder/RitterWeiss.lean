import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The module of a local-to-global Tate comparison

For a map of two-term complexes, the first cohomology of its shifted cone is
an extension of the kernel on cokernels by the cokernel on kernels. For the
local-to-global Tate comparison these are the place module and the ray class
module in Dasgupta–Kakde–Silliman–Wang, §4.4, (63)–(66). We construct the maps
on representatives over the coefficient ring, in particular over a group ring.
-/

namespace New.OddPart.RitterWeiss

open LinearMap

variable {R L₀ L₁ G₀ G₁ : Type*} [Ring R]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]

/-- Comparison of the local two-term complex with the global one (DKSW (61)). -/
structure TateSquare (R L₀ L₁ G₀ G₁ : Type*) [Ring R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁] where
  /-- Local differential. -/
  loc : L₀ →ₗ[R] L₁
  /-- Global differential. -/
  glob : G₀ →ₗ[R] G₁
  /-- Comparison in degree zero. -/
  v : L₀ →ₗ[R] G₀
  /-- Comparison in degree one. -/
  b : L₁ →ₗ[R] G₁
  /-- The comparison is a chain map. -/
  comm (x : L₀) : b (loc x) = glob (v x)

variable (P : TateSquare R L₀ L₁ G₀ G₁)

/-- Degree-one cocycles of the shifted cone, written as compatible pairs. -/
def cycles : Submodule R (L₁ × G₀) :=
  ker ((P.b.comp (fst R L₁ G₀)) - (P.glob.comp (snd R L₁ G₀)))

theorem mem_cycles (x : L₁ × G₀) : x ∈ cycles P ↔ P.b x.1 = P.glob x.2 :=
  sub_eq_zero

/-- The local degree-zero term gives the boundaries. -/
def boundary : L₀ →ₗ[R] cycles P :=
  (P.loc.prod P.v).codRestrict _ fun x ↦ (mem_cycles P _).2 (P.comm x)

/-- First cohomology of the shifted cone (DKSW (63)). -/
abbrev Nabla := cycles P ⧸ range (boundary P)

/-- The comparison on kernels, whose cokernel gives the left term of (65). -/
def onKernels : ker P.loc →ₗ[R] ker P.glob :=
  (P.v.comp (ker P.loc).subtype).codRestrict _ fun x ↦ by
    change P.glob (P.v x) = 0
    rw [← P.comm, show P.loc x = 0 from x.property, map_zero]

/-- The comparison on cokernels, whose kernel gives the right term of (65). -/
def onCokernels : (L₁ ⧸ range P.loc) →ₗ[R] (G₁ ⧸ range P.glob) :=
  (range P.loc).mapQ (range P.glob) P.b <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨P.v x, (P.comm x).symm⟩

/-- A global cycle gives a class represented by a pair with zero local component. -/
def globalCycle : ker P.glob →ₗ[R] cycles P :=
  ((0 : ker P.glob →ₗ[R] L₁).prod (ker P.glob).subtype).codRestrict _ fun y ↦
    (mem_cycles P _).2 <| by change P.b 0 = P.glob y; rw [map_zero]; exact y.property.symm

theorem globalCycle_mem_boundary (y : ker P.glob) :
    globalCycle P y ∈ range (boundary P) ↔ y ∈ range (onKernels P) := by
  constructor
  · rintro ⟨x, hx⟩
    have hloc : P.loc x = 0 := congrArg (fun z : cycles P ↦ z.val.1) hx
    exact ⟨⟨x, hloc⟩, Subtype.ext (congrArg (fun z : cycles P ↦ z.val.2) hx)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, Subtype.ext (Prod.ext x.property rfl)⟩

/-- The class injection in DKSW (65), before taking minus parts. -/
def classInclusion : (ker P.glob ⧸ range (onKernels P)) →ₗ[R] Nabla P :=
  (range (onKernels P)).liftQ ((range (boundary P)).mkQ.comp (globalCycle P)) fun y hy ↦
    (Submodule.Quotient.mk_eq_zero _).2 ((globalCycle_mem_boundary P y).2 hy)

theorem classInclusion_injective : Function.Injective (classInclusion P) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.ker_liftQ_eq_bot
  intro y hy
  exact (globalCycle_mem_boundary P y).1 ((Submodule.Quotient.mk_eq_zero _).1 hy)

/-- The local component of a compatible pair, modulo local boundaries. -/
def placeOfCycle : cycles P →ₗ[R] ker (onCokernels P) :=
  ((range P.loc).mkQ.comp ((fst R L₁ G₀).comp (cycles P).subtype)).codRestrict _ fun z ↦
    (Submodule.Quotient.mk_eq_zero _).2 ⟨z.val.2, ((mem_cycles P _).1 z.property).symm⟩

/-- Projection onto the place term of (65). -/
def placeProjection : Nabla P →ₗ[R] ker (onCokernels P) :=
  (range (boundary P)).liftQ (placeOfCycle P) <| by
    rintro _ ⟨x, rfl⟩
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)

theorem placeProjection_surjective : Function.Surjective (placeProjection P) := by
  rintro ⟨z, hz⟩
  obtain ⟨x, rfl⟩ := (range P.loc).mkQ_surjective z
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz
  exact ⟨(range (boundary P)).mkQ ⟨(x, y), (mem_cycles P _).2 hy.symm⟩, rfl⟩

/-- Exactness in the middle of (65). If the local component is a boundary,
subtract it; the remaining global component is a global cycle. -/
theorem range_classInclusion :
    range (classInclusion P) = ker (placeProjection P) := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨y, rfl⟩ := (range (onKernels P)).mkQ_surjective a
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 (zero_mem _))
  · intro hz
    obtain ⟨w, rfl⟩ := (range (boundary P)).mkQ_surjective z
    have hloc : (range P.loc).mkQ w.val.1 = 0 :=
      congrArg Subtype.val (show placeProjection P ((range (boundary P)).mkQ w) = 0 from hz)
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hloc
    have hglob : w.val.2 - P.v x ∈ ker P.glob := by
      rw [LinearMap.mem_ker, map_sub, ← P.comm, hx, (mem_cycles P _).1 w.property, sub_self]
    refine ⟨(range (onKernels P)).mkQ ⟨_, hglob⟩, ?_⟩
    apply (Submodule.Quotient.eq _).2
    refine ⟨-x, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change P.loc (-x) = 0 - w.val.1
      simp [hx]
    · change P.v (-x) = w.val.2 - P.v x - w.val.2
      simp only [map_neg]
      rw [sub_right_comm, sub_self, zero_sub]

/-- Differential between the comparison kernels in DKSW (76). -/
def kernelDifferential : ker P.v →ₗ[R] ker P.b :=
  (P.loc.comp (ker P.v).subtype).codRestrict _ fun x ↦ by
    change P.b (P.loc x) = 0
    rw [P.comm, show P.v x = 0 from x.property, map_zero]

private def localCycle : ker P.b →ₗ[R] cycles P :=
  ((ker P.b).subtype.prod (0 : ker P.b →ₗ[R] G₀)).codRestrict _ fun x ↦
    (mem_cycles P _).2 <| by change P.b x = P.glob 0; rw [map_zero]; exact x.property

private theorem localCycle_mem_boundary (z : ker P.b) :
    localCycle P z ∈ range (boundary P) ↔ z ∈ range (kernelDifferential P) := by
  constructor
  · rintro ⟨x, hx⟩
    have hv : P.v x = 0 := congrArg (fun w : cycles P ↦ w.val.2) hx
    exact ⟨⟨x, hv⟩, Subtype.ext (congrArg (fun w : cycles P ↦ w.val.1) hx)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, Subtype.ext (Prod.ext rfl x.property)⟩

/-- The natural map from the cokernel of the differential on the comparison
kernels to degree-one cohomology. -/
def fromKernelCokernel : (ker P.b ⧸ range (kernelDifferential P)) →ₗ[R] Nabla P :=
  (range (kernelDifferential P)).liftQ ((range (boundary P)).mkQ.comp (localCycle P))
    fun z hz ↦ (Submodule.Quotient.mk_eq_zero _).2 ((localCycle_mem_boundary P z).2 hz)

theorem fromKernelCokernel_injective : Function.Injective (fromKernelCokernel P) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.ker_liftQ_eq_bot
  intro z hz
  exact (localCycle_mem_boundary P z).1 ((Submodule.Quotient.mk_eq_zero _).1 hz)

theorem fromKernelCokernel_surjective (hv : Function.Surjective P.v) :
    Function.Surjective (fromKernelCokernel P) := by
  intro t
  obtain ⟨w, rfl⟩ := (range (boundary P)).mkQ_surjective t
  obtain ⟨x, hx⟩ := hv w.val.2
  have hb : w.val.1 - P.loc x ∈ ker P.b := by
    rw [LinearMap.mem_ker, map_sub, P.comm, hx, (mem_cycles P _).1 w.property, sub_self]
  refine ⟨(range (kernelDifferential P)).mkQ ⟨_, hb⟩, ?_⟩
  apply (Submodule.Quotient.eq _).2
  refine ⟨-x, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change P.loc (-x) = w.val.1 - P.loc x - w.val.1
    rw [map_neg, sub_right_comm, sub_self, zero_sub]
  · change P.v (-x) = 0 - w.val.2
    simp [hx]

/-- With enough auxiliary places to make the degree-zero comparison surjective,
the native differential on the comparison kernels presents the same module.
This is the module identification used before the projectivity and rank
arguments of DKSW §4.5. -/
noncomputable def kernelCokernelEquiv (hv : Function.Surjective P.v) :
    (ker P.b ⧸ range (kernelDifferential P)) ≃ₗ[R] Nabla P :=
  LinearEquiv.ofBijective (fromKernelCokernel P)
    ⟨fromKernelCokernel_injective P, fromKernelCokernel_surjective P hv⟩

end New.OddPart.RitterWeiss
