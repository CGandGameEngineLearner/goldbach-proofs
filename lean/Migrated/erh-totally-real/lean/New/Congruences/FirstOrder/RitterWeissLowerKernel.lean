import New.Congruences.FirstOrder.RitterWeissLocalGlobal
import Lib.General.Algebra.FittingIdealDual
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The lower comparison kernel in the Ritter–Weiss presentation

The lower map at a place is the canonical isomorphism from the induced
regular representation of its decomposition group to the regular representation
of the global group. Choosing one place orbit therefore gives the lower
kernel an integral group-ring basis indexed by all the other orbits.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open CategoryTheory LinearMap
open scoped MonoidAlgebra

variable {D : Type} [Group D] (T : Subgroup D)

private abbrev regularInduced := Rep.ind T.subtype (Rep.leftRegular ℤ T)

private abbrev regularLift : regularInduced T ⟶ Rep.leftRegular ℤ D :=
  ((Rep.indResAdjunction ℤ T.subtype).homEquiv _ _).symm (Rep.ofHom (regularMap T.subtype))

private abbrev generator : regularInduced T :=
  Representation.IndV.mk T.subtype (Representation.leftRegular ℤ T) 1 (.single 1 1)

private theorem regularLift_generator :
    (regularLift T).hom (generator T) = MonoidAlgebra.single (1 : D) 1 := by
  rw [generator, inductionLift_mk]
  change (Representation.leftRegular ℤ D) 1⁻¹
    (MonoidAlgebra.mapDomain T.subtype (MonoidAlgebra.single 1 1)) = _
  simp

/-- The actual bottom map in the induced Tate comparison, as an isomorphism
over the integral group ring. -/
def inducedRegularEquiv : (regularInduced T).ρ.asModule ≃ₗ[ℤ[D]]
    (Representation.leftRegular ℤ D).asModule := by
  let f := regularLift T
  let g := (Rep.leftRegularHomEquiv (regularInduced T)).symm (generator T)
  have hg : g.hom (MonoidAlgebra.single (1 : D) 1) = generator T := by
    rw [Rep.leftRegularHomEquiv_symm_single, map_one, one_apply_eq_self]
  have hfg : f ≫ g = 𝟙 _ := by
    apply ((Rep.indResAdjunction ℤ T.subtype).homEquiv _ _).injective
    apply (Rep.leftRegularHomEquiv _).injective
    change g.hom (f.hom (generator T)) = generator T
    rw [show f.hom (generator T) = _ from regularLift_generator T, hg]
  have hgf : g ≫ f = 𝟙 _ := by
    apply (Rep.leftRegularHomEquiv _).injective
    change f.hom (g.hom (MonoidAlgebra.single (1 : D) 1)) = _
    rw [hg]
    exact regularLift_generator T
  exact LinearEquiv.ofLinearMap (groupLinear f) (groupLinear g)
    (LinearMap.ext fun x ↦ congrArg (fun k ↦ (k : Rep.leftRegular ℤ D ⟶ _).hom x) hgf)
    (LinearMap.ext fun x ↦ congrArg (fun k ↦ (k : regularInduced T ⟶ _).hom x) hfg)

section Sum

variable {R J W : Type*} [Ring R] [Fintype J] [AddCommGroup W] [Module R W]
  {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
  (e : ∀ j, A j ≃ₗ[R] W) (j₀ : J)

/-- Delete the distinguished coordinate of a tuple whose images sum to zero.
The deleted coordinate is uniquely determined by all the others. -/
def kerSumLocalEquiv : ker (sumLocal fun j ↦ (e j).toLinearMap) ≃ₗ[R]
    ({j : J // j ≠ j₀} → W) := by
  classical
  let proj : ker (sumLocal fun j ↦ (e j).toLinearMap) →ₗ[R] ({j : J // j ≠ j₀} → W) :=
    (LinearMap.pi fun j ↦ (e j.val).toLinearMap ∘ₗ LinearMap.proj j.val) ∘ₗ (ker _).subtype
  apply LinearEquiv.ofBijective proj
  constructor
  · intro x y h
    have hrest (j : J) (hj : j ≠ j₀) : e j (x.val j) = e j (y.val j) :=
      congrFun h ⟨j, hj⟩
    have hzero (z : ker (sumLocal fun j ↦ (e j).toLinearMap)) :
        e j₀ (z.val j₀) + ∑ j : {j : J // j ≠ j₀}, e j.val (z.val j.val) = 0 := by
      simpa only [mem_ker, sumLocal_apply, LinearEquiv.coe_coe,
        Fintype.sum_eq_add_sum_subtype_ne _ j₀] using z.property
    apply Subtype.ext
    funext j
    apply (e j).injective
    by_cases hj : j = j₀
    · subst j
      apply add_right_cancel (b := ∑ i : {j : J // j ≠ j₀}, e i.val (y.val i.val))
      calc
        _ = 0 := by
          have heq : (∑ i : {j : J // j ≠ j₀}, e i.val (x.val i.val)) =
              ∑ i : {j : J // j ≠ j₀}, e i.val (y.val i.val) :=
            Finset.sum_congr rfl fun i _ ↦ hrest i.val i.property
          rw [← heq]
          exact hzero x
        _ = _ := (hzero y).symm
    · exact hrest j hj
  · intro y
    let x (j : J) : A j := (e j).symm (if hj : j = j₀ then -∑ i, y i else y ⟨j, hj⟩)
    have hx : x ∈ ker (sumLocal fun j ↦ (e j).toLinearMap) := by
      rw [mem_ker, sumLocal_apply, Fintype.sum_eq_add_sum_subtype_ne _ j₀]
      have hrest (i : {j : J // j ≠ j₀}) : e i.val (x i.val) = y i := by simp [x, i.property]
      have hfirst : e j₀ (x j₀) = -∑ i, y i := by simp [x]
      simp only [LinearEquiv.coe_coe, hrest, hfirst, neg_add_cancel]
    refine ⟨⟨x, hx⟩, funext fun j ↦ ?_⟩
    change e j.val (x j.val) = y j
    simp [x, j.property]

/-- A summand at one orbit splits the bottom map. -/
theorem sumLocal_splits (j₀ : J) : ∃ s : W →ₗ[R] (∀ j, A j),
    Function.RightInverse s (sumLocal fun j ↦ (e j).toLinearMap) := by
  classical
  refine ⟨LinearMap.single R A j₀ ∘ₗ (e j₀).symm.toLinearMap, fun w ↦ ?_⟩
  rw [sumLocal_apply]
  change ∑ j, (e j).toLinearMap (Pi.single j₀ ((e j₀).symm w) j) = w
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero]
  · simp

end Sum

section BaseChange

open scoped TensorProduct
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (A : Type*) [CommRing A] [Algebra R A] (f : M →ₗ[R] N)

/-- For a split surjection the kernel commutes with every coefficient change,
including a quotient of the dyadic group ring. The forward map is induced by
the inclusion of the integral kernel. -/
def splitKerBaseChange (s : N →ₗ[R] M) (hs : Function.RightInverse s f) :
    A ⊗[R] ker f ≃ₗ[A] ker (f.baseChange A) := by
  let i := (ker f).subtype
  have he : Function.Exact (i.baseChange A) (f.baseChange A) :=
    lTensor_exact A f.exact_subtype_ker_map hs.surjective
  let r := (LinearMap.id - s ∘ₗ f).codRestrict (ker f) fun x ↦ by
    change f (x - s (f x)) = 0
    rw [map_sub, hs, sub_self]
  have hri : r ∘ₗ i = .id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change x.val - s (f x.val) = x.val
    rw [show f x.val = 0 from x.property, map_zero, sub_zero]
  have hri' : r.baseChange A ∘ₗ i.baseChange A = .id := by
    rw [← LinearMap.baseChange_comp, hri, LinearMap.baseChange_id]
  refine LinearEquiv.ofBijective ((i.baseChange A).codRestrict _ he.apply_apply_eq_zero) ⟨?_, ?_⟩
  · intro x y hxy
    have hl : Function.LeftInverse (r.baseChange A) (i.baseChange A) :=
      fun z ↦ LinearMap.congr_fun hri' z
    exact hl.injective (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x, hx⟩ := (he y.val).1 y.property
    exact ⟨x, Subtype.ext hx⟩

end BaseChange

section Local

variable [Fintype D] [TopologicalSpace D] {C : Type} [AddCommGroup C]
  [TopologicalSpace C] [DiscreteTopology C] {σ : Representation ℤ D C} (F : New.Z2 σ)
  {J : Type} [Fintype J] (S : J → Subgroup D) [∀ j, Fintype (S j)]
  {P : J → Type} [∀ j, AddCommGroup (P j)] [∀ j, TopologicalSpace (P j)] [∀ j, DiscreteTopology (P j)]
  {τ : ∀ j, Representation ℤ (S j) (P j)} (p : ∀ j, New.Z2 (τ j))
  (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))
  (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (v j))
  {U : Type} [AddCommGroup U] [Module ℤ[D] U] (u : U →ₗ[ℤ[D]] σ.asModule)

private abbrev lowerTerm (j : J) := (regularInduced (S j)).ρ.asModule
private abbrev upperTerm (j : J) := (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule

local instance : ∀ j, AddCommGroup (lowerTerm S j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[D] (lowerTerm S j) := fun _ ↦ inferInstance
local instance : ∀ j, AddCommGroup (upperTerm S p j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[D] (upperTerm S p j) := fun _ ↦ inferInstance

/-- Surjectivity, with a linear splitting, for the lower comparison of the
actual local-global square. -/
theorem lowerComparison_splits (j₀ : J) :
    ∃ s : (Representation.leftRegular ℤ D).asModule →ₗ[ℤ[D]] (∀ j, lowerTerm S j),
      Function.RightInverse s (localGlobalSquare F S p v h u).b := by
  obtain ⟨s, hs⟩ := sumLocal_splits (R := ℤ[D]) (A := lowerTerm S)
    (fun j ↦ inducedRegularEquiv (S j)) j₀
  exact ⟨s, hs⟩

/-- Integral basis of the actual lower comparison kernel, with one basis
vector for each orbit other than the chosen one. -/
def lowerKernelBasis (j₀ : J) :
    Module.Basis {j : J // j ≠ j₀} ℤ[D] (ker (localGlobalSquare F S p v h u).b) := by
  classical
  let e := kerSumLocalEquiv (R := ℤ[D]) (A := lowerTerm S) (W := (Representation.leftRegular ℤ D).asModule)
    (fun j ↦ inducedRegularEquiv (S j)) j₀
  let r := Representation.ofMulActionSelfAsModuleEquiv (k := ℤ) (G := D)
  exact (Pi.basisFun ℤ[D] _).map (e.trans (LinearEquiv.piCongrRight fun _ ↦ r)).symm

end Local

section Commutative

variable {D : Type} [CommGroup D] [Fintype D] [TopologicalSpace D] {C : Type} [AddCommGroup C]
  [TopologicalSpace C] [DiscreteTopology C] {σ : Representation ℤ D C} (F : New.Z2 σ)
  {J : Type} [Fintype J] (S : J → Subgroup D) [∀ j, Fintype (S j)]
  {P : J → Type} [∀ j, AddCommGroup (P j)] [∀ j, TopologicalSpace (P j)] [∀ j, DiscreteTopology (P j)]
  {τ : ∀ j, Representation ℤ (S j) (P j)} (p : ∀ j, New.Z2 (τ j))
  (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))
  (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (v j))
  {U : Type} [AddCommGroup U] [Module ℤ[D] U] (u : U →ₗ[ℤ[D]] σ.asModule)

local instance : ∀ j, AddCommGroup (lowerTerm S j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[D] (lowerTerm S j) := fun _ ↦ inferInstance
local instance : ∀ j, AddCommGroup (upperTerm S p j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[D] (upperTerm S p j) := fun _ ↦ inferInstance

/-- The lower kernel after extension of scalars has the same orbit-indexed
basis. This also applies to nonflat minus and character quotient rings. -/
def lowerKernelBasisBaseChange (A : Type) [CommRing A] [Algebra ℤ[D] A]
    (j₀ : J) : Module.Basis {j : J // j ≠ j₀} A (ker ((localGlobalSquare F S p v h u).b.baseChange A)) := by
  let hs := lowerComparison_splits F S p v h u j₀
  exact ((lowerKernelBasis F S p v h u j₀).baseChange A).map (splitKerBaseChange A _ hs.choose hs.choose_spec)

open scoped TensorProduct
open New.Selmer

/-- The determinant presentation after any coefficient change, with the lower
basis constructed from the actual local square. The upper basis is required
only after coefficient change. Tensor right exactness identifies the presented
module with the scalar extension of the integral cone. -/
theorem fitt_nabla_baseChange_of_upperBasis (A : Type) [CommRing A] [Algebra ℤ[D] A]
    (j₀ : J) [DecidableEq J] (hv : Function.Surjective (localGlobalSquare F S p v h u).v)
    (V : Module.Basis {j : J // j ≠ j₀} A (A ⊗[ℤ[D]] ker (localGlobalSquare F S p v h u).v)) :
    let Q := localGlobalSquare F S p v h u
    let B := lowerKernelBasis F S p v h u j₀
    letI : Module.Finite ℤ[D] (ker Q.b) := Module.Finite.of_basis B
    letI : Module.Finite ℤ[D] (Nabla Q) := Module.Finite.of_surjective (fromKernelCokernel Q)
      (fromKernelCokernel_surjective Q hv)
    fitt A (A ⊗[ℤ[D]] Nabla Q) =
      Ideal.span {(toMatrix V (B.baseChange A) ((kernelDifferential Q).baseChange A)).det} := by
  let Q := localGlobalSquare F S p v h u
  let B := lowerKernelBasis F S p v h u j₀
  let : Module.Finite ℤ[D] (ker Q.b) := Module.Finite.of_basis B
  let : Module.Finite ℤ[D] (Nabla Q) := Module.Finite.of_surjective (fromKernelCokernel Q)
    (fromKernelCokernel_surjective Q hv)
  let d := kernelDifferential Q
  let q := (kernelCokernelEquiv Q hv).toLinearMap ∘ₗ (range d).mkQ
  have hq : Function.Surjective q := (kernelCokernelEquiv Q hv).surjective.comp (range d).mkQ_surjective
  have he : Function.Exact d q := LinearEquiv.postcomp_exact_iff_exact.2 d.exact_map_mkQ_range
  have heA : Function.Exact (d.baseChange A) (q.baseChange A) := lTensor_exact A he hq
  let W := B.baseChange A
  let M := toMatrix V W (d.baseChange A)
  let q' := q.baseChange A ∘ₗ W.equivFun.symm.toLinearMap
  have heM : Function.Exact M.toLin' q' := by
    apply Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := V.equivFun) (e₂ := W.equivFun)
      (e₃ := LinearEquiv.refl A _) _ _ heA
    · exact LinearMap.ext fun x ↦ (d.baseChange A).toMatrix_mulVec_repr V W x
    · exact LinearMap.ext fun x ↦ congrArg (q.baseChange A) (W.equivFun.symm_apply_apply x)
  have hq' : Function.Surjective q' := (LinearMap.lTensor_surjective A hq).comp W.equivFun.symm.surjective
  exact (fitt_eq_of_linearEquiv (heM.linearEquivOfSurjective hq')).symm.trans (fitt_quotient_range_toLin' M)

end Commutative

end New.OddPart.RitterWeiss.Tate
