import Lib.CM.Colmez.TangentMatrixOfPoints
import Lib.CM.Colmez.TangentMapFunctor

/-!
# The calculus of tangent matrices of homomorphisms of group schemes over `𝓞 K`

`New.Arakelov.HasTangentMatrix z z' f M` says that `M` is the matrix over `K` of the tangent map
of `f : A ⟶ B` in the coordinates `z`, `z'`; it does not mention a ring of operators. This file
gives its calculus, so that identities between homomorphisms become identities between matrices
on objects that carry different rings of operators:

* `HasTangentMatrix.comp`, `HasTangentMatrix.zero`, `HasTangentMatrix.add`,
  `HasTangentMatrix.sum`, `HasTangentMatrix.smul_id` (the action of `a` has the matrix `m a` of
  the chart), `HasTangentMatrix.id`;
* `HasTangentMatrix.unique` (two matrices of one homomorphism are equal) and
  `HasTangentMatrix.mulVec_mem_lieLattice` (the matrix of a homomorphism of the integral models
  carries the Lie lattice into the Lie lattice);
* `isAdditive_add`, `isAdditive_finsetSum`: sums of homomorphisms are homomorphisms.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField MonoidalCategory
  CartesianMonoidalCategory

section Additive

variable {S : Scheme.{0}} {A B : Over S} [AddObj A] [AddObj B]

/-- The sum of two homomorphisms is a homomorphism. -/
lemma isAdditive_add (f g : A ⟶ B) [IsAdditive f] [IsAdditive g] : IsAdditive (f + g) := by
  apply isAdditive_of_universal
  simp only [comp_add, add_comp]
  abel

/-- A finite sum of homomorphisms is a homomorphism. -/
lemma isAdditive_finsetSum {κ : Type*} (s : Finset κ) (f : κ → (A ⟶ B))
    (hf : ∀ k ∈ s, IsAdditive (f k)) : IsAdditive (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply isAdditive_of_universal
    simp [AddMonObj.comp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have := hf a (Finset.mem_insert_self a s)
    have := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    exact isAdditive_add _ _

end Additive

variable {K : Type} [Field K] [NumberField K] {A B D : Over (Spec (of (𝓞 K)))} [AddObj A]
  [AddObj B] [AddObj D] {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] {V : A.left.Opens}
  {z : ι → Γ(A.left, V)} {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')} {V'' : D.left.Opens}
  {z'' : ι'' → Γ(D.left, V'')}

/-- The tangent matrix of a composite. -/
theorem HasTangentMatrix.comp {f : A ⟶ B} [IsAdditive f] {g : B ⟶ D} {M : Matrix ι' ι K}
    {N : Matrix ι'' ι' K} (hf : HasTangentMatrix z z' f M) (hg : HasTangentMatrix z' z'' g N) :
    HasTangentMatrix z z'' (f ≫ g) (N * M) := by
  intro y hy j
  rw [← Category.assoc, hg (y ≫ f) (isInfinitesimal_comp_hom f hy) j]
  simp only [hf y hy, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

omit [Fintype ι'] in
/-- The tangent matrix of the zero homomorphism. -/
theorem HasTangentMatrix.zero : HasTangentMatrix z z' (0 : A ⟶ B) (0 : Matrix ι' ι K) := by
  intro y hy j
  rw [AddMonObj.comp_zero]
  change (PointFn.ofSection (z' j) _ (0 : Over.mk (genDualBase K) ⟶ B).1 -
    PointFn.ofSection (z' j) _ (0 : Over.mk (genDualBase K) ⟶ B).1).snd = _
  simp

section Chart

variable {O : Type} [Ring O] [ModuleObj O B] {m' : O → Matrix ι' ι' (of K)}

/-- The tangent matrix of a sum. -/
theorem HasTangentMatrix.add (hz' : IsLieChart B (genericBase K) V' z' m') {f g : A ⟶ B}
    [IsAdditive f] [IsAdditive g] {M N : Matrix ι' ι K} (hf : HasTangentMatrix z z' f M)
    (hg : HasTangentMatrix z z' g N) : HasTangentMatrix z z' (f + g) (M + N) := by
  intro y hy j
  rw [comp_add, hz'.tangentCoords_add (genDualBase_eq K) (isInfinitesimal_comp_hom f hy)
    (isInfinitesimal_comp_hom g hy), Pi.add_apply, TrivSqZeroExt.snd_add, hf y hy j, hg y hy j]
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- The tangent matrix of a finite sum. -/
theorem HasTangentMatrix.sum (hz' : IsLieChart B (genericBase K) V' z' m') {κ : Type*}
    (s : Finset κ) (f : κ → (A ⟶ B)) (hf : ∀ k ∈ s, IsAdditive (f k)) (M : κ → Matrix ι' ι K)
    (h : ∀ k ∈ s, HasTangentMatrix z z' (f k) (M k)) :
    HasTangentMatrix z z' (∑ k ∈ s, f k) (∑ k ∈ s, M k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact HasTangentMatrix.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := hf a (Finset.mem_insert_self a s)
    have := isAdditive_finsetSum s f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    exact HasTangentMatrix.add hz' (h a (Finset.mem_insert_self a s))
      (ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
        fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

end Chart

section Action

variable {O : Type} [Ring O] [ModuleObj O A] [DecidableEq ι] {m : O → Matrix ι ι (of K)}

/-- The action of `a` has the matrix `m a` of the chart. -/
theorem HasTangentMatrix.smul_id (hz : IsLieChart A (genericBase K) V z m) (a : O) :
    HasTangentMatrix z z (a • 𝟙 A) (m a) :=
  (hasTangentMatrix_iff (a • 𝟙 A) hz hz _).mpr (toMatrix'_tangentMapₗ_smul_id a hz)

end Action

section Lattice

variable {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B] [DecidableEq ι]
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}

/-- Two tangent matrices of one homomorphism are equal. -/
theorem HasTangentMatrix.unique (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m') {f : A ⟶ B} [IsAdditive f]
    {M N : Matrix ι' ι K} (hM : HasTangentMatrix z z' f M) (hN : HasTangentMatrix z z' f N) :
    M = N :=
  ((hasTangentMatrix_iff f hz hz' M).mp hM).symm.trans ((hasTangentMatrix_iff f hz hz' N).mp hN)

/-- **The tangent matrix of a homomorphism of the integral models carries the Lie lattice into
the Lie lattice.** -/
theorem HasTangentMatrix.mulVec_mem_lieLattice (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m') {f : A ⟶ B} [IsAdditive f]
    {M : Matrix ι' ι K} (hM : HasTangentMatrix z z' f M) {x : ι → K}
    (hx : x ∈ lieLattice A z) : M.mulVec x ∈ lieLattice B z' := by
  have h := map_tangentMap_lieLattice_le f hz hz' (Submodule.mem_map_of_mem hx)
  have e : tangentMapₗ f z' hz hz' (genDualBase_eq K) = Matrix.toLin' M := by
    rw [← (hasTangentMatrix_iff f hz hz' M).mp hM, Matrix.toLin'_toMatrix']
  change tangentMapₗ f z' hz hz' (genDualBase_eq K) x ∈ lieLattice B z' at h
  rwa [e] at h

end Lattice

end New.Arakelov
