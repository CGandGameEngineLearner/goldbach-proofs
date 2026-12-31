
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # MV weight functors in finite based graded vector spaces
The coweight set can be infinite. Only each individual cohomology basis is finite.
A stratum has a distinguished top vector and an arbitrary lower-weight basis.
Morphisms are block matrices. Exactness on graded objects is equivalent to
exactness on the underlying vector spaces, in both directions. -/


noncomputable section


namespace LanglandsGaloisGeo.HasseArfSatake.MV

open scoped DirectSum TensorProduct
open Classical

/-- A finite basis labelled by coweights, with arbitrary multiplicities. -/
structure Obj (Λ : Type*) where
  I : Type
  enum : Fintype I
  wt : I → Λ

scoped instance instFintypeObj {Λ : Type*} (X : Obj Λ) : Fintype X.I := X.enum

variable {Λ : Type*} (K : Type*) [Field K]

abbrev Obj.fiber (X : Obj Λ) (μ : Λ) := {i : X.I // X.wt i = μ}

abbrev H (X : Obj Λ) := X.I → K
abbrev F (X : Obj Λ) (μ : Λ) := X.fiber μ → K

theorem finite_H (X : Obj Λ) : FiniteDimensional K (H K X) := inferInstance
theorem finite_F (X : Obj Λ) (μ : Λ) : FiniteDimensional K (F K X μ) := inferInstance

/-- Partition coordinates into fibers of any map to a set of labels.
The equivalence does not require a finite set of labels. -/
def partition {I : Type*} [Fintype I] {J : Λ → Type*} [∀ μ, Fintype (J μ)]
    (e : (Σ μ, J μ) ≃ I) :
    (I → K) ≃ₗ[K] ⨁ μ, (J μ → K) := by
  letI : Fintype (Σ μ, J μ) := Fintype.ofEquiv I e.symm
  exact LinearEquiv.funCongrLeft K K e ≪≫ₗ
    (DirectSum.linearEquivFunOnFintype K _ (fun _ => K)).symm ≪≫ₗ
    DirectSum.sigmaLcurryEquiv K (δ := fun _ _ => K) ≪≫ₗ
    DirectSum.congrLinearEquiv (fun μ => DirectSum.linearEquivFunOnFintype K (J μ) (fun _ => K))

theorem partition_apply {I : Type*} [Fintype I] {J : Λ → Type*} [∀ μ, Fintype (J μ)]
    (e : (Σ μ, J μ) ≃ I) (v : I → K) (μ : Λ) (i : J μ) :
    partition K e v μ i = v (e ⟨μ,i⟩) := rfl

/-- Total cohomology as the genuine external direct sum of all weights. -/
def decomposition (X : Obj Λ) : H K X ≃ₗ[K] ⨁ μ, F K X μ :=
  partition K (Equiv.sigmaFiberEquiv X.wt)

def project (X : Obj Λ) (μ : Λ) : H K X →ₗ[K] F K X μ :=
  LinearMap.funLeft K K Subtype.val

theorem decomposition_apply (X : Obj Λ) (v : H K X) (μ : Λ) :
    decomposition K X v μ = project K X μ v := rfl

/-- Data on the lower strata of an IC stalk. The parameter lam ranges over any
dominant indexing set with coweight map `highest`. -/
structure Stratum {D : Type*} (highest : D → Λ) (leDom : Λ → Λ → Prop) (lam : D) where
  lower : Obj Λ
  below : ∀ i, leDom (lower.wt i) (highest lam)
  strict : ∀ i, lower.wt i ≠ highest lam

variable {D : Type*} {highest : D → Λ} {leDom : Λ → Λ → Prop} {lam : D}

def IC (S : Stratum highest leDom lam) : Obj Λ where
  I := Option S.lower.I
  enum := inferInstance
  wt := fun i => i.elim (highest lam) S.lower.wt

omit [Field K] in
theorem IC_support (S : Stratum highest leDom lam) (hrefl : ∀ μ, leDom μ μ)
    (μ : Λ) (h : Nontrivial (F K (IC S) μ)) : leDom μ (highest lam) := by
  obtain ⟨u,v,huv⟩ := h
  obtain ⟨⟨i, hi⟩, _⟩ := Function.ne_iff.mp huv
  subst μ
  cases i with
  | none => exact hrefl _
  | some i => exact S.below i

theorem IC_top (S : Stratum highest leDom lam) :
    Module.finrank K (F K (IC S) (highest lam)) = 1 := by
  rw [Module.finrank_pi, Fintype.card_eq_one_iff]
  refine ⟨⟨none, rfl⟩, ?_⟩
  rintro ⟨(_ | i), hi⟩
  · rfl
  · exact (S.strict i hi).elim

/-- Weight-preserving matrices, with the target indexing rows. -/
structure Hom (X Y : Obj Λ) where
  mat : Matrix Y.I X.I K
  grade : ∀ j i, Y.wt j ≠ X.wt i → mat j i = 0

variable {K} {X Y Z T : Obj Λ}

theorem Hom.ext {f g : Hom K X Y} (e : f.mat = g.mat) : f = g := by
  cases f; cases g; congr

variable (K X) in
def ident : Hom K X X where
  mat := 1
  grade _ _ h := Matrix.one_apply_ne (fun he => h (congrArg X.wt he))

def comp (g : Hom K Y Z) (f : Hom K X Y) : Hom K X Z where
  mat := g.mat * f.mat
  grade k i h := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases e : Z.wt k = Y.wt j
    · rw [f.grade j i (e ▸ h), mul_zero]
    · rw [g.grade k j e, zero_mul]

theorem comp_ident (f : Hom K X Y) : comp f (ident K X) = f := Hom.ext (Matrix.mul_one _)
theorem ident_comp (f : Hom K X Y) : comp (ident K Y) f = f := Hom.ext (Matrix.one_mul _)

theorem comp_assoc (h : Hom K Z T) (g : Hom K Y Z) (f : Hom K X Y) :
    comp (comp h g) f = comp h (comp g f) := Hom.ext (Matrix.mul_assoc ..)

def Hmap (f : Hom K X Y) : H K X →ₗ[K] H K Y := f.mat.mulVecLin

theorem Hmap_ident : Hmap (ident K X) = LinearMap.id := Matrix.mulVecLin_one

theorem Hmap_comp (g : Hom K Y Z) (f : Hom K X Y) :
    Hmap (comp g f) = Hmap g ∘ₗ Hmap f := Matrix.mulVecLin_mul ..

theorem faithful : Function.Injective (@Hmap Λ K _ X Y) :=
  fun _ _ h => Hom.ext (Matrix.toLin'.injective h)

/-- The μ-weight functor on morphisms takes a single diagonal block. -/
def Fmap (f : Hom K X Y) (μ : Λ) : F K X μ →ₗ[K] F K Y μ :=
  (f.mat.submatrix Subtype.val Subtype.val).mulVecLin

theorem project_natural (f : Hom K X Y) (μ : Λ) (v : H K X) :
    project K Y μ (Hmap f v) = Fmap f μ (project K X μ v) := by
  funext j
  change (∑ i, f.mat j.val i * v i) = ∑ i : X.fiber μ, f.mat j.val i.val * v i.val
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => X.wt i = μ)]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i _ => ?_)
  rw [f.grade _ _ (fun h => i.property (h.symm.trans j.property)), zero_mul]

theorem decomposition_natural (f : Hom K X Y) (v : H K X) :
    decomposition K Y (Hmap f v) = DirectSum.lmap (Fmap f) (decomposition K X v) := by
  ext μ
  exact congrFun (project_natural f μ v) _

theorem project_surjective (X : Obj Λ) (μ : Λ) : Function.Surjective (project K X μ) := by
  intro x
  obtain ⟨v,h⟩ := (decomposition K X).surjective (DirectSum.lof K Λ (F K X) μ x)
  exact ⟨v, by rw [← decomposition_apply, h]; simp⟩

theorem Fmap_ident (μ : Λ) : Fmap (ident K X) μ = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := project_surjective X μ x
  rw [← project_natural, Hmap_ident]; rfl

theorem Fmap_comp (g : Hom K Y Z) (f : Hom K X Y) (μ : Λ) :
    Fmap (comp g f) μ = Fmap g μ ∘ₗ Fmap f μ := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := project_surjective X μ x
  rw [← project_natural, Hmap_comp, LinearMap.comp_apply, project_natural, project_natural]
  rfl


/-- Exactness of each weight functor. To lift an element of its kernel,
embed it at one weight, use exactness there on H, and project the lift. -/
theorem exact_F (f : Hom K X Y) (g : Hom K Y Z) (h : Function.Exact (Hmap f) (Hmap g))
    (μ : Λ) : Function.Exact (Fmap f μ) (Fmap g μ) := by
  intro y
  constructor
  · intro hy
    obtain ⟨v,hv⟩ := (decomposition K Y).surjective (DirectSum.lof K Λ (F K Y) μ y)
    have he : Hmap g v = 0 := by
      apply (decomposition K Z).injective
      rw [decomposition_natural, hv, DirectSum.lmap_lof, hy, map_zero, map_zero]
    obtain ⟨u,hu⟩ := (h v).mp he
    exact ⟨project K X μ u, by rw [← project_natural, hu, ← decomposition_apply, hv]; simp⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := project_surjective X μ x
    rw [← project_natural, ← project_natural, (h _).mpr ⟨u,rfl⟩, map_zero]

theorem project_ext {u v : H K X}
    (h : ∀ μ, project K X μ u = project K X μ v) : u = v :=
  funext fun i => congrFun (h (X.wt i)) ⟨i,rfl⟩

/-- Conversely a graded exact sequence remains exact after forgetting the
grading. The lifts at all weights assemble because the basis is finite. -/
theorem exact_H (f : Hom K X Y) (g : Hom K Y Z)
    (h : ∀ μ, Function.Exact (Fmap f μ) (Fmap g μ)) :
    Function.Exact (Hmap f) (Hmap g) := by
  intro v
  constructor
  · intro hv
    have lifts : ∀ μ, ∃ x, Fmap f μ x = project K Y μ v := fun μ =>
      (h μ _).mp (by rw [← project_natural, hv, map_zero])
    choose x hx using lifts
    refine ⟨fun i => x (X.wt i) ⟨i,rfl⟩, project_ext fun μ => ?_⟩
    rw [project_natural, ← hx μ]
    congr 1
    funext ⟨i,e⟩
    subst μ
    rfl
  · rintro ⟨u,rfl⟩
    apply project_ext
    intro μ
    rw [project_natural, project_natural, map_zero]
    exact (h μ _).mpr ⟨_,rfl⟩

theorem exact_iff (f : Hom K X Y) (g : Hom K Y Z) :
    Function.Exact (Hmap f) (Hmap g) ↔ ∀ μ, Function.Exact (Fmap f μ) (Fmap g μ) :=
  ⟨exact_F f g, exact_H f g⟩

end LanglandsGaloisGeo.HasseArfSatake.MV

