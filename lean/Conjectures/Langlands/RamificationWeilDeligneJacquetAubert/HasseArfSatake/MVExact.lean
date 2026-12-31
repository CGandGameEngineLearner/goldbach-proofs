
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.MVFiber
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Categorical exactness
We detect a failure of exactness at weight μ by two graded arrows
from and to a pure line. Their composite would be nonzero, whereas
exactness of the source short complex forces it to vanish. This proves
preservation of categorical exactness without assuming that the given
sequence splits or that the underlying vector spaces are already exact. -/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.MV

open scoped DirectSum TensorProduct
open Classical


open scoped MV

variable {Λ : Type*} {K : Type*} [Field K] {X Y Z : Obj Λ} {μ : Λ}

def nullHom (K : Type*) [Field K] (X Y : Obj Λ) : Hom K X Y :=
  ⟨0, fun _ _ _ => rfl⟩

theorem Hmap_null : Hmap (nullHom K X Y) = 0 := Matrix.mulVecLin_zero

theorem Fmap_null (μ : Λ) : Fmap (nullHom K X Y) μ = 0 := Matrix.mulVecLin_zero

def line (μ : Λ) : Obj Λ := ⟨Unit, inferInstance, fun _ => μ⟩

def injectWeight (X : Obj Λ) (μ : Λ) : F K X μ →ₗ[K] H K X :=
  (decomposition K X).symm.toLinearMap ∘ₗ DirectSum.lof K Λ (F K X) μ

theorem decomposition_inject (x : F K X μ) :
    decomposition K X (injectWeight X μ x) = DirectSum.lof K Λ (F K X) μ x :=
  (decomposition K X).apply_symm_apply _

theorem project_inject (x : F K X μ) : project K X μ (injectWeight X μ x) = x := by
  rw [← decomposition_apply, decomposition_inject]; simp

theorem inject_off (x : F K X μ) (i : X.I) (hi : X.wt i ≠ μ) :
    injectWeight X μ x i = 0 := by
  change decomposition K X (injectWeight X μ x) (X.wt i) ⟨i,rfl⟩ = 0
  rw [decomposition_inject]
  simp [DirectSum.lof_eq_of, DirectSum.of_apply, Ne.symm hi]

theorem inject_natural (f : Hom K X Y) (x : F K X μ) :
    Hmap f (injectWeight X μ x) = injectWeight Y μ (Fmap f μ x) := by
  apply (decomposition K Y).injective
  rw [decomposition_natural, decomposition_inject, decomposition_inject, DirectSum.lmap_lof]

def point (x : F K X μ) : Hom K (line μ) X where
  mat := Matrix.of fun i _ => injectWeight X μ x i
  grade i _ h := inject_off x i h

theorem Hmap_point (x : F K X μ) (v : H K (line μ)) :
    Hmap (point x) v = v () • injectWeight X μ x := by
  funext i
  change ∑ j : Unit, injectWeight X μ x i * v j = v () * injectWeight X μ x i
  simp [mul_comm]

def row (φ : Module.Dual K (F K X μ)) : H K X →ₗ[K] H K (line μ) :=
  LinearMap.pi fun _ => φ ∘ₗ project K X μ

def covector (φ : Module.Dual K (F K X μ)) : Hom K X (line μ) where
  mat := LinearMap.toMatrix' (row φ)
  grade j i h := by
    rw [LinearMap.toMatrix'_apply]
    have e : project K X μ (Pi.single i 1) = 0 := by
      funext k
      exact Pi.single_eq_of_ne (show k.val ≠ i from fun hik =>
        h (k.property.symm.trans (congrArg X.wt hik))) _
    change φ (project K X μ _) = 0
    rw [e, map_zero]

theorem Hmap_covector (φ : Module.Dual K (F K X μ)) (v : H K X) (j : (line μ).I) :
    Hmap (covector φ) v j = φ (project K X μ v) := by
  have e : Hmap (covector φ) = row φ := Matrix.toLin'_toMatrix' _
  rw [e]
  rfl

theorem point_kernel (g : Hom K Y Z) (y : F K Y μ) (hy : Fmap g μ y = 0) :
    comp g (point y) = nullHom K (line μ) Z := by
  apply faithful
  rw [Hmap_comp, Hmap_null]
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply, Hmap_point, map_smul, inject_natural, hy, map_zero, smul_zero]
  rfl

theorem covector_annihilates (f : Hom K X Y) (φ : Module.Dual K (F K Y μ))
    (h : (LinearMap.range (Fmap f μ)).map φ = ⊥) :
    comp (covector φ) f = nullHom K X (line μ) := by
  apply faithful
  rw [Hmap_comp, Hmap_null]
  apply LinearMap.ext
  intro v
  funext i
  rw [LinearMap.comp_apply, Hmap_covector, project_natural]
  exact Submodule.mem_bot K |>.mp (h ▸ Submodule.mem_map_of_mem
    (LinearMap.mem_range_self (Fmap f μ) (project K X μ v)))

theorem test_exact (f : Hom K X Y) (g : Hom K Y Z)
    (hz : comp g f = nullHom K X Z)
    (ht : ∀ (a : Hom K (line μ) Y) (b : Hom K Y (line μ)),
      comp g a = nullHom K (line μ) Z → comp b f = nullHom K X (line μ) →
      comp b a = nullHom K (line μ) (line μ)) :
    Function.Exact (Fmap f μ) (Fmap g μ) := by
  intro y
  constructor
  · intro hy
    by_contra he
    obtain ⟨φ,hφ,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show y ∉ LinearMap.range (Fmap f μ) from he) inferInstance
    have e := congrArg Hmap (ht (point y) (covector φ)
      (point_kernel g y hy) (covector_annihilates f φ hf))
    rw [Hmap_comp, Hmap_null] at e
    have ev := DFunLike.congr_fun e (fun _ => 1)
    rw [LinearMap.comp_apply, Hmap_point, one_smul] at ev
    apply hφ
    have ev' := (Hmap_covector φ (injectWeight Y μ y) ()).symm.trans (congrFun ev ())
    rw [project_inject] at ev'
    exact ev'
  · rintro ⟨x,rfl⟩
    rw [← LinearMap.comp_apply, ← Fmap_comp, hz, Fmap_null]
    rfl

theorem comp_null (f : Hom K X Y) :
    comp (nullHom K Y Z) f = nullHom K X Z := Hom.ext (Matrix.zero_mul f.mat)

theorem null_comp (f : Hom K Y Z) :
    comp f (nullHom K X Y) = nullHom K X Z := Hom.ext (Matrix.mul_zero f.mat)

open CategoryTheory CategoryTheory.Limits

open scoped MV

variable (K) [AddCommGroup Λ] (d : Λ →+ ℤ)

scoped instance zeros : HasZeroMorphisms (Graded K d) where
  zero X Y := ⟨nullHom K X Y⟩
  comp_zero f _ := comp_null f
  zero_comp _ {_ _} f := null_comp f

open scoped MV

scoped instance total_zero : (total K d).PreservesZeroMorphisms where
  map_zero _ _ := ModuleCat.hom_ext Hmap_null

scoped instance weight_zero (μ : Λ) : (weight K d μ).PreservesZeroMorphisms where
  map_zero _ _ := ModuleCat.hom_ext (Fmap_null μ)

open scoped MV

variable {K d}

theorem weight_exact (S : ShortComplex (Graded K d)) (hs : S.Exact) (μ : Λ) :
    (S.map (weight K d μ)).Exact := by
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  apply test_exact (μ := μ) S.f S.g S.zero
  intro a b ha hb
  exact hs.comp_eq_zero (X := (line μ : Graded K d)) (Y := (line μ : Graded K d))
    (a := a) ha (b := b) hb

theorem total_exact (S : ShortComplex (Graded K d)) (hs : S.Exact) :
    (S.map (total K d)).Exact := by
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  apply (exactness K d S.f S.g).mpr
  intro μ
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (weight_exact S hs μ)

end LanglandsGaloisGeo.HasseArfSatake.MV
