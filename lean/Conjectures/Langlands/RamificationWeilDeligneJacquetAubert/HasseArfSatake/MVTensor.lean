
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.MVWeights

/-! # Convolution, the tensor structure map, and the MV tensor decomposition
Kronecker products on matrices implement convolution. We prove the linear
tensor comparison natural, first on total cohomology and then on each
fiber of coweight addition. -/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.MV

open scoped DirectSum TensorProduct
open Classical

open scoped MV
open scoped Kronecker
variable {Λ : Type*} [AddCommGroup Λ] {K : Type*} [Field K]
variable {X Y Z X' Y' Z' : Obj Λ}


abbrev star (X Y : Obj Λ) : Obj Λ where
  I := X.I × Y.I
  enum := inferInstance
  wt ij := X.wt ij.1 + Y.wt ij.2

abbrev unitObj (Λ : Type*) [Zero Λ] : Obj Λ where
  I := Unit
  enum := inferInstance
  wt _ := 0

def tensor (f : Hom K X X') (g : Hom K Y Y') : Hom K (star X Y) (star X' Y') where
  mat := f.mat ⊗ₖ g.mat
  grade := by
    rintro ⟨i',j'⟩ ⟨i,j⟩ h
    rw [Matrix.kronecker_apply]
    by_cases hi : X'.wt i' = X.wt i
    · rw [g.grade j' j (fun hj => h (congrArg₂ (· + ·) hi hj)), mul_zero]
    · rw [f.grade i' i hi, zero_mul]

theorem tensor_ident : tensor (ident K X) (ident K Y) = ident K (star X Y) := by
  apply Hom.ext
  ext ⟨a,b⟩ ⟨i,j⟩
  have one (A : Obj Λ) (s t : A.I) : (ident K A).mat s t = if s = t then 1 else 0 :=
    Matrix.one_apply
  simp only [show (tensor (ident K X) (ident K Y)).mat (a,b) (i,j) =
    (ident K X).mat a i * (ident K Y).mat b j from rfl, one]
  by_cases h : (a,b) = (i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp
  · rw [ite_eq_right h]
    by_cases e : a = i
    · rw [ite_eq_right (show b ≠ j from fun h' => h (Prod.ext e h')), mul_zero]
    · rw [ite_eq_right e, zero_mul]

theorem tensor_comp (f : Hom K X X') (g : Hom K Y Y')
    (h : Hom K X' Z) (k : Hom K Y' Z') :
    tensor (comp h f) (comp k g) = comp (tensor h k) (tensor f g) :=
  Hom.ext (Matrix.mul_kronecker_mul ..)

variable (K) in
/-- Canonical coordinates on a tensor product, with a fixed order of factors. -/
def tensorCoord (I J : Type) [Fintype J] :
    (I → K) ⊗[K] (J → K) ≃ₗ[K] ((I × J) → K) :=
  TensorProduct.piScalarRight K K (I → K) J ≪≫ₗ
  { toFun := fun v p => v p.2 p.1
    invFun := fun w j i => w (i,j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem tensorCoord_apply {I J : Type} [Fintype J] (u : I → K) (v : J → K) (i : I) (j : J) :
    tensorCoord K I J (u ⊗ₜ[K] v) (i,j) = u i * v j := by
  simp [tensorCoord, mul_comm]

variable (K X Y) in
def Htensor : H K X ⊗[K] H K Y ≃ₗ[K] H K (star X Y) := tensorCoord K X.I Y.I

variable (K Λ) in
def Hunit : K ≃ₗ[K] H K (unitObj Λ) where
  toFun a _ := a
  invFun v := v ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Htensor_apply (u : H K X) (v : H K Y) (i : X.I) (j : Y.I) :
    Htensor K X Y (u ⊗ₜ[K] v) (i,j) = u i * v j := tensorCoord_apply ..

theorem Htensor_natural (f : Hom K X X') (g : Hom K Y Y') (v : H K X ⊗[K] H K Y) :
    Hmap (tensor f g) (Htensor K X Y v) =
      Htensor K X' Y' (TensorProduct.map (Hmap f) (Hmap g) v) := by
  induction v with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    funext ⟨i',j'⟩
    rw [TensorProduct.map_tmul, Htensor_apply]
    change (∑ ij : X.I × Y.I, f.mat i' ij.1 * g.mat j' ij.2 *
        Htensor K X Y (x ⊗ₜ[K] y) ij) =
        (∑ i, f.mat i' i * x i) * ∑ j, g.mat j' j * y j
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Htensor_apply, mul_mul_mul_comm]

/-- The fiber of coweight addition. -/
abbrev PairAt (ν : Λ) := {p : Λ × Λ // p.1 + p.2 = ν}

variable (X Y) in
def pairEquiv (ν : Λ) :
    (Σ p : PairAt ν, X.fiber p.val.1 × Y.fiber p.val.2) ≃ (star X Y).fiber ν where
  toFun := fun ⟨p,i,j⟩ => ⟨(i.val,j.val), (congrArg₂ (· + ·) i.property j.property).trans p.property⟩
  invFun := fun ⟨ij,h⟩ =>
    ⟨⟨(X.wt ij.1, Y.wt ij.2),h⟩, ⟨ij.1,rfl⟩, ⟨ij.2,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨a,b⟩,e⟩,⟨i,hi⟩,⟨j,hj⟩⟩
    change X.wt i = a at hi
    change Y.wt j = b at hj
    subst a b
    rfl
  right_inv _ := rfl

variable (K X Y) in
/-- Convolution tensor compatibility, indexed by all pairs summing to ν.
The sum is external, even when `PairAt ν` is infinite. -/
def Ftensor (ν : Λ) :
    F K (star X Y) ν ≃ₗ[K]
      ⨁ p : PairAt ν, F K X p.val.1 ⊗[K] F K Y p.val.2 :=
  partition K (pairEquiv X Y ν) ≪≫ₗ
    DirectSum.congrLinearEquiv (fun p => (tensorCoord K (X.fiber p.val.1) (Y.fiber p.val.2)).symm)

theorem Ftensor_apply (ν : Λ) (p : PairAt ν) (x : H K X) (y : H K Y) :
    Ftensor K X Y ν (project K (star X Y) ν (Htensor K X Y (x ⊗ₜ[K] y))) p =
      project K X p.val.1 x ⊗ₜ[K] project K Y p.val.2 y := by
  change (tensorCoord K (X.fiber p.val.1) (Y.fiber p.val.2)).symm _ = _
  rw [LinearEquiv.symm_apply_eq]
  funext ⟨i,j⟩
  change Htensor K X Y (x ⊗ₜ[K] y) (i.val,j.val) = _
  rw [Htensor_apply, tensorCoord_apply]
  rfl


theorem Ftensor_natural (f : Hom K X X') (g : Hom K Y Y') (ν : Λ) (v : F K (star X Y) ν) :
    Ftensor K X' Y' ν (Fmap (tensor f g) ν v) =
      DirectSum.lmap (fun p : PairAt ν =>
        TensorProduct.map (Fmap f p.val.1) (Fmap g p.val.2)) (Ftensor K X Y ν v) := by
  obtain ⟨w,rfl⟩ := project_surjective (star X Y) ν v
  obtain ⟨t,rfl⟩ := (Htensor K X Y).surjective w
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [← project_natural, Htensor_natural, TensorProduct.map_tmul]
    ext p
    rw [DirectSum.lmap_apply, Ftensor_apply, Ftensor_apply, project_natural,
      project_natural, TensorProduct.map_tmul]

end LanglandsGaloisGeo.HasseArfSatake.MV

