
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.MVTensor

/-! # Coherence of convolution
Reindexing a weight basis gives a permutation matrix. This calculus
proves the pentagon, triangle and ordinary symmetric braiding identities
on morphisms. No coherence relations are imposed on generators. -/


noncomputable section


namespace LanglandsGaloisGeo.HasseArfSatake.MV

open scoped DirectSum TensorProduct
open Classical

open scoped MV
open scoped Kronecker
variable {Λ : Type*} [AddCommGroup Λ] {K : Type*} [Field K]
variable {X Y Z X' Y' Z' : Obj Λ}


structure Reindex (X Y : Obj Λ) where
  e : X.I ≃ Y.I
  wt : ∀ i, X.wt i = Y.wt (e i)

namespace Reindex

omit [AddCommGroup Λ] in
theorem ext {f g : Reindex X Y} (h : ∀ i, f.e i = g.e i) : f = g := by
  have e : f.e = g.e := Equiv.ext h
  cases f; cases g; congr

variable (X) in
def refl : Reindex X X := ⟨.refl _, fun _ => rfl⟩

def symm (f : Reindex X Y) : Reindex Y X :=
  ⟨f.e.symm, fun i => by rw [f.wt, Equiv.apply_symm_apply]⟩

def trans (f : Reindex X Y) (g : Reindex Y Z) : Reindex X Z :=
  ⟨f.e.trans g.e, fun i => (f.wt i).trans (g.wt _)⟩

def prod (f : Reindex X X') (g : Reindex Y Y') : Reindex (star X Y) (star X' Y') :=
  ⟨f.e.prodCongr g.e, fun ij => congrArg₂ (· + ·) (f.wt ij.1) (g.wt ij.2)⟩

variable (K) in
def hom (f : Reindex X Y) : Hom K X Y where
  mat := Matrix.of (fun j i => if f.e i = j then 1 else 0)
  grade j i h := ite_eq_right (show f.e i ≠ j from fun e => h (e ▸ (f.wt i).symm))

omit [AddCommGroup Λ] in
theorem hom_apply (f : Reindex X Y) (j : Y.I) (i : X.I) :
    (f.hom K).mat j i = if f.e i = j then 1 else 0 := rfl

omit [AddCommGroup Λ] in
theorem hom_refl : (refl X).hom K = ident K X := by
  apply Hom.ext
  ext j i
  rw [hom_apply, show (ident K X).mat j i = if j = i then 1 else 0 from Matrix.one_apply]
  simp [refl, eq_comm]

omit [AddCommGroup Λ] in
theorem Hmap_hom (f : Reindex X Y) (v : H K X) (j : Y.I) :
    Hmap (f.hom K) v j = v (f.e.symm j) := by
  change ∑ i, (f.hom K).mat j i * v i = _
  simp [hom_apply, ← Equiv.eq_symm_apply]

omit [AddCommGroup Λ] in
theorem hom_comp_apply (f : Reindex Y Z) (g : Hom K X Y) (k : Z.I) (i : X.I) :
    (comp (f.hom K) g).mat k i = g.mat (f.e.symm k) i := by
  change ((f.hom K).mat * g.mat) k i = _
  simp [Matrix.mul_apply, hom_apply, ← Equiv.eq_symm_apply]

omit [AddCommGroup Λ] in
theorem comp_hom_apply (g : Hom K Y Z) (f : Reindex X Y) (k : Z.I) (i : X.I) :
    (comp g (f.hom K)).mat k i = g.mat k (f.e i) := by
  change (g.mat * (f.hom K).mat) k i = _
  simp [Matrix.mul_apply, hom_apply]

omit [AddCommGroup Λ] in
theorem comp_hom (g : Reindex Y Z) (f : Reindex X Y) :
    comp (g.hom K) (f.hom K) = (f.trans g).hom K := by
  apply Hom.ext
  ext k i
  rw [comp_hom_apply, hom_apply, hom_apply]
  rfl

theorem tensor_hom (f : Reindex X X') (g : Reindex Y Y') :
    tensor (f.hom K) (g.hom K) = (f.prod g).hom K := by
  apply Hom.ext
  ext ⟨i',j'⟩ ⟨i,j⟩
  change (f.hom K).mat i' i * (g.hom K).mat j' j = _
  by_cases h : f.e i = i' <;> simp [hom_apply, prod, h]

omit [AddCommGroup Λ] in
theorem hom_inverse (f : Reindex X Y) : comp (f.symm.hom K) (f.hom K) = ident K X := by
  rw [comp_hom, ← hom_refl]
  exact congrArg (hom K) (ext fun i => Equiv.symm_apply_apply _ i)

end Reindex

open Reindex

variable (X Y Z) in
def assoc : Reindex (star (star X Y) Z) (star X (star Y Z)) :=
  ⟨Equiv.prodAssoc .., fun _ => add_assoc ..⟩

variable (X) in
def left : Reindex (star (unitObj Λ) X) X := ⟨Equiv.punitProd _, fun _ => zero_add _⟩

variable (X) in
def right : Reindex (star X (unitObj Λ)) X := ⟨Equiv.prodPUnit _, fun _ => add_zero _⟩

variable (X Y) in
def flip : Reindex (star X Y) (star Y X) := ⟨Equiv.prodComm .., fun _ => add_comm ..⟩

theorem assoc_natural (f : Hom K X X') (g : Hom K Y Y') (h : Hom K Z Z') :
    comp ((assoc X' Y' Z').hom K) (tensor (tensor f g) h) =
    comp (tensor f (tensor g h)) ((assoc X Y Z).hom K) := by
  apply Hom.ext
  ext k i
  rw [hom_comp_apply, comp_hom_apply]
  exact mul_assoc ..

omit [AddCommGroup Λ] in
theorem ident_apply (A : Obj Λ) (s t : A.I) :
    (ident K A).mat s t = if s = t then 1 else 0 := Matrix.one_apply

theorem left_natural (f : Hom K X X') :
    comp ((left X').hom K) (tensor (ident K (unitObj Λ)) f) =
    comp f ((left X).hom K) := by
  apply Hom.ext
  ext k i
  rw [hom_comp_apply, comp_hom_apply]
  change (ident K (unitObj Λ)).mat () () * f.mat k i.2 = f.mat k i.2
  rw [show (ident K (unitObj Λ)).mat () () = 1 from by simp [ident_apply], one_mul]

theorem right_natural (f : Hom K X X') :
    comp ((right X').hom K) (tensor f (ident K (unitObj Λ))) =
    comp f ((right X).hom K) := by
  apply Hom.ext
  ext k i
  rw [hom_comp_apply, comp_hom_apply]
  change f.mat k i.1 * (ident K (unitObj Λ)).mat () () = f.mat k i.1
  rw [show (ident K (unitObj Λ)).mat () () = 1 from by simp [ident_apply], mul_one]

theorem flip_natural (f : Hom K X X') (g : Hom K Y Y') :
    comp ((flip X' Y').hom K) (tensor f g) =
    comp (tensor g f) ((flip X Y).hom K) := by
  apply Hom.ext
  ext k i
  rw [hom_comp_apply, comp_hom_apply]
  exact mul_comm ..


variable {W : Obj Λ}

theorem pentagon :
    comp (comp (tensor (ident K W) ((assoc X Y Z).hom K)) ((assoc W (star X Y) Z).hom K))
      (tensor ((assoc W X Y).hom K) (ident K Z)) =
    comp ((assoc W X (star Y Z)).hom K) ((assoc (star W X) Y Z).hom K) := by
  simp only [← hom_refl, tensor_hom, comp_hom]
  exact congrArg (hom K) (Reindex.ext fun _ => rfl)

theorem triangle :
    comp (tensor (ident K X) ((left Y).hom K)) ((assoc X (unitObj Λ) Y).hom K) =
    tensor ((right X).hom K) (ident K Y) := by
  simp only [← hom_refl, tensor_hom, comp_hom]
  exact congrArg (hom K) (Reindex.ext fun _ => rfl)

theorem hexagon_forward :
    comp (comp ((assoc Y Z X).hom K) ((flip X (star Y Z)).hom K)) ((assoc X Y Z).hom K) =
    comp (comp (tensor (ident K Y) ((flip X Z).hom K)) ((assoc Y X Z).hom K))
      (tensor ((flip X Y).hom K) (ident K Z)) := by
  simp only [← hom_refl, tensor_hom, comp_hom]
  exact congrArg (hom K) (Reindex.ext fun _ => rfl)

theorem hexagon_reverse :
    comp (comp ((assoc Z X Y).symm.hom K) ((flip (star X Y) Z).hom K))
      ((assoc X Y Z).symm.hom K) =
    comp (comp (tensor ((flip X Z).hom K) (ident K Y)) ((assoc X Z Y).symm.hom K))
      (tensor (ident K X) ((flip Y Z).hom K)) := by
  simp only [← hom_refl, tensor_hom, comp_hom]
  exact congrArg (hom K) (Reindex.ext fun _ => rfl)

theorem symmetry : comp ((flip Y X).hom K) ((flip X Y).hom K) = ident K (star X Y) :=
  (flip X Y).hom_inverse

end LanglandsGaloisGeo.HasseArfSatake.MV
