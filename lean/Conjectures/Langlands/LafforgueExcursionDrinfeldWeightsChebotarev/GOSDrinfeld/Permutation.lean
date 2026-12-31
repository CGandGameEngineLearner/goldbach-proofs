
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Synchronization
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RepresentationTheory.Basic

/-! # Tensor powers with labelled legs
Reindexing acts on the tensor factors, while independent Frobenii act on the
separate coordinates. Equal factors carry an action of the symmetric group.
-/

noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open PiTensorProduct
variable {ι k H V : Type*} [Field k] [Group H] [AddCommGroup V] [Module k V]
  {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]

def externalPi {G : ι → Type*} [∀ i, Group (G i)] (r : ∀ i, Representation k (G i) (U i)) :
    Representation k (∀ i, G i) (PiTensorProduct k U) where
  toFun g := PiTensorProduct.map (fun i => r i (g i))
  map_one' := by simp only [Pi.one_apply, map_one, PiTensorProduct.map_one]
  map_mul' g h := by simp only [Pi.mul_apply, map_mul, PiTensorProduct.map_mul]

def sameGroupTensor (r : ∀ i, Representation k H (U i)) :
    Representation k H (PiTensorProduct k U) :=
  PiTensorProduct.mapMonoidHom.comp (MonoidHom.pi r)

def diagonalHom (ι H : Type*) [Group H] : H →* (ι → H) :=
  MonoidHom.pi fun _ => MonoidHom.id H

theorem diagonalPi (r : ∀ i, Representation k H (U i)) :
    (externalPi (G := fun _ => H) r).comp (diagonalHom ι H) = sameGroupTensor r := rfl

theorem diagonal_on_pure (r : ∀ i, Representation k H (U i)) (g : H) (x : ∀ i, U i) :
    sameGroupTensor r g (tprod k x) = tprod k (fun i => r i g (x i)) :=
  map_tprod (fun i => r i g) x

def permuteTensor (ι k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    Representation k (Equiv.Perm ι) (PiTensorProduct k (fun _ : ι => V)) where
  toFun s := (reindex k (fun _ => V) s).toLinearMap
  map_one' := by
    change (reindex k (fun _ => V) (Equiv.refl ι)).toLinearMap = _
    rw [reindex_refl]
    rfl
  map_mul' s t := LinearMap.ext fun x => (reindex_reindex t s x).symm

def tensorAction (ι : Type*) (r : Representation k H V) :
    Representation k (ι → H) (PiTensorProduct k (fun _ : ι => V)) :=
  externalPi (U := fun _ => V) (G := fun _ => H) (fun _ => r)

theorem tensor_covariance (r : Representation k H V) (s : Equiv.Perm ι) (g : ι → H) :
    permuteTensor ι k V s * tensorAction ι r g =
      tensorAction ι r (permute s g) * permuteTensor ι k V s := by
  apply LinearMap.ext
  intro x
  exact (map_reindex (s := fun _ => V) (t := fun _ => V) (fun i => r (g i)) s x).symm

theorem permute_partial [DecidableEq ι] (r : Representation k H V)
    (s : Equiv.Perm ι) (D : Weil H) (i : ι) :
    permuteTensor ι k V s * tensorAction ι r (Pi.mulSingle i D.frob) =
      tensorAction ι r (Pi.mulSingle (s i) D.frob) * permuteTensor ι k V s := by
  rw [tensor_covariance, relabel]

theorem total_commutes (r : Representation k H V) (s : Equiv.Perm ι) (g : H) :
    Commute (permuteTensor ι k V s) (tensorAction ι r (fun _ => g)) :=
  tensor_covariance r s (fun _ => g)

end LanglandsGaloisGeo.GOSDrinfeld
