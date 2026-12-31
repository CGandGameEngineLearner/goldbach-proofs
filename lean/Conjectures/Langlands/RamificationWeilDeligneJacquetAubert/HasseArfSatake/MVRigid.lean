
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.MVBraiding

/-! # Rigid duality
The dual basis has opposite weight. Contraction and insertion of the
diagonal tensor are degree zero. Both snake identities are matrix
equalities, including the unitors and associator. -/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.MV

open scoped DirectSum TensorProduct
open Classical

open scoped MV
open scoped Kronecker
variable {Λ : Type*} [AddCommGroup Λ] {K : Type*} [Field K]
variable {X Y Z X' Y' Z' : Obj Λ}


variable (K X)

abbrev dual : Obj Λ := ⟨X.I, X.enum, fun i => -X.wt i⟩

def coev : Hom K (unitObj Λ) (star X (dual X)) where
  mat := Matrix.of fun ij _ => if ij.1 = ij.2 then 1 else 0
  grade := by
    rintro ⟨i,j⟩ _ h
    change (if i = j then (1 : K) else 0) = 0
    apply ite_eq_right
    rintro rfl
    exact h (add_neg_cancel _)

def ev : Hom K (star (dual X) X) (unitObj Λ) where
  mat := Matrix.of fun _ ij => if ij.1 = ij.2 then 1 else 0
  grade := by
    rintro _ ⟨i,j⟩ h
    change (if i = j then (1 : K) else 0) = 0
    apply ite_eq_right
    rintro rfl
    exact h (neg_add_cancel _).symm

theorem ev_pair (v : H K (dual X)) (x : H K X) :
    Hmap (ev K X) (Htensor K (dual X) X (v ⊗ₜ[K] x)) () = ∑ i, v i * x i := by
  change ∑ ij : X.I × X.I, (if ij.1 = ij.2 then (1 : K) else 0) *
    Htensor K (dual X) X (v ⊗ₜ[K] x) ij = _
  simp [Fintype.sum_prod_type, Htensor_apply]

theorem coev_diagonal (i j : X.I) :
    Hmap (coev K X) (Hunit Λ K 1) (i,j) = if i = j then 1 else 0 := by
  change ∑ _ : Unit, (if i = j then (1 : K) else 0) * 1 = _
  simp

omit [AddCommGroup Λ] in
theorem mat_comp {A B C : Obj Λ} (g : Hom K B C) (f : Hom K A B) (j : C.I) (i : A.I) :
    (comp g f).mat j i = ∑ b, g.mat j b * f.mat b i := Matrix.mul_apply ..

theorem snake_left :
    comp (comp (tensor (ev K X) (ident K (dual X)))
        ((assoc (dual X) X (dual X)).symm.hom K))
      (tensor (ident K (dual X)) (coev K X)) =
    comp ((left (dual X)).symm.hom K) ((right (dual X)).hom K) := by
  apply Hom.ext
  ext ⟨_,j⟩ ⟨i,_⟩
  rw [mat_comp, Reindex.comp_hom_apply]
  simp only [Reindex.comp_hom_apply, Reindex.hom_apply, tensor, Matrix.kroneckerMap_apply,
    ident_apply, ev, coev, Matrix.of_apply, assoc, Reindex.symm, Equiv.prodAssoc_symm_apply,
    left, right]
  simp [Fintype.sum_prod_type]

theorem snake_right :
    comp (comp (tensor (ident K X) (ev K X)) ((assoc X (dual X) X).hom K))
      (tensor (coev K X) (ident K X)) =
    comp ((right X).symm.hom K) ((left X).hom K) := by
  apply Hom.ext
  ext ⟨j,_⟩ ⟨_,i⟩
  rw [mat_comp, Reindex.comp_hom_apply]
  simp only [Reindex.comp_hom_apply, Reindex.hom_apply, tensor, Matrix.kroneckerMap_apply,
    ident_apply, ev, coev, Matrix.of_apply, assoc, Equiv.prodAssoc_apply, Reindex.symm,
    left, right]
  simp [Fintype.sum_prod_type, eq_comm]

end LanglandsGaloisGeo.HasseArfSatake.MV
