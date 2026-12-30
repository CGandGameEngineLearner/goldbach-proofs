import LiftMatrix144
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

open MvPolynomial
variable {F : Type} [Field F]
abbrev down := Matrix.GeneralLinearGroup.map (n := Fin n) f.toRingHom

def slots (x : Matrix.GeneralLinearGroup (Fin n) A) (i : MatrixSlot n) : A :=
  if i.1 then x.val i.2.1 i.2.2 else (x⁻¹).val i.2.1 i.2.2

theorem mapped {E : Type} [Field E] (g : A →+* E) (e : F →+* K)
    (x : Matrix.GeneralLinearGroup (Fin n) A) (p : Reg n F) :
    g (eval₂ ((algebraMap K A).comp e) (slots x) p) =
    eval₂ ((g.comp (algebraMap K A)).comp e)
      (entriesInv (Matrix.GeneralLinearGroup.map g x)) p := by
  rw [hom_eval₂]
  have h : (fun i => g (slots x i)) = entriesInv (Matrix.GeneralLinearGroup.map g x) := by
    funext i
    unfold entriesInv slots
    rw [← map_inv]
    split <;> rfl
  rw [h]
  rfl

theorem cut (e : F →+* K) (x : Matrix.GeneralLinearGroup (Fin n) A) (p : Reg n F)
    (h : eval₂ ((algebraMap K L).comp e) (entriesInv (up A x)) p = 0) :
    eval₂ e (entriesInv (down f x)) p = 0 := by
  have ht := mapped A.val.toRingHom e x p
  have hu : A.val.toRingHom.comp (algebraMap K A) = algebraMap K L := rfl
  rw [hu] at ht
  have hz : eval₂ ((algebraMap K A).comp e) (slots x) p = 0 :=
    Subtype.ext ((ht.trans h).trans (map_zero A.val.toRingHom).symm)
  have hd := mapped f.toRingHom e x p
  rw [hz,map_zero,show f.toRingHom.comp (algebraMap K A) = RingHom.id K from
    RingHom.ext (fun y => f.commutes y),RingHom.id_comp] at hd
  exact hd.symm

#print axioms cut
