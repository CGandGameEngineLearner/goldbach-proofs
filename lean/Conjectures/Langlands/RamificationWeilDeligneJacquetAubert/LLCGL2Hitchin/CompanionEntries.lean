
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.HitchinMap


/-! Coordinates and functoriality of the two maps on affine points. -/


noncomputable section
open Polynomial Module
namespace LanglandsGaloisGeo.LLCGL2Hitchin

variable {R S : Type*} [CommRing R] [CommRing S] {P : R[X]} {n : ℕ}

theorem companion_entry (hp : P.Monic) (i j : Fin P.natDegree) :
    companion hp i j =
    if j.val + 1 = P.natDegree then -P.coeff i.val else if i.val = j.val + 1 then 1 else 0 := by
  cases subsingleton_or_nontrivial R
  · subsingleton
  let b := AdjoinRoot.powerBasis' hp
  change Algebra.leftMulMatrix b.basis b.gen i j = _
  erw [Algebra.leftMulMatrix_eq_repr_mul, b.basis_eq_pow j, ← pow_succ']
  change (AdjoinRoot.powerBasisAux' hp).repr
    ((AdjoinRoot.root P) ^ (j.val+1)) i = _
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, ← AdjoinRoot.mk_X, ← map_pow]
  split
  next h =>
    have hd : (X ^ (j.val+1) - P).degree < P.degree :=
      degree_sub_lt_right (by rw [degree_X_pow, degree_eq_natDegree hp.ne_zero, h])
        hp.ne_zero ((monic_X_pow _).leadingCoeff.trans hp.leadingCoeff.symm)
    have he : AdjoinRoot.mk P (X ^ (j.val+1)) = AdjoinRoot.mk P (X ^ (j.val+1) - P) := by
      rw [map_sub, AdjoinRoot.mk_self, sub_zero]
    rw [he, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hp).mpr hd, coeff_sub,
      coeff_X_pow, h, ite_eq_right i.isLt.ne, zero_sub]
  next h =>
    have ht : j.val + 1 < P.natDegree := lt_of_le_of_ne j.isLt h
    have hd : (X ^ (j.val+1) : R[X]).degree < P.degree := by
      rw [degree_X_pow, degree_eq_natDegree hp.ne_zero]
      exact_mod_cast ht
    rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hp).mpr hd, coeff_X_pow]

theorem sized_entry (hp : P.Monic) (hd : P.natDegree = n) (i j : Fin n) :
    sizedCompanion hp hd i j =
    if j.val + 1 = n then -P.coeff i.val else if i.val = j.val + 1 then 1 else 0 := by
  subst n
  exact companion_entry hp i j

theorem kostant_entry (a : Base n R) (i j : Fin n) :
    kostant a i j =
    if j.val + 1 = n then -a i.rev else if i.val = j.val + 1 then 1 else 0 := by
  cases subsingleton_or_nontrivial R with
  | inl h => subsingleton
  | inr h =>
    unfold kostant
    rw [dite_eq_left h, sized_entry, spectral_coeff, dite_eq_left i.isLt]

theorem hitchin_map (f : R →+* S) (A : Gl n R) : hitchin (A.map f) = f ∘ hitchin A := by
  funext i
  rw [hitchin, Matrix.charpoly_map, coeff_map]
  rfl

theorem kostant_map (f : R →+* S) (a : Base n R) : (kostant a).map f = kostant (f ∘ a) := by
  ext i j
  simp only [Matrix.map_apply, kostant_entry, Function.comp_apply]
  split_ifs <;> simp

end LanglandsGaloisGeo.LLCGL2Hitchin

