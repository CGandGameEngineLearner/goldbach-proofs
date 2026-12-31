
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.RegularCentralizer
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly



noncomputable section
open Polynomial Module
namespace LanglandsGaloisGeo.LLCGL2Hitchin

open Algebra
variable {R : Type*} [CommRing R] {n : ℕ}

abbrev Gl (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
abbrev Base (n : ℕ) (R : Type*) := Fin n → R

/-- Index zero stores the coefficient of degree n-1. -/
def hitchin (A : Gl n R) : Base n R := fun i => A.charpoly.coeff i.rev.val

theorem conjugation (g : (Gl n R)ˣ) (A : Gl n R) :
    hitchin (g.val * A * g.val⁻¹) = hitchin A := by
  unfold hitchin
  rw [Matrix.charpoly_units_conj]

def spectralPolynomial (a : Base n R) : R[X] :=
  X ^ n + ∑ i : Fin n, C (a i.rev) * X ^ i.val

theorem spectral_coeff (a : Base n R) (k : ℕ) :
    (spectralPolynomial a).coeff k =
      if h : k < n then a (Fin.mk k h).rev else if k = n then 1 else 0 := by
  unfold spectralPolynomial
  rw [coeff_add, coeff_X_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
  by_cases h : k < n
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨k, h⟩ : Fin n)]
    · simp [h.ne]
    · intro j _ hj
      have hk : k ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [hk]
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero, add_zero]
    intro i _
    have hk : k ≠ i.val := fun e => h (e.symm ▸ i.isLt)
    simp [hk]

theorem spectral_le (a : Base n R) : (spectralPolynomial a).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp [spectral_coeff, hk.ne', hk.not_gt]

theorem spectral_monic (a : Base n R) : (spectralPolynomial a).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n (spectral_le a) (by simp [spectral_coeff])

theorem spectral_degree [Nontrivial R] (a : Base n R) :
    (spectralPolynomial a).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (spectral_le a) (by simp [spectral_coeff])

theorem reconstruct (A : Gl n R) : spectralPolynomial (hitchin A) = A.charpoly := by
  cases subsingleton_or_nontrivial R
  · subsingleton
  have hd : A.charpoly.natDegree = n := by simp [Matrix.charpoly_natDegree_eq_dim]
  ext k
  rw [spectral_coeff]
  split
  next h => simp [hitchin]
  next h =>
    split
    next e =>
      subst k
      simpa only [hd] using A.charpoly_monic.coeff_natDegree.symm
    next he =>
      exact (coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he))).symm

variable {P : R[X]}

/-- Multiplication by the tautological element, in ascending power coordinates. -/
def companion (hp : P.Monic) : Gl P.natDegree R :=
  leftMulMatrix (AdjoinRoot.powerBasis' hp).basis (AdjoinRoot.root P)

theorem companion_charpoly (hp : P.Monic) : (companion hp).charpoly = P := by
  let b := AdjoinRoot.powerBasis' hp
  change (leftMulMatrix b.basis b.gen).charpoly = P
  rw [charpoly_leftMulMatrix]
  change minpoly R (AdjoinRoot.root P) = P
  symm
  refine minpoly.unique' R _ hp ?_ ?_
  · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  · intro q hq
    rw [AdjoinRoot.aeval_eq]
    exact or_iff_not_imp_left.mpr fun hn => AdjoinRoot.mk_ne_zero_of_degree_lt hp hn hq

theorem companion_cyclic (hp : P.Monic) :
    Cyclic P.natDegree (companion hp).toLin' := by
  let b : Basis (Fin P.natDegree) R (SpectralRing P) := (AdjoinRoot.powerBasis' hp).basis
  let e := b.equivFun
  let x := AdjoinRoot.root P
  have act (y : SpectralRing P) : (companion hp).toLin' (e y) = e (x * y) := by
    exact LinearMap.toMatrix_mulVec_repr b b (Algebra.lmul R _ x) y
  have steps (k : ℕ) : ((companion hp).toLin' ^ k) (e 1) = e (x ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, act, pow_succ']
  refine ⟨e 1, b.map e, fun i => ?_⟩
  rw [Basis.map_apply, steps]
  exact congrArg e ((AdjoinRoot.powerBasis' hp).basis_eq_pow i)

def sizedCompanion (hp : P.Monic) (hd : P.natDegree = n) : Gl n R :=
  hd ▸ companion hp

theorem sized_spec (hp : P.Monic) (hd : P.natDegree = n) :
    (sizedCompanion hp hd).charpoly = P ∧ Cyclic n (sizedCompanion hp hd).toLin' := by
  subst n
  exact ⟨companion_charpoly hp, companion_cyclic hp⟩

/-- Over the zero ring the unique matrix is the section in every size. -/
def kostant (a : Base n R) : Gl n R := by
  classical
  exact if h : Nontrivial R then sizedCompanion (spectral_monic a) (spectral_degree a) else 0

theorem kostant_spec (a : Base n R) :
    (kostant a).charpoly = spectralPolynomial a ∧ Cyclic n (kostant a).toLin' := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    exact ⟨Subsingleton.elim _ _, 0, Pi.basisFun R (Fin n), fun _ => Subsingleton.elim _ _⟩
  | inr h =>
    unfold kostant
    rw [dite_eq_left h]
    exact sized_spec _ _

theorem hitchin_kostant (a : Base n R) : hitchin (kostant a) = a := by
  funext i
  unfold hitchin
  rw [(kostant_spec a).1, spectral_coeff, dite_eq_left i.rev.isLt]
  exact congrArg a (Fin.rev_rev i)

theorem hitchin_surjective : Function.Surjective (hitchin (n := n) (R := R)) :=
  fun a => ⟨kostant a, hitchin_kostant a⟩

theorem spectral_relation (A : Gl n R) :
    aeval A.toLin' (spectralPolynomial (hitchin A)) = 0 := by
  rw [reconstruct]
  change aeval (Matrix.toLinAlgEquiv' A) A.charpoly = 0
  rw [aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]

theorem cyclic_subsingleton [Subsingleton R] (A : Gl n R) (d : ℕ) :
    Cyclic d A.toLin' := by
  let e : (Fin d → R) ≃ₗ[R] (Fin n → R) :=
    LinearEquiv.ofLinearMap 0 0 (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact ⟨0, (Pi.basisFun R (Fin d)).map e, fun _ => Subsingleton.elim _ _⟩

theorem cyclic_degree_iff (A : Gl n R) :
    Cyclic (spectralPolynomial (hitchin A)).natDegree A.toLin' ↔ Cyclic n A.toLin' := by
  cases subsingleton_or_nontrivial R
  · exact iff_of_true (cyclic_subsingleton A _) (cyclic_subsingleton A _)
  rw [spectral_degree]

theorem matrixBNR (A : Gl n R) :
    FreeSpectralLine (spectral_relation A) ↔ Cyclic n A.toLin' :=
  (freeLine_iff_cyclic (spectral_monic _) _).trans (cyclic_degree_iff A)

theorem kostantLine (a : Base n R) :
    FreeSpectralLine (spectral_relation (kostant a)) :=
  (matrixBNR _).mpr (kostant_spec a).2

def matrixCentralizer (A : Gl n R) (hc : Cyclic n A.toLin') :
    SpectralRing (spectralPolynomial (hitchin A)) ≃ₐ[R]
      Subalgebra.centralizer R {A.toLin'} :=
  centralizerEquiv (spectral_monic _) (spectral_relation A) ((cyclic_degree_iff A).mpr hc)

end LanglandsGaloisGeo.LLCGL2Hitchin

