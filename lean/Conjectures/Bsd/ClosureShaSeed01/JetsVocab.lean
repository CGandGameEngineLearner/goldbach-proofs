import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Rank

/- Ported signature-only from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Upstream unheld modules: Jets/Jet.lean, Jets/Toeplitz.lean, Jets/Thin.lean.
   Modified: signature definitions and ring/matrix constructors only; deep theorems omitted for crowdsourcing. -/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open Polynomial Matrix Module

/-- Truncated polynomial ring R[X]/(X^n) of jets of length n. -/
def Jet (n : ℕ) (R : Type*) [CommRing R] := AdjoinRoot (X ^ n : R[X])

namespace Jet

variable {n m : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

instance : CommRing (Jet n R) := inferInstanceAs (CommRing (AdjoinRoot _))

instance [Algebra S R] : Algebra S (Jet n R) :=
  inferInstanceAs (Algebra S (AdjoinRoot _))

instance [Algebra S R] [Algebra T R] [Algebra T S] [IsScalarTower T S R] :
    IsScalarTower T S (Jet n R) :=
  inferInstanceAs (IsScalarTower T S (AdjoinRoot _))

/-- Constant inclusion R -> Jet n R. -/
def con (n : ℕ) : R →+* Jet n R := algebraMap _ _

/-- Indeterminate X mod X^n in Jet n R. -/
def ind : Jet n R := AdjoinRoot.root _

/-- Truncation map R[X] -> Jet n R. -/
def trunc (n : ℕ) : R[X] →ₐ[R] Jet n R := aeval ind

/-- Canonical polynomial remainder of a jet. -/
def rem : Jet n R →ₗ[R] R[X] := AdjoinRoot.modByMonicHom (monic_X_pow n)

/-- Coefficient at index i < n. -/
def cf (i : Fin n) : Jet n R →ₗ[R] R := (lcoeff R i).comp rem

/-- Assemble a jet from its coefficient vector. -/
def pack (a : Fin n → R) : Jet n R :=
  ∑ i, con n (a i) * ind ^ i.val

private lemma trunc_def_aux (p : R[X]) : trunc n p = AdjoinRoot.mk _ p :=
  AdjoinRoot.aeval_eq ..

private lemma trunc_rem_aux (p : Jet n R) : trunc n (rem p) = p := by
  rw [trunc_def_aux]
  exact AdjoinRoot.mk_leftInverse (monic_X_pow n) p

private lemma trunc_eq_zero_aux {p : R[X]} : trunc n p = 0 ↔ X ^ n ∣ p := by
  rw [trunc_def_aux]
  exact AdjoinRoot.mk_eq_zero

private lemma trunc_eq_iff_aux {p q : R[X]} :
    trunc n p = trunc n q ↔ ∀ i : Fin n, p.coeff i = q.coeff i := by
  rw [← sub_eq_zero, ← map_sub, trunc_eq_zero_aux, X_pow_dvd_iff]
  simp [sub_eq_zero, Fin.forall_iff]

private lemma cf_trunc_aux (p : R[X]) (i : Fin n) : cf i (trunc n p) = p.coeff i :=
  trunc_eq_iff_aux.mp (trunc_rem_aux _) i

private lemma jet_ext_aux {p q : Jet n R} (h : ∀ i, cf i p = cf i q) : p = q := by
  rw [← trunc_rem_aux p, ← trunc_rem_aux q]
  exact trunc_eq_iff_aux.mpr h

private lemma ind_pow_aux : (ind : Jet n R) ^ n = 0 := by
  have h0 : trunc n (X ^ n : R[X]) = 0 := trunc_eq_zero_aux.mpr dvd_rfl
  simpa [trunc] using h0

private lemma cf_pack_aux (a : Fin n → R) (i : Fin n) : cf i (pack a) = a i := by
  unfold pack
  rw [map_sum]
  have hterm : ∀ j : Fin n, cf i (con n (a j) * ind ^ j.val) =
      if i.val = j.val then a j else 0 := by
    intro j
    have hsm : con n (a j) * (ind : Jet n R) ^ j.val = a j • (ind : Jet n R) ^ j.val :=
      (Algebra.smul_def (a j) _).symm
    rw [hsm, map_smul, smul_eq_mul]
    have hx : (ind : Jet n R) ^ j.val = trunc n (X ^ j.val) := by
      simp [trunc]
    rw [hx, cf_trunc_aux, coeff_X_pow]
    split_ifs <;> simp
  simp [hterm, Fin.val_inj]

/-- Coordinate equivalence Jet n R ≃ₗ[R] (Fin n → R). -/
def coordinates : Jet n R ≃ₗ[R] (Fin n → R) where
  toFun p i := cf i p
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp
  invFun := pack
  left_inv p := jet_ext_aux fun i => cf_pack_aux (fun j => cf j p) i
  right_inv a := funext fun i => cf_pack_aux a i

/-- Truncated index subtraction in Fin n. -/
def diff (i : Fin n) (j : ℕ) : Fin n := ⟨i.val - j, by omega⟩

/-- Ring homomorphism induced by substituting a nilpotent element y with y^n = 0. -/
def lift (f : R →+* S) {y : S} (hy : y ^ n = 0) : Jet n R →+* S :=
  AdjoinRoot.lift f y (by simpa)

/-- Constant-term augmentation Jet n R →+* R. -/
def augmentation (n : ℕ) [NeZero n] : Jet n R →+* R :=
  lift (RingHom.id _) (zero_pow (NeZero.ne n))

/-- Algebra homomorphism substituting a nilpotent element y with y^n = 0. -/
def subst [Algebra R S] {y : S} (hy : y ^ n = 0) : Jet n R →ₐ[R] S where
  __ := lift (algebraMap R S) hy
  commutes' _ := AdjoinRoot.lift_of _

/-- Truncate a jet of length n to length m <= n. -/
def lower (h : m ≤ n) : Jet n R →ₐ[R] Jet m R :=
  subst (pow_eq_zero_of_le h ind_pow_aux)

/-- Change of coefficient ring along f : R →+* S. -/
def extend (f : R →+* S) : Jet n R →+* Jet n S :=
  lift ((con n).comp f) ind_pow_aux

/-- Switch the order of nested jets Jet n (Jet m R) →+* Jet m (Jet n R). -/
def swap : Jet n (Jet m R) →+* Jet m (Jet n R) :=
  lift (extend (con n))
    (show (con m (ind : Jet n R)) ^ n = 0 by rw [← map_pow, ind_pow_aux, map_zero])

/-- Standard monomial basis of Jet n R. -/
def basis : Basis (Fin n) R (Jet n R) :=
  Basis.ofEquivFun coordinates

/-- Regular representation of Jet n R in the standard basis. -/
def regular : Jet n R →ₐ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.toMatrixAlgEquiv basis).toAlgHom.comp (Algebra.lmul _ _)

/-- Matrix representation of endomorphisms of Jet n R in reverse index order. -/
def scan : End R (Jet n R) ≃ₐ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.toMatrixAlgEquiv basis).trans (Matrix.reindexAlgEquiv _ _ Fin.revPerm)

/-- Reverse-ordered Toeplitz representation of Jet n R. -/
def toe : Jet n R →ₐ[R] Matrix (Fin n) (Fin n) R :=
  scan.toAlgHom.comp (Algebra.lmul _ _)

/-- Block flattening of a matrix over Jet n R into an R-matrix. -/
def flatten {ι κ : Type*} (M : Matrix ι κ (Jet n R)) :
    Matrix (ι × Fin n) (κ × Fin n) R :=
  Matrix.comp _ _ _ _ _ (M.map toe)

/-- Ring homomorphism flattening square jet matrices. -/
def flat {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι (Jet n R) →+* Matrix (ι × Fin n) (ι × Fin n) R :=
  (Matrix.compRingEquiv ..).toRingHom.comp toe.toRingHom.mapMatrix

end Jet

/-- Matrix factorization rank bound: factors through dimension at most m. -/
def Thin {R ι κ : Type*} [CommRing R] (m : ℕ) (M : Matrix ι κ R) : Prop :=
  ∃ n ≤ m, ∃ (A : Matrix ι (Fin n) R) (B : Matrix (Fin n) κ R), M = A * B

end OAI.NumberTheory.ShaFiniteness.Jets
