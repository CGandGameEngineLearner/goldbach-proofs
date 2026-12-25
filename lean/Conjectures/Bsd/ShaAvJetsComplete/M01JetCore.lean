import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Basic.Real.Basic

/-!
Core truncated-polynomial jets, Toeplitz/flatten/press operators, matrix rank
helpers, and block-replication padding (Tiling) for
Conjectures.Bsd.ShaAvJetsComplete.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Jets/Jet.lean
  OAI/NumberTheory/ShaFiniteness/Jets/Toeplitz.lean
  OAI/NumberTheory/ShaFiniteness/Jets/Rank.lean
  OAI/NumberTheory/ShaAV/SF/Jets/Tiling.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

/-! ## Truncated polynomials (Jets.Jet) -/

open Polynomial

/-- Jets of length n with coefficients in R. -/
def Jet (n : ℕ) (R : Type*) [CommRing R] := AdjoinRoot (X ^ n : R[X])

namespace Jet

variable {n m : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

instance : CommRing (Jet n R) := inferInstanceAs (CommRing (AdjoinRoot _))

instance [Algebra S R] : Algebra S (Jet n R) :=
  inferInstanceAs (Algebra S (AdjoinRoot _))

variable [Algebra S R] [Algebra T R] [Algebra T S] [IsScalarTower T S R] in
instance : IsScalarTower T S (Jet n R) :=
  inferInstanceAs (IsScalarTower T S (AdjoinRoot _))

def con (n : ℕ) : R →+* Jet n R := algebraMap _ _

lemma smul_def (r : R) (p : Jet n R) : r • p = con n r * p := Algebra.smul_def _ _

lemma algebraMap_eq : algebraMap R (Jet n R) = con n := rfl

lemma algebraMap_apply [Algebra S R] (s : S) :
    algebraMap S (Jet n R) s = con n (algebraMap S R s) := rfl

def ind : Jet n R := AdjoinRoot.root _

def trunc (n : ℕ) : R[X] →ₐ[R] Jet n R := aeval ind

@[simp] lemma trunc_C (r : R) : trunc n (C r) = con n r := aeval_C _ _

@[simp] lemma trunc_X : trunc n (X : R[X]) = ind := aeval_X _

private lemma trunc_def (p : R[X]) : trunc n p = AdjoinRoot.mk _ p :=
  AdjoinRoot.aeval_eq _

lemma trunc_eq_zero {p : R[X]} : trunc n p = 0 ↔ X ^ n ∣ p := by
  rw [trunc_def]
  exact AdjoinRoot.mk_eq_zero

lemma trunc_eq {p q : R[X]} : trunc n p = trunc n q ↔ X ^ n ∣ p - q := by
  rw [← trunc_eq_zero, map_sub, sub_eq_zero]

lemma trunc_eq_iff {p q : R[X]} :
    trunc n p = trunc n q ↔ ∀ i : Fin n, p.coeff i = q.coeff i := by
  rw [trunc_eq, X_pow_dvd_iff]
  simp [sub_eq_zero, Fin.forall_iff]

@[simp] lemma ind_pow : (ind : Jet n R) ^ n = 0 := by
  rw [← trunc_X, ← map_pow, trunc_eq_zero]

def rem : Jet n R →ₗ[R] R[X] := AdjoinRoot.modByMonicHom (monic_X_pow n)

@[simp] lemma trunc_rem (p : Jet n R) : trunc n (rem p) = p := by
  rw [trunc_def]
  exact AdjoinRoot.mk_leftInverse (monic_X_pow n) p

lemma trunc_surj : Function.Surjective (trunc n (R := R)) :=
  fun p => ⟨_, trunc_rem p⟩

def cf (i : Fin n) : Jet n R →ₗ[R] R := (lcoeff R i).comp rem

@[simp] lemma cf_trunc (p : R[X]) (i : Fin n) : cf i (trunc n p) = p.coeff i :=
  trunc_eq_iff.mp (trunc_rem _) i

lemma ext {p q : Jet n R} (h : ∀ i, cf i p = cf i q) : p = q := by
  rw [← trunc_rem p, ← trunc_rem q]
  exact trunc_eq_iff.mpr h

@[simp] lemma cf_con (r : R) (i : Fin n) :
    cf i (con n r) = if i.val = 0 then r else 0 := by
  rw [← trunc_C, cf_trunc, coeff_C]

@[simp] lemma cf_one (i : Fin n) :
    cf i (1 : Jet n R) = if i.val = 0 then 1 else 0 := by simpa using cf_con (1 : R) i

@[simp] lemma cf_ind_pow (i : Fin n) (j : ℕ) :
    cf i ((ind : Jet n R) ^ j) = if i.val = j then 1 else 0 := by
  rw [← trunc_X, ← map_pow, cf_trunc, coeff_X_pow]

@[simp] lemma cf_ind (i : Fin n) : cf i (ind : Jet n R) = if i.val = 1 then 1 else 0 := by
  simpa only [pow_one] using cf_ind_pow (R := R) i 1

@[simp] lemma cf_con_mul (r : R) (p : Jet n R) (i : Fin n) :
    cf i (con n r * p) = r * cf i p := by rw [← smul_def, map_smul, smul_eq_mul]

@[simp] lemma cf_mul_con (r : R) (p : Jet n R) (i : Fin n) :
    cf i (p * con n r) = cf i p * r := by rw [mul_comm, cf_con_mul, mul_comm]

@[simp] lemma cf_smul [Algebra S R] (s : S) (p : Jet n R) (i : Fin n) :
    cf i (s • p) = s • cf i p := LinearMap.map_smul_of_tower _ _ _

def pack (a : Fin n → R) : Jet n R :=
  ∑ i, con n (a i) * ind ^ i.val

@[simp] lemma cf_pack (a : Fin n → R) (i : Fin n) :
    cf i (pack a) = a i := by simp [pack, Fin.val_inj]

@[simp] lemma pack_cf (p : Jet n R) : pack (cf · p) = p := ext fun _ => by simp

lemma expand (p : Jet n R) :
    p = ∑ i, con n (cf i p) * ind ^ i.val :=
  (pack_cf p).symm

def coordinates : Jet n R ≃ₗ[R] (Fin n → R) :=
  { toFun := fun p i => cf i p, map_add' := by intros; ext; simp, map_smul' := by intros; ext; simp, invFun := pack, left_inv := pack_cf, right_inv := fun a => by ext; simp }

@[simp] lemma coordinates_apply (p : Jet n R) (i : Fin n) :
    coordinates p i = cf i p := rfl

@[simp] lemma coordinates_symm_apply (a : Fin n → R) :
    coordinates.symm a = pack a := rfl

lemma cf_mul (p q : Jet n R) (i : Fin n) :
    cf i (p * q) = ∑ j : Fin n, cf i (p * ind ^ j.val) * cf j q := by
  conv_lhs => rw [expand q, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (con n (cf j q)), ← mul_assoc, cf_mul_con]

def diff (i : Fin n) (j : ℕ) : Fin n := ⟨i.val - j, by omega⟩

@[simp] lemma diff_val (i : Fin n) (j : ℕ) : (diff i j).val = i.val - j := rfl

lemma cf_mul_ind_pow (p : Jet n R) (i : Fin n) (j : ℕ) :
    cf i (p * ind ^ j) = if j ≤ i.val then cf (diff i j) p else 0 := by
  obtain ⟨p, rfl⟩ := trunc_surj p
  rw [← trunc_X, ← map_pow, ← map_mul, cf_trunc, cf_trunc, coeff_mul_X_pow', diff_val]

lemma convolution (p q : Jet n R) (i : Fin n) :
    cf i (p * q) = ∑ j : Fin n, if j.val ≤ i.val then cf (diff i j) p * cf j q else 0 := by
  simp [cf_mul p q, cf_mul_ind_pow, ite_mul]

lemma pow_nil {p : Jet n R} (h : ind ∣ p) : p ^ n = 0 :=
  zero_dvd_iff.mp (by simpa only [ind_pow] using pow_dvd_pow_of_dvd h n)

section lift

variable (f : R →+* S) {y : S} (hy : y ^ n = 0)

def lift (hy : y ^ n = 0) : Jet n R →+* S :=
  AdjoinRoot.lift f y (by simpa)

@[simp] lemma lift_con (r : R) : lift f hy (con n r) = f r :=
  AdjoinRoot.lift_of _

@[simp] lemma lift_ind : lift f hy ind = y := AdjoinRoot.lift_root _

lemma lift_trunc (p : R[X]) : lift f hy (trunc n p) = p.eval₂ f y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k r => simp [trunc, Polynomial.eval₂_monomial, algebraMap_eq]

end lift

lemma ring_ext {F G : Type*} [FunLike F (Jet n R) S] [RingHomClass F (Jet n R) S]
    [FunLike G (Jet n R) S] [RingHomClass G (Jet n R) S] (f : F) (g : G)
    (hc : ∀ r, f (con n r) = g (con n r))
    (hi : f ind = g ind) (p : Jet n R) : f p = g p := by
  rw [expand p]; simp only [map_sum, map_mul, hc, map_pow, hi]

lemma lift_apply (f : R →+* S) {y : S} (hy : y ^ n = 0) (p : Jet n R) :
    lift f hy p = ∑ i : Fin n, f (cf i p) * y ^ i.val := by
  conv_lhs => rw [expand p]
  simp

section

variable (n) [NeZero n]

def augmentation : Jet n R →+* R :=
  lift (RingHom.id _) (zero_pow (NeZero.ne n))

@[simp] lemma augmentation_con (r : R) : augmentation n (con n r) = r := lift_con _ _ _
@[simp] lemma augmentation_ind : augmentation n (R := R) ind = 0 := lift_ind _ _

variable {n}

lemma augmentation_eq (p : Jet n R) : augmentation n p = cf 0 p := by
  rw [augmentation, lift_apply]; simp [zero_pow_eq]

lemma cf_zero_mul (p q : Jet n R) : cf 0 (p * q) = cf 0 p * cf 0 q := by
  simp only [← augmentation_eq, map_mul]

lemma ind_dvd {p : Jet n R} : ind ∣ p ↔ cf 0 p = 0 := by
  constructor
  · rintro ⟨p, rfl⟩; simp [← augmentation_eq]
  obtain ⟨p, rfl⟩ := trunc_surj p
  rw [cf_trunc, Fin.val_zero, ← X_dvd_iff, ← trunc_X]
  exact map_dvd _

lemma unit {p : Jet n R} : IsUnit p ↔ IsUnit (cf 0 p) := by
  refine ⟨fun h => augmentation_eq p ▸ h.map (augmentation n), fun h => ?_⟩
  have nil : IsNilpotent (p - con n (cf 0 p)) :=
    ⟨_, pow_nil (ind_dvd.mpr (by simp))⟩
  simpa using nil.isUnit_add_left_of_commute (h.map (con n)) (Commute.all _ _)

end

section

variable [Algebra R S] {y : S} (hy : y ^ n = 0)

def subst (hy : y ^ n = 0) : Jet n R →ₐ[R] S :=
  { toRingHom := lift (algebraMap R S) hy, commutes' := fun r => lift_con _ hy r }

@[simp] lemma subst_con (r : R) : subst hy (con n r) = algebraMap R S r := lift_con _ hy r
@[simp] lemma subst_ind : subst (R := R) hy ind = y := lift_ind _ hy
lemma subst_trunc (p : R[X]) : subst hy (trunc n p) = aeval y p := lift_trunc _ hy p
lemma subst_apply (p : Jet n R) :
    subst hy p = ∑ i : Fin n, algebraMap R S (cf i p) * y ^ i.val := lift_apply _ hy p

end

@[simp] lemma subst_id (p : Jet n R) : subst (ind_pow (n := n) (R := R)) p = p :=
  ring_ext _ (RingHom.id _) (by simp [algebraMap_eq]) (by simp) p

section lower

variable (h : m ≤ n)

lemma ind_pow_of_le (h : m ≤ n) : (ind : Jet m R) ^ n = 0 :=
  pow_eq_zero_of_le h ind_pow

def lower (h : m ≤ n) : Jet n R →ₐ[R] Jet m R := subst (ind_pow_of_le h)

@[simp] lemma lower_con (r : R) : lower h (con n r) = con m r := subst_con (ind_pow_of_le h) r
@[simp] lemma lower_ind : lower (R := R) h ind = ind := subst_ind (ind_pow_of_le h)
@[simp] lemma lower_trunc (p : R[X]) : lower h (trunc n p) = trunc m p := subst_trunc (ind_pow_of_le h) p

@[simp] lemma cf_lower (p : Jet n R) (i : Fin m) :
    cf i (lower h p) = cf (Fin.castLE h i) p := by
  obtain ⟨p, rfl⟩ := trunc_surj p; simp

end lower

section

variable (f : R →+* S)

def extend : Jet n R →+* Jet n S := lift ((con n).comp f) ind_pow

@[simp] lemma extend_con (r : R) : extend f (con n r) = con n (f r) :=
  lift_con ((con n).comp f) ind_pow _

@[simp] lemma extend_ind : extend (n := n) f ind = ind :=
  lift_ind ((con n).comp f) ind_pow

@[simp] lemma cf_extend (p : Jet n R) (i : Fin n) :
    cf i (extend f p) = f (cf i p) := by
  rw [extend, lift_apply]; simp [Fin.val_inj]

lemma extend_inj (h : Function.Injective f) :
    Function.Injective (extend (n := n) f) := by
  intro p q hpq
  apply ext; intro i
  apply h
  rw [← cf_extend, ← cf_extend, hpq]

@[simp] lemma extend_trunc (p : R[X]) : extend f (trunc n p) = trunc n (p.map f) := by
  apply ext; intro i; simp

lemma extend_eq (p : Jet n R) (q : Jet n S) :
    extend f p = q ↔ ∀ i, f (cf i p) = cf i q := by
  constructor
  · rintro rfl i; exact (cf_extend f p i).symm
  · intro h; apply ext; intro i; rw [cf_extend]; exact h i

end

def swap : Jet n (Jet m R) →+* Jet m (Jet n R) :=
  lift (extend (con n)) (show con m (ind : Jet n R) ^ n = 0 by rw [← map_pow]; simp)

@[simp] lemma swap_con (p : Jet m R) : swap (con n p) = extend (con n) p := by
  rw [swap, lift_con]

@[simp] lemma swap_ind : swap (ind : Jet n (Jet m R)) = con m ind := by
  rw [swap, lift_ind]

@[simp] lemma cf_swap (p : Jet n (Jet m R)) (i : Fin n) (j : Fin m) :
    cf i (cf j (swap p)) = cf j (cf i p) := by
  rw [swap, lift_apply]; simp [← map_pow, Fin.val_inj]

@[simp] lemma swap_swap (p : Jet n (Jet m R)) : swap (swap p) = p := by
  apply ext; intro i; apply ext; intro j; simp

/-! ## Toeplitz and flatten (Jets.Toeplitz) -/

open Matrix Module

def basis : Basis (Fin n) R (Jet n R) := Basis.ofEquivFun coordinates

@[simp] lemma basis_apply (i : Fin n) : basis (R := R) i = ind ^ i.val := by
  apply ext; intro j; simp [basis, Pi.single_apply, Fin.val_inj]

@[simp] lemma basis_repr (p : Jet n R) (i : Fin n) : basis.repr p i = cf i p := rfl

def regular : Jet n R →ₐ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.toMatrixAlgEquiv basis).toAlgHom.comp (Algebra.lmul _ _)

lemma regular_apply (p : Jet n R) (i j : Fin n) :
    regular p i j = cf i (p * ind ^ j.val) := by
  change LinearMap.toMatrix basis basis ((Algebra.lmul R _) p) i j = _
  rw [LinearMap.toMatrix_apply, basis_apply]; rfl

def scan : End R (Jet n R) ≃ₐ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.toMatrixAlgEquiv basis).trans (Matrix.reindexAlgEquiv _ _ Fin.revPerm)

lemma scan_apply (L : End R (Jet n R)) (i j : Fin n) :
    scan L i j = cf i.rev (L (ind ^ j.rev.val)) := by
  change LinearMap.toMatrix basis basis L i.rev j.rev = _
  rw [LinearMap.toMatrix_apply, basis_apply]; rfl

def toe : Jet n R →ₐ[R] Matrix (Fin n) (Fin n) R :=
  scan.toAlgHom.comp (Algebra.lmul _ _)

lemma toe_apply (p : Jet n R) (i j : Fin n) :
    toe p i j = cf i.rev (p * ind ^ j.rev.val) :=
  scan_apply ((Algebra.lmul R _) p) _ _

lemma toe_coeff (p : Jet n R) (i j : Fin n) :
    toe p i j = if i ≤ j then cf (diff j i) p else 0 := by
  rw [toe_apply, cf_mul_ind_pow]
  have he : diff i.rev j.rev = diff j i := Fin.ext (by simp; omega)
  simp only [he, ← Fin.le_def, Fin.rev_le_rev]

@[simp] lemma toe_con_apply (c : R) (i j : Fin n) :
    toe (con n c) i j = if i = j then c else 0 := by
  simp only [toe_apply, cf_con_mul, cf_ind_pow, Fin.val_inj]; simp

lemma toe_extend (f : R →+* S) (p : Jet n R) (i j : Fin n) :
    toe (extend f p) i j = f (toe p i j) := by simp [toe_coeff, apply_ite f]

lemma scan_toe (s : Jet n R →ₐ[R] Jet n R) (p : Jet n R) :
    scan s.toLinearMap * toe p = toe (s p) * scan s.toLinearMap := by
  change scan _ * scan ((Algebra.lmul R _) _) = scan ((Algebra.lmul R _) _) * scan _
  rw [← map_mul, ← map_mul]
  congr 1
  exact LinearMap.ext fun q => show s (p * q) = _ from map_mul s p q

lemma scan_upper (s : Jet n R →ₐ[R] Jet n R) (h : ind ∣ s ind)
    {i j : Fin n} (hj : j < i) : scan s.toLinearMap i j = 0 := by
  obtain ⟨q, h⟩ := h
  rw [scan_apply, AlgHom.toLinearMap_apply, map_pow, h, mul_pow, mul_comm,
    cf_mul_ind_pow, ite_eq_right]
  exact not_le_of_gt (Fin.rev_lt_rev.mpr hj)

lemma scan_unit (s : Jet n R ≃ₐ[R] Jet n R) :
    IsUnit (scan s.toAlgHom.toLinearMap) :=
  (show IsUnit (s.toAlgHom.toLinearMap : End R (Jet n R)) from
    ⟨⟨_, s.symm.toAlgHom.toLinearMap, LinearMap.ext s.apply_symm_apply,
        LinearMap.ext s.symm_apply_apply⟩, rfl⟩).map scan

def flatten {ι κ : Type*} (M : Matrix ι κ (Jet n R)) : Matrix (ι × Fin n) (κ × Fin n) R :=
  Matrix.comp _ _ _ _ _ (M.map toe)

lemma flatten_apply {ι κ : Type*} (M : Matrix ι κ (Jet n R)) (i : ι × Fin n) (j : κ × Fin n) :
    flatten M i j = toe (M i.1 j.1) i.2 j.2 := rfl

lemma flatten_mul {ι κ ν : Type*} [Fintype κ] (M : Matrix ι κ (Jet n R)) (N : Matrix κ ν (Jet n R)) :
    flatten (M * N) = flatten M * flatten N := by
  ext
  simp [flatten_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

def flat {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι (Jet n R) →+* Matrix (ι × Fin n) (ι × Fin n) R :=
  (Matrix.compRingEquiv ι (Fin n) R).toRingHom.comp toe.toRingHom.mapMatrix

lemma flat_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Jet n R)) (i j : ι × Fin n) :
    flat M i j = toe (M i.1 j.1) i.2 j.2 := rfl

lemma flat_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Jet n R)) (i j : ι × Fin n) :
    flat M i j = if i.2 ≤ j.2 then cf (diff j.2 i.2) (M i.1 j.1) else 0 := by
  rw [flat_apply, toe_coeff]

lemma flat_extend {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : R →+* S) (M : Matrix ι ι (Jet n R)) :
    flat (M.map (extend f)) = (flat M).map f := by
  ext; simp [flat_apply, toe_extend]

end Jet

/-! ## Matrix rank helpers (Jets.Rank) -/

section Rank

open Matrix Classical

variable {ι K L : Type*} [Fintype ι] [Field K] [Field L]

private lemma rank_eq (A : Matrix ι ι K) : (A.rank : Cardinal) = (Matrix.toLin' A).rank :=
  Module.finrank_eq_rank _ _

lemma rank_add (A B : Matrix ι ι K) : (A + B).rank ≤ A.rank + B.rank := by
  simpa only [← map_add, ← rank_eq, ← Nat.cast_add, Nat.cast_le] using
    LinearMap.rank_add_le (Matrix.toLin' A) (Matrix.toLin' B)

lemma rank_sum {α : Type*} (s : Finset α) (A : α → Matrix ι ι K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  simpa only [← map_sum, ← rank_eq, ← Nat.cast_sum, Nat.cast_le] using
    LinearMap.rank_finsetSum_le s (fun i => Matrix.toLin' (A i))

lemma rank_scalar (c : K) (A : Matrix ι ι K) : (c • A).rank ≤ A.rank := by
  simpa using rank_mul_le_right (c • (1 : Matrix ι ι K)) A

open Matrix.TransvectionStruct in
lemma rank_map (f : K →+* L) (M : Matrix ι ι K) : (M.map f).rank = M.rank := by
  obtain ⟨l, r, d, h⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have a (l : List (TransvectionStruct ι K)) : IsUnit (l.map toMatrix).prod.det := by
    rw [det_toMatrix_prod]; exact isUnit_one
  have b (l : List (TransvectionStruct ι K)) : IsUnit ((l.map toMatrix).prod.map f).det := by
    change IsUnit (f.mapMatrix (l.map toMatrix).prod).det
    rw [← f.map_det]
    exact (a l).map f
  have e : (diagonal d).map f = diagonal (fun i => f (d i)) := by
    ext i j; simp [diagonal_apply, apply_ite f]
  rw [h, rank_mul_eq_left_of_isUnit_det _ _ (a r), rank_mul_eq_right_of_isUnit_det _ _ (a l),
    Matrix.map_mul, Matrix.map_mul, rank_mul_eq_left_of_isUnit_det _ _ (b r),
    rank_mul_eq_right_of_isUnit_det _ _ (b l), e, rank_diagonal, rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)

lemma rank_rows {α : Type*} [Fintype α] (row : ι → α) (A : α → Matrix ι ι K) :
    (Matrix.of fun i j => A (row i) i j).rank ≤ ∑ a, (A a).rank := by
  let D (a : α) := diagonal (fun i => if row i = a then (1 : K) else 0)
  have : (Matrix.of fun i j => A (row i) i j) = ∑ a, D a * A a := by
    ext; simp [Matrix.sum_apply, D]
  rw [this]
  exact (rank_sum _ _).trans (Finset.sum_le_sum fun _ _ => rank_mul_le_right _ _)

lemma rank_same_rows (A B : Matrix ι ι K) (s : Finset ι)
    (h : ∀ i ∉ s, ∀ j, A i j = B i j) : A.rank ≤ s.card + B.rank := by
  let d i := if i ∈ s then (1 : K) else 0
  have : A = diagonal d * (A - B) + B := by
    ext i j
    by_cases hi : i ∈ s
    · simp [d, hi]
    · simp [d, hi, h i hi]
  rw [this]
  apply (rank_add _ _).trans
  apply Nat.add_le_add_right
  apply (rank_mul_le_left _ _).trans
  rw [rank_diagonal, ← Fintype.card_coe]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp [d])).le

end Rank

/-! ## Replication with padding (SF.Jets.Tiling) -/

namespace Raw

open Matrix Classical

structure Tile (I J : Type) where
  n : ℕ
  f : I × Fin n ↪ J

namespace Tile

variable {I J R : Type} (t : Tile I J)

def put (s : Fin t.n) (i : I) : J := t.f (i, s)

abbrev Spare := {j // j ∉ Set.range t.f}

def split : (I × Fin t.n) ⊕ t.Spare ≃ J :=
  ((Equiv.ofInjective _ t.f.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range t.f))

@[simp] lemma split_left (i : I) (s : Fin t.n) : t.split (.inl (i, s)) = t.put s i := rfl
@[simp] lemma split_right (r : t.Spare) : t.split (.inr r) = r.val := rfl
lemma split_put (s : Fin t.n) (i : I) : t.split.symm (t.put s i) = .inl (i, s) :=
  t.split.symm_apply_apply (.inl (i, s))
lemma split_spare (r : t.Spare) : t.split.symm r.val = .inr r :=
  t.split.symm_apply_apply (.inr r)
lemma put_inj (s : Fin t.n) : Function.Injective (t.put s) :=
  fun _ _ he => congrArg Prod.fst (t.f.injective he)

def Far (x y : J) : Prop := x ≠ y ∧ ¬ ∃ s i j, x = t.put s i ∧ y = t.put s j

lemma entry (x y : J) :
    (∃ s i j, x = t.put s i ∧ y = t.put s j) ∨ (∃ r : t.Spare, x = r ∧ y = r) ∨ t.Far x y := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  rcases eq_or_ne x y with rfl | hne
  · obtain ⟨(⟨i, s⟩ | r), rfl⟩ := t.split.surjective x
    · exact (h ⟨s, i, i, rfl, rfl⟩).elim
    · exact .inl ⟨r, rfl, rfl⟩
  · exact .inr ⟨hne, h⟩

section
variable [DecidableEq J]

def pad [Zero R] (M : Matrix I I R) (d : t.Spare → R) : Matrix J J R :=
  reindex t.split t.split (fromBlocks (blockDiagonal (fun _ => M)) 0 0 (diagonal d))

section
variable [Zero R] (M : Matrix I I R) (d : t.Spare → R)

@[simp] lemma pad_put (s : Fin t.n) (i j : I) : t.pad M d (t.put s i) (t.put s j) = M i j := by
  simp [pad, split_put]

@[simp] lemma pad_spare (r : t.Spare) : t.pad M d r r = d r := by
  simp [pad, split_spare]

lemma Far.pad {t : Tile I J} {x y : J} (h : t.Far x y)
    (M : Matrix I I R) (d : t.Spare → R) : t.pad M d x y = 0 := by
  obtain ⟨x, rfl⟩ := t.split.surjective x
  obtain ⟨y, rfl⟩ := t.split.surjective y
  rw [Tile.pad, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with ⟨i, s⟩ | r <;> rcases y with ⟨j, l⟩ | r' <;> try rfl
  · rw [fromBlocks_apply₁₁, blockDiagonal_apply, ite_eq_right]
    rintro (rfl : s = l); exact h.2 ⟨s, i, j, rfl, rfl⟩
  · exact diagonal_apply_ne _ fun he => h.1 (by rw [he])

end

lemma pad_sub [AddGroup R] (M N : Matrix I I R) (d e : t.Spare → R) :
    t.pad (M - N) (d - e) = t.pad M d - t.pad N e := by
  ext x y
  rcases t.entry x y with ⟨s, i, j, rfl, rfl⟩ | ⟨r, rfl, rfl⟩ | h
  · simp
  · simp
  · simp [h.pad]

lemma pad_one [DecidableEq I] [Zero R] [One R] : t.pad (1 : Matrix I I R) 1 = 1 := by
  ext x y
  rcases t.entry x y with ⟨s, i, j, rfl, rfl⟩ | ⟨r, rfl, rfl⟩ | h
  · simp [Matrix.one_apply, (t.put_inj s).eq_iff]
  · simp
  · simp [h.pad, h.1]

variable [Fintype I] [Fintype J]

lemma pad_mul [CommRing R] (M N : Matrix I I R) (d e : t.Spare → R) :
    t.pad (M * N) (d * e) = t.pad M d * t.pad N e := by
  unfold pad
  rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp [diagonal_mul_diagonal, ← blockDiagonal_mul]
  rfl

lemma det_pad [CommRing R] [DecidableEq I] (M : Matrix I I R) :
    (t.pad M 1).det = M.det ^ t.n := by
  rw [pad, det_reindex_self, det_fromBlocks_zero₁₂, det_blockDiagonal]; simp

lemma unit_pad [CommRing R] [DecidableEq I] {M : Matrix I I R} (h : IsUnit M) :
    IsUnit (t.pad M 1) := by
  rw [isUnit_iff_isUnit_det, det_pad]
  exact ((isUnit_iff_isUnit_det _).mp h).pow _

variable [Field R]

private lemma rank_count {A : Type} [Fintype A] [DecidableEq A]
    (M : Matrix A A R) (h : M.IsDiag) :
    M.rank = ∑ x, if M x x ≠ 0 then 1 else 0 := by
  conv_lhs => rw [← h.diagonal_diag]
  rw [rank_diagonal, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
  rfl

private lemma rank_pad_diag [DecidableEq I] (M : Matrix I I R) (h : M.IsDiag)
    (d : t.Spare → R) :
    (t.pad M d).rank = t.n * M.rank + ∑ x, if d x ≠ 0 then 1 else 0 := by
  have h' : (t.pad M d).IsDiag := by
    intro x y hne
    rcases t.entry x y with ⟨s, i, j, rfl, rfl⟩ | ⟨r, rfl, rfl⟩ | hf
    · rw [pad_put]; exact h (by rintro rfl; exact hne rfl)
    · simp at hne
    · exact hf.pad _ _
  rw [rank_count _ h', rank_count _ h, ← t.split.sum_comp,
    Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  simp only [split_left, split_right, pad_put, pad_spare]
  simp

open Matrix.TransvectionStruct in
private lemma rank_pad (M : Matrix I I R) (d : t.Spare → R) :
    (t.pad M d).rank = t.n * M.rank + ∑ x, if d x ≠ 0 then 1 else 0 := by
  obtain ⟨l, r, a, e⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hd (l : List (TransvectionStruct I R)) : IsUnit (l.map toMatrix).prod.det := by simp
  have hd' (l : List (TransvectionStruct I R)) :
      IsUnit (t.pad (l.map toMatrix).prod 1).det := by
    rw [det_pad]; exact (hd l).pow _
  rw [e]
  conv_lhs => rw [show d = 1 * d * 1 by simp, pad_mul, pad_mul]
  rw [rank_mul_eq_left_of_isUnit_det _ _ (hd r),
    rank_mul_eq_left_of_isUnit_det _ _ (hd' r),
    rank_mul_eq_right_of_isUnit_det _ _ (hd l),
    rank_mul_eq_right_of_isUnit_det _ _ (hd' l)]
  exact t.rank_pad_diag _ (isDiag_diagonal _) _

lemma rank_pad_zero (M : Matrix I I R) : (t.pad M 0).rank = t.n * M.rank := by
  rw [rank_pad]; simp

lemma rank_pad_le (M : Matrix I I R) (d : t.Spare → R) :
    (t.pad M d).rank ≤ t.n * M.rank + Nat.card t.Spare := by
  rw [rank_pad, Nat.card_eq_fintype_card, Finset.sum_boole, Nat.cast_id]
  exact Nat.add_le_add_left (Finset.card_le_univ _) _

end

section

variable [Fintype I] [Fintype J]

lemma card : t.n * Fintype.card I + Nat.card t.Spare = Fintype.card J := by
  simpa [Nat.card_eq_fintype_card, mul_comm] using Nat.card_congr t.split

lemma card_le : t.n * Fintype.card I ≤ Fintype.card J :=
  (Nat.le_add_right _ _).trans_eq t.card

def Dense (ε : ℝ) : Prop :=
  (1 - ε) * Fintype.card J ≤ t.n * (Fintype.card I : ℝ)

lemma spare_le {ε : ℝ} (h : t.Dense ε) :
    (Nat.card t.Spare : ℝ) ≤ ε * Fintype.card J := by
  unfold Dense at h
  have hc := congrArg (Nat.cast (R := ℝ)) t.card
  push_cast at hc
  linarith

variable [Field R] {M : Matrix I I R} {ε : ℝ}

private lemma rank_calc (h : (M.rank : ℝ) ≤ ε * Fintype.card I) (hε : 0 ≤ ε) :
    ((t.n * M.rank : ℕ) : ℝ) ≤ ε * Fintype.card J := by
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t.n)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast t.card_le) hε

variable [DecidableEq J]

lemma rank_ratio_zero (h : (M.rank : ℝ) ≤ ε * Fintype.card I) (hε : 0 ≤ ε) :
    ((t.pad M 0).rank : ℝ) ≤ ε * Fintype.card J := by
  rw [rank_pad_zero]; exact t.rank_calc h hε

lemma rank_ratio {δ : ℝ} (h : (M.rank : ℝ) ≤ ε * Fintype.card I)
    (hε : 0 ≤ ε) (hd : t.Dense δ) (d : t.Spare → R) :
    ((t.pad M d).rank : ℝ) ≤ (ε + δ) * Fintype.card J := by
  rw [add_mul]
  apply le_trans _ (add_le_add (t.rank_calc h hε) (t.spare_le hd))
  exact_mod_cast t.rank_pad_le M d

end

def pre (X : Type) : Tile (X × I) (X × J) where
  n := t.n
  f := (Equiv.prodAssoc _ _ _).toEmbedding.trans ((Function.Embedding.refl X).prodMap t.f)

def post (X : Type) : Tile (I × X) (J × X) where
  n := t.n
  f := ((Equiv.prodComm I X).toEmbedding.prodMap (Function.Embedding.refl _)).trans
    ((t.pre X).f.trans (Equiv.prodComm X J).toEmbedding)

variable {X : Type}

lemma put_pre (s : Fin t.n) (x : X × I) : (t.pre X).put s x = (x.1, t.put s x.2) := rfl
lemma put_post (s : Fin t.n) (x : I × X) : (t.post X).put s x = (t.put s x.1, x.2) := rfl

lemma Far.post {t : Tile I J} {u v : J} (h : t.Far u v) (x y : X) :
    (t.post X).Far (u, x) (v, y) := by
  refine ⟨fun e => h.1 (congrArg Prod.fst e), ?_⟩
  rintro ⟨s, i, j, he, hf⟩
  exact h.2 ⟨s, i.1, j.1, congrArg Prod.fst he, congrArg Prod.fst hf⟩

lemma pad_post_spare [DecidableEq J] [DecidableEq X] [Zero R] [One R]
    (M : Matrix (I × X) (I × X) R) (r : t.Spare) (x y : X) :
    (t.post X).pad M 1 (r, x) (r, y) = if x = y then 1 else 0 := by
  have hn : (r.val, x) ∉ Set.range (t.post X).f := by
    rintro ⟨⟨⟨i, z⟩, s⟩, he⟩
    exact r.property ⟨(i, s), congrArg Prod.fst he⟩
  split
  · subst y; exact (t.post X).pad_spare M 1 ⟨_, hn⟩
  · refine Far.pad ⟨by simp [*], ?_⟩ M 1
    rintro ⟨s, i, _, he, -⟩
    exact hn ⟨(i, s), he.symm⟩

variable {t} [Fintype I] [Fintype J] {ε : ℝ}

lemma Dense.pre (h : t.Dense ε) (X : Type) [Fintype X] : (t.pre X).Dense ε := by
  rw [Dense, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_left_comm (1 - ε), mul_left_comm (↑(t.pre X).n : ℝ)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

lemma Dense.post (h : t.Dense ε) (X : Type) [Fintype X] : (t.post X).Dense ε := by
  rw [Dense, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end Tile
end Raw

end Conjectures.Bsd.ShaAvJetsComplete
