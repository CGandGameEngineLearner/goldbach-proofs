
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.CyclicTrace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Basic


/-! A cyclic shift is an open chain plus its closing row. Factoring out the
unitriangular open chain reduces the determinant by the rectangular Sylvester
identity, without inverting a block or a scalar. -/
noncomputable section
namespace LFInfra.SatakeIC

open Matrix Finset Polynomial
open scoped Fin.CommRing

variable {d : ℕ} [NeZero d] {ι R : Type*} [CommRing R]
  (A : Fin d → Matrix ι ι R)

namespace Chain

def cut : Matrix (Fin d × ι) (Fin d × ι) R :=
  Matrix.of fun i j => if i.1 = 0 then 0 else frobenius A i j

def closing : Matrix ι (Fin d × ι) R := Matrix.of fun a j => frobenius A (0,a) j

theorem cut_zero {i j : Fin d × ι} (h : i.1 ≤ j.1) : cut A i j = 0 := by
  simp only [cut, Matrix.of_apply, frobenius]
  split
  · rfl
  next hi =>
    apply ite_eq_right
    intro e
    have he : i.1 - 1 = j.1 := sub_eq_of_eq_add e
    have hv := Fin.val_sub_one_of_ne_zero hi
    rw [he] at hv
    have := Fin.val_ne_zero_iff.mpr hi
    have : i.1.val ≤ j.1.val := h
    omega

variable [Fintype ι] [DecidableEq ι]

theorem det_cut : (1 - cut A).det = 1 := by
  let b : Fin d × ι → (Fin d)ᵒᵈ := fun i => OrderDual.toDual i.1
  have ht : (1 - cut A).BlockTriangular b := by
    intro i j h
    have e : i.1 < j.1 := h
    have ne : i ≠ j := fun hij => e.ne (congrArg Prod.fst hij)
    rw [Matrix.sub_apply, Matrix.one_apply, ite_eq_right ne, cut_zero A e.le, sub_zero]
  rw [ht.det]
  apply prod_eq_one
  intro a _
  have hb : (1 - cut A).toSquareBlock b a = 1 := by
    ext i j
    change (1 - cut A) i.val j.val = _
    have he : i.val.1 = j.val.1 := congrArg OrderDual.ofDual (i.property.trans j.property.symm)
    rw [Matrix.sub_apply, cut_zero A he.le, sub_zero, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.val_inj]
  rw [hb, det_one]

/-- Column of initial path products, beginning with the identity. -/
def column : Matrix (Fin d × ι) ι R :=
  Matrix.of fun i b => transport A 0 i.1.val i.2 b

theorem column_next (r : ℕ) (hr : r < d) (a b : ι) :
    (frobenius A * column A) ((r : Fin d) + 1, a) b = transport A 0 (r + 1) a b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [frobenius_apply, add_left_inj, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Fintype.sum_ite_eq, column, Matrix.of_apply, Fin.val_cast_of_lt hr, transport, zero_add,
    Matrix.mul_apply]

theorem closing_column : closing A * column A = monodromy A := by
  have hd := NeZero.pos d
  ext a b
  have h := column_next A (d-1) (by omega) a b
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd, Fin.natCast_self] at h
  exact h

variable (d ι R) in
def start : Matrix (Fin d × ι) ι R :=
  Matrix.of fun i b => if i.1 = 0 then (1 : Matrix ι ι R) i.2 b else 0

theorem chain_column : (1 - cut A) * column A = start d ι R := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext ⟨i,a⟩ b
  rw [Matrix.sub_apply]
  by_cases hi : i = 0
  · subst i
    simp [Matrix.mul_apply, start, cut, column, transport]
  have hp := Fin.val_ne_zero_iff.mpr hi
  have h := column_next A (i.val-1) (by omega) a b
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), Fin.cast_val_eq_self] at h
  have e : (cut A * column A) (i,a) b = (frobenius A * column A) (i,a) b := by
    simp [Matrix.mul_apply, cut, hi]
  rw [e, h]
  simp [column, start, hi]

theorem close : cut A + start d ι R * closing A = frobenius A := by
  ext ⟨i,a⟩ j
  by_cases hi : i = 0
  · subst i
    simp [cut, start, closing, Matrix.mul_apply, Matrix.one_apply, ite_mul]
  · simp [cut, start, Matrix.mul_apply, hi]

theorem factor :
    1 - frobenius A = (1 - cut A) * (1 - column A * closing A) := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, chain_column, sub_sub, close]

end Chain

variable [Fintype ι] [DecidableEq ι]

theorem det_one_sub_frobenius : (1 - frobenius A).det = (1 - monodromy A).det := by
  rw [Chain.factor, det_mul, Chain.det_cut, one_mul, det_one_sub_mul_comm, Chain.closing_column]

variable {S : Type*} [CommRing S]

theorem transport_scaled (φ : R →+* S) (t : S) (i : Fin d) (r : ℕ) :
    transport (fun j => t • (A j).map φ) i r = t ^ r • (transport A i r).map φ := by
  induction r with
  | zero => simp [transport, Matrix.map_one _ (map_zero φ) (map_one φ)]
  | succ r ih =>
    rw [transport, transport, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ',
      Matrix.map_mul]

/-- Scalar extension and a weight per edge. This also gives the specialized
determinant at every t without a nonzero or invertibility condition. -/
theorem det_scaled (φ : R →+* S) (t : S) :
    (1 - t • (frobenius A).map φ).det = (1 - t ^ d • (monodromy A).map φ).det := by
  have h : frobenius (fun i => t • (A i).map φ) = t • (frobenius A).map φ := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [frobenius_apply, Matrix.smul_apply, Matrix.map_apply]
    split <;> simp
  rw [← h, det_one_sub_frobenius, monodromy, transport_scaled, monodromy]

/-- Closed-orbit Euler polynomial in R[X]. -/
theorem eulerFactor :
    (1 - (X : R[X]) • (frobenius A).map C).det = (1 - (X : R[X]) ^ d • (monodromy A).map C).det :=
  det_scaled A C X

end LFInfra.SatakeIC
