
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Defs


/-! Products along a cyclic path and traces of powers. The column index is the
source, so new blocks multiply on the left. -/
noncomputable section
namespace LFInfra.SatakeIC

open Matrix Finset
open scoped Fin.CommRing

variable {d : ℕ} [NeZero d] {ι R : Type*} [CommRing R]
  (A : Fin d → Matrix ι ι R)

/-- The linear map from summand j to summand j+1 is A j. -/
def frobenius : Matrix (Fin d × ι) (Fin d × ι) R :=
  Matrix.of fun i j => if i.1 = j.1 + 1 then A j.1 i.2 j.2 else 0

theorem frobenius_apply (i j : Fin d) (a b : ι) :
    frobenius A (i,a) (j,b) = if i = j + 1 then A j a b else 0 := rfl

variable [Fintype ι] [DecidableEq ι]

/-- Transport over r edges starting at i. -/
def transport (i : Fin d) : ℕ → Matrix ι ι R
  | 0 => 1
  | r + 1 => A (i + (r : Fin d)) * transport i r

/-- In ordinary product notat this is A(d-1) ⋯ A(1) A(0). -/
def monodromy := transport A 0 d

theorem transport_add (i : Fin d) (r t : ℕ) :
    transport A i (r + t) = transport A (i + (r : Fin d)) t * transport A i r := by
  induction t with
  | zero => simp [transport]
  | succ t ih =>
    rw [← Nat.add_assoc, transport, transport, ih, Nat.cast_add, add_assoc, Matrix.mul_assoc]

theorem transport_laps (m : ℕ) : transport A 0 (d * m) = monodromy A ^ m := by
  induction m with
  | zero => simp [transport]
  | succ m ih =>
    rw [Nat.mul_succ, transport_add, ih, pow_succ']
    simp [monodromy, Fin.natCast_self]

theorem frobenius_pow (r : ℕ) (i j : Fin d) (a b : ι) :
    (frobenius A ^ r) (i,a) (j,b) =
      if i = j + (r : Fin d) then transport A j r a b else 0 := by
  induction r generalizing i a with
  | zero =>
    by_cases e : i = j <;> simp [transport, Matrix.one_apply, Prod.mk.injEq, e]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [ih, mul_ite, mul_zero, ← Finset.ite_sum_zero, Fintype.sum_ite_eq',
      frobenius_apply, ite_mul, zero_mul, Nat.cast_succ, ← add_assoc, transport, Matrix.mul_apply]

theorem trace_not_dvd {r : ℕ} (h : ¬d ∣ r) : (frobenius A ^ r).trace = 0 := by
  have e : (r : Fin d) ≠ 0 := mt Fin.natCast_eq_zero.mp h
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp [diag_apply, frobenius_pow, e]

theorem trace_transport_rotate (i : Fin d) {r : ℕ} (h : d ∣ r) :
    (transport A (i+1) r).trace = (transport A i r).trace := by
  cases r with
  | zero => rfl
  | succ r =>
    have e : i + 1 + (r : Fin d) = i := by
      rw [add_assoc, add_comm (1 : Fin d), ← Nat.cast_succ, Fin.natCast_eq_zero.mpr h, add_zero]
    calc
      _ = (A i * transport A (i+1) r).trace := by rw [transport, e]
      _ = (transport A (i+1) r * A i).trace := Matrix.trace_mul_comm _ _
      _ = _ := by
        conv_rhs => rw [Nat.add_comm, transport_add]
        simp [transport]

theorem trace_transport_closed (i : Fin d) {r : ℕ} (h : d ∣ r) :
    (transport A i r).trace = (transport A 0 r).trace := by
  suffices ∀ n : ℕ, (transport A (n : Fin d) r).trace = (transport A 0 r).trace by
    simpa only [Fin.cast_val_eq_self] using this i.val
  intro n
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih => rw [Nat.cast_succ, trace_transport_rotate A _ h, ih]

theorem trace_laps (m : ℕ) :
    (frobenius A ^ (d * m)).trace = (d : R) * (monodromy A ^ m).trace := by
  have h : d ∣ d * m := dvd_mul_right _ _
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [diag_apply, frobenius_pow, Fin.natCast_eq_zero.mpr h, add_zero, ite_true]
  change (∑ i : Fin d, (transport A i (d * m)).trace) = _
  simp_rw [fun i => trace_transport_closed A i h, transport_laps]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end LFInfra.SatakeIC
