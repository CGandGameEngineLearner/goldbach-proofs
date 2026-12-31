
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring
open Polynomial Matrix

noncomputable section
namespace LFInfra.Excursion

namespace Newton
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable (A : Matrix ι ι K)

private def shift (p : K[X]) : K[X] →+* K[X][X] :=
  (compRingHom (C X - X * C p)).comp (mapRingHom C)

private lemma shift_linear (p q : K[X]) :
    (shift p q).coeff 1 = -(p * derivative q) := by
  change ((q.map C).comp (C X - X * C p)).coeff 1 = _
  rw [← show ∀ f : K[X][X], (derivative f).eval 0 = f.coeff 1 from
    fun f => by simp [← coeff_zero_eq_eval_zero, coeff_derivative]]
  rw [derivative_comp, derivative_map, eval_mul, eval_comp]
  simp [eval_map, eval₂_C_X]

private lemma smap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (M : Matrix ι ι R) : f.mapMatrix (a • M) = f a • f.mapMatrix M := by
  ext i j
  simp [smul_eq_mul]

private def B := (1 : Matrix ι ι K[X]) - (X : K[X]) • A.map C

private lemma shift_B : (shift A.charpolyRev).mapMatrix (B A) =
    C.mapMatrix (B A) * (1 + (X : K[X][X]) • (C.mapMatrix ((B A).adjugate * A.map C))) := by
  let F := shift A.charpolyRev
  have fx : F X = C X - X * C A.charpolyRev := by simp [F, shift]
  have fa : F.mapMatrix (A.map C) = C.mapMatrix (A.map C) := by
    ext i j
    simp [F, shift]
  rw [map_mul, mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, ← map_mul,
    mul_adjugate, smap, map_one, Matrix.smul_mul, one_mul, smul_smul]
  change F.mapMatrix (1 - (X : K[X]) • A.map C) = C.mapMatrix (1 - (X : K[X]) • A.map C) +
    (X * C A.charpolyRev) • C.mapMatrix (A.map C)
  rw [map_sub, map_one, smap, fx, fa, map_sub, map_one, smap]
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Jacobi's formula for the reversed characteristic polynomial, over the base field. -/
private theorem derivative_rev :
    derivative A.charpolyRev = -trace ((B A).adjugate * A.map C) := by
  have hn : A.charpolyRev ≠ 0 := by
    intro h
    have := A.eval_charpolyRev
    simp [h] at this
  have h := shift_linear A.charpolyRev A.charpolyRev
  change ((shift A.charpolyRev) (B A).det).coeff 1 = _ at h
  rw [RingHom.map_det, shift_B, det_mul, ← RingHom.map_det, coeff_C_mul,
    RingHom.mapMatrix_apply, coeff_det_one_add_X_smul_one] at h
  apply mul_left_cancel₀ hn
  rw [mul_neg, ← neg_inj, neg_neg]
  exact h.symm


private def moment (j : ℕ) := trace ((B A).adjugate * (A.map C) ^ j)

private lemma step (j : ℕ) :
    moment A j = A.charpolyRev * C (trace (A ^ j)) + X * moment A (j+1) := by
  have h := adjugate_mul (B A)
  change (B A).adjugate * (1 - (X : K[X]) • A.map C) = A.charpolyRev • 1 at h
  rw [mul_sub, mul_one, Matrix.mul_smul, sub_eq_iff_eq_add] at h
  unfold moment
  nth_rw 1 [h]
  rw [add_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc, ← pow_succ',
    trace_add, trace_smul, trace_smul, ← Matrix.map_pow, ← AddMonoidHom.map_trace]
  rfl

private lemma expand (n j : ℕ) :
    (moment A j).coeff n = ∑ i ∈ Finset.range (n+1),
      A.charpolyRev.coeff (n-i) * trace (A ^ (i+j)) := by
  induction n generalizing j with
  | zero => simp [step A j]
  | succ n ih =>
    rw [step, coeff_add, coeff_mul_C, coeff_X_mul, ih, Finset.sum_range_succ' _ (n+1), add_comm]
    simp [add_comm, add_left_comm]

/-- Signed characteristic coefficient, with e₀ = 1. -/
def e (k : ℕ) := (-1 : K)^k * A.charpolyRev.coeff k

lemma e_coeff (k : ℕ) (hk : k ≤ Fintype.card ι) :
    e A k = (-1 : K)^k * A.charpoly.coeff (Fintype.card ι - k) := by
  rw [e, ← reverse_charpoly, coeff_reverse, charpoly_natDegree_eq_dim, revAt_le hk]

@[simp] lemma e_zero : e A 0 = 1 := by simp [e, coeff_zero_eq_eval_zero]

/-- Newton's recursion, indexed by i = j − 1. -/
theorem newton (n : ℕ) :
    (↑n + 1 : K) * e A (n+1) =
      ∑ i ∈ Finset.range (n+1), (-1 : K)^i * e A (n-i) * trace (A^(i+1)) := by
  have h := congrArg (fun p : K[X] => p.coeff n) (derivative_rev A)
  change (derivative A.charpolyRev).coeff n = (-trace ((B A).adjugate * A.map C)).coeff n at h
  rw [coeff_derivative, coeff_neg, ← pow_one (A.map C)] at h
  rw [show trace ((B A).adjugate * A.map C ^ 1) = moment A 1 from rfl, expand] at h
  unfold e
  rw [← mul_assoc, mul_comm (↑n + 1 : K), mul_assoc, mul_comm (↑n + 1 : K), h, pow_succ,
    mul_neg, mul_neg_one, neg_mul, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ
    (Finset.mem_range.mp hi)), mul_assoc]


variable (D : Matrix ι ι K)

theorem traces_of_charpoly (h : A.charpoly = D.charpoly) (k : ℕ) :
    trace (A^k) = trace (D^k) := by
  have he : ∀ m, e A m = e D m := fun m => by simp only [e, ← reverse_charpoly, h]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ n =>
      have H := newton A n
      rw [he, newton D, Finset.sum_range_succ, Finset.sum_range_succ] at H
      have hl : (∑ i ∈ Finset.range n, (-1 : K)^i * e D (n-i) * trace (D^(i+1))) =
          ∑ i ∈ Finset.range n, (-1 : K)^i * e A (n-i) * trace (A^(i+1)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [he, ih (i+1) (Nat.succ_lt_succ (Finset.mem_range.mp hi))]
      rw [hl, add_right_inj, Nat.sub_self, e_zero, e_zero, mul_one] at H
      exact (mul_left_cancel₀ (by simp) H).symm

theorem charpoly_iff [CharZero K] :
    A.charpoly = D.charpoly ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → trace (A^k) = trace (D^k) := by
  refine ⟨fun h k _ _ => traces_of_charpoly A D h k, fun h => ?_⟩
  have he : ∀ k ≤ Fintype.card ι, e A k = e D k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => simp
      | succ n =>
        apply mul_left_cancel₀ (show (↑n + 1 : K) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
        rw [newton, newton]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [ih (n-i) (by omega) (by omega), h (i+1) (by omega) (by omega)]
  ext k
  by_cases hk : k ≤ Fintype.card ι
  · have H := he (Fintype.card ι - k) (Nat.sub_le _ _)
    rw [e_coeff _ _ (Nat.sub_le _ _), e_coeff _ _ (Nat.sub_le _ _), Nat.sub_sub_self hk] at H
    exact mul_left_cancel₀ (by simp) H
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using Nat.lt_of_not_ge hk : A.charpoly.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by simpa using Nat.lt_of_not_ge hk : D.charpoly.natDegree < k)]

end Newton
end LFInfra.Excursion
