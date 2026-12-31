
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SchurBase
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerUnique
import Mathlib.Tactic.Ring


/-!
# Modulus and minuscule spherical operators

Throughout, Q is a chosen square root of the residue cardinality q.
-/

noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.CS

variable {n : ℕ}

/-- Number of free residue-field entries above the pivot columns. -/
def free (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, ((univ.filter fun j => i < j ∧ j ∉ S).card)

/-- Radial part of a minuscule Hecke operator on the dominant chamber. -/
def hecke (Q : ℂ) (r : ℕ) (W : (Fin n → ℤ) → ℂ) (μ : Fin n → ℤ) : ℂ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
    (Q ^ 2) ^ free S * W (fun i => μ i + if i ∈ S then 1 else 0)

/-- Integer exponent of Q in the square root of the Borel modulus. -/
def weight (μ : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j then μ j - μ i else 0

def halfModulus (Q : ℂ) (μ : Fin n → ℤ) : ℂ := Q ^ weight μ

theorem weight_add (μ ν : Fin n → ℤ) :
    weight (fun i => μ i + ν i) = weight μ + weight ν := by
  unfold weight
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> ring

/-- Ordered pair crossing from S to its complement. -/
def cross (S : Finset (Fin n)) (i j : Fin n) : ℤ :=
  if i ∈ S ∧ j ∉ S then 1 else 0

theorem cross_sum (S : Finset (Fin n)) :
    (∑ i, ∑ j, cross S i j) = ↑(S.card * (n - S.card)) := by
  have h (i : Fin n) : (∑ j, cross S i j) =
      if i ∈ S then ((n - S.card : ℕ) : ℤ) else 0 := by
    by_cases hi : i ∈ S
    · simp only [cross, hi, true_and, sum_boole, ite_true]
      have hs : univ.filter (fun j => j ∉ S) = univ \ S := by ext; simp
      rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    · simp [cross, hi]
  simp_rw [h]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Nat.cast_mul]

theorem free_sum (S : Finset (Fin n)) :
    (free S : ℤ) = ∑ i, ∑ j, if i < j then cross S i j else 0 := by
  have h (i : Fin n) : (∑ j, if i < j then cross S i j else 0) =
      if i ∈ S then (((univ.filter fun j => i < j ∧ j ∉ S).card) : ℤ) else 0 := by
    by_cases hi : i ∈ S
    · simp only [cross, hi, true_and, ite_true, ← sum_boole]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : i < j <;> simp [hj]
    · simp [cross, hi]
  simp_rw [h]
  rw [sum_ite_mem, univ_inter, free, Nat.cast_sum]

theorem cross_split (S : Finset (Fin n)) :
    (∑ i, ∑ j, if i < j then cross S i j + cross S j i else 0) =
      ↑(S.card * (n - S.card)) := by
  have hf (i j : Fin n) :
      (if i < j then cross S i j + cross S j i else 0) =
      (if i < j then cross S i j else 0) + (if i < j then cross S j i else 0) := by
    split <;> simp
  simp_rw [hf, sum_add_distrib]
  rw [sum_comm (f := fun i j => if i < j then cross S j i else 0),
    ← sum_add_distrib, ← cross_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · subst j; simp [cross]
  · simp [h, not_lt_of_ge h.le]

/-- Twice the number of free entries cancels the varying part of the
Borel modulus, leaving the constant r(n-r) of the Satake normalization. -/
theorem free_weight (S : Finset (Fin n)) :
    (↑(2 * free S) : ℤ) + weight (fun i => if i ∈ S then 1 else 0) =
      ↑(S.card * (n - S.card)) := by
  rw [Nat.cast_mul, free_sum, ← cross_split, weight, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases h : i < j <;>
    simp [h, hi, hj, cross]

theorem halfModulus_zero (Q : ℂ) : halfModulus Q (0 : Fin n → ℤ) = 1 := by
  simp [halfModulus, weight]

theorem halfModulus_ne {Q : ℂ} (hQ : Q ≠ 0) (μ : Fin n → ℤ) :
    halfModulus Q μ ≠ 0 := zpow_ne_zero _ hQ

theorem halfModulus_shift {Q : ℂ} (hQ : Q ≠ 0) (μ : Fin n → ℤ) (S : Finset (Fin n)) :
    (Q ^ 2) ^ free S * halfModulus Q (fun i => μ i + if i ∈ S then 1 else 0) =
      Q ^ (S.card * (n - S.card)) * halfModulus Q μ := by
  rw [halfModulus, halfModulus, weight_add μ (fun i => if i ∈ S then 1 else 0),
    ← pow_mul, ← zpow_natCast, ← zpow_natCast Q (S.card * (n - S.card)),
    ← zpow_add₀ hQ, ← zpow_add₀ hQ, add_comm (weight μ), ← add_assoc, free_weight]

/-- Twist an unweighted Pieri solution by the square root of the modulus. -/
def twist (Q : ℂ) (f : (Fin n → ℤ) → ℂ) (μ : Fin n → ℤ) : ℂ := halfModulus Q μ * f μ

theorem hecke_twist {Q : ℂ} (hQ : Q ≠ 0) (μ : Fin n → ℤ) (r : ℕ)
    (f : (Fin n → ℤ) → ℂ) :
    hecke Q r (twist Q f) μ = Q ^ (r * (n-r)) * halfModulus Q μ *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, f (fun i => μ i + if i ∈ S then 1 else 0) := by
  rw [hecke, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [twist, ← mul_assoc, halfModulus_shift hQ, (mem_powersetCard.mp hS).2]

theorem eigen_iff {Q : ℂ} (hQ : Q ≠ 0) (μ : Fin n → ℤ) (r : ℕ)
    (f : (Fin n → ℤ) → ℂ) (a : ℂ) :
    hecke Q r (twist Q f) μ = Q ^ (r * (n-r)) * a * twist Q f μ ↔
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
        f (fun i => μ i + if i ∈ S then 1 else 0)) = a * f μ := by
  rw [hecke_twist hQ, twist, mul_mul_mul_comm (Q ^ _) a, mul_right_inj']
  exact mul_ne_zero (pow_ne_zero _ hQ) (halfModulus_ne hQ μ)

end LanglandsAutomorphic.GodementJacquetCS.CS
