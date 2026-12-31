
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Principal


/-!
# Normalizing diagonal shells

A is the sequence of averages on diagonal balls, with the integral over
strictly upper triangular entries already taken. Removing the next smaller
ball gives the multiplicative shell integral. Taking one backward difference
per diagonal coordinate removes the Euler denominators.
-/
noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.GJ

variable {n : ℕ}

abbrev Indices (n : ℕ) := Fin n → ℤ

def step (b : Bool) : ℤ := if b then 1 else 0
def coeff (p : ℂ) (b : Bool) : ℂ := if b then -p else 1

def raise (p : ℂ) (A : Indices n → ℂ) (m : Indices n) : ℂ :=
  ∑ b : Fin n → Bool, (∏ i, coeff p (b i)) * A (fun i => m i + step (b i))

def lower (p : ℂ) (A : Indices n → ℂ) (m : Indices n) : ℂ :=
  ∑ b : Fin n → Bool, (∏ i, coeff p (b i)) * A (fun i => m i - step (b i))

def shells (q : ℂ) (A : Indices n → ℂ) (m : Indices n) :=
  raise q⁻¹ A m / (1 - q⁻¹) ^ n

def boundary (q : ℂ) (A : Indices n → ℂ) := lower 1 (shells q A)

def pureTensor (a : Fin n → ℤ → ℂ) (m : Indices n) := ∏ i, a i (m i)

def weight (t : Fin n → ℂ) (m : Indices n) := ∏ i, t i ^ m i

def star (q : ℂ) (t : Fin n → ℂ) (i : Fin n) : ℂ := q⁻¹ * (t i)⁻¹

def numerator (q : ℂ) (t : Fin n → ℂ) (A : Indices n → ℂ) :=
  ∑' m, weight t m * boundary q A m

theorem shells_tensor (q c : ℂ) (a : Fin n → ℤ → ℂ) :
    shells q (fun m => c * pureTensor a m) = fun m =>
      c * pureTensor (fun i j => (a i j - q⁻¹ * a i (j + 1)) / (1 - q⁻¹)) m := by
  funext m
  simp only [shells, raise, pureTensor, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  have h (i : Fin n) : a i (m i) - q⁻¹ * a i (m i + 1) =
      ∑ b : Bool, coeff q⁻¹ b * a i (m i + step b) := by
    simp [coeff, step]; ring
  simp_rw [h]
  rw [Fintype.prod_sum, ← mul_div_assoc, mul_sum]
  simp only [prod_mul_distrib]
  congr 1
  apply sum_congr rfl
  intro b _
  ring

theorem lower_tensor (c : ℂ) (a : Fin n → ℤ → ℂ) :
    lower 1 (fun m => c * pureTensor a m) = fun m =>
      c * pureTensor (fun i j => a i j - a i (j - 1)) m := by
  funext m
  simp only [lower, pureTensor]
  have h (i : Fin n) : a i (m i) - a i (m i - 1) =
      ∑ b : Bool, coeff 1 b * a i (m i - step b) := by
    simp [coeff, step]; ring
  simp_rw [h]
  rw [Fintype.prod_sum, mul_sum]
  simp only [prod_mul_distrib]
  apply sum_congr rfl
  intro b _
  ring

theorem pow_sum {q : ℂ} (hq : q ≠ 0) {ι : Type*} (s : Finset ι) (m : ι → ℤ) :
    q ^ (∑ i ∈ s, m i) = ∏ i ∈ s, q ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ hq, ih]

theorem boundary_dual {q : ℂ} (hq : q ≠ 0) (A B : Indices n → ℂ)
    (h : ∀ m, B m = q ^ (∑ i, m i) * A (-m)) (m : Indices n) :
    boundary q B m = q ^ (∑ i, m i) * boundary q A (-m) := by
  simp only [boundary, lower, shells, raise, div_eq_mul_inv, mul_sum, sum_mul, h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have e : -(fun i => m i - step (b i) + step (a i)) =
      fun i => (-m) i - step (a i) + step (b i) := by
    funext i
    simp only [Pi.neg_apply]
    ring
  rw [e]
  simp only [← mul_assoc]
  congr 2
  simp only [pow_sum hq, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [zpow_add₀ hq, zpow_sub₀ hq]
  cases ha : a i <;> cases hb : b i <;> simp [step, coeff] <;> field_simp

theorem numerator_dual {q : ℂ} (hq : q ≠ 0) (t : Fin n → ℂ)
    (A B : Indices n → ℂ) (h : ∀ m, B m = q ^ (∑ i, m i) * A (-m)) :
    numerator q (star q t) B = numerator q t A := by
  unfold numerator
  rw [← (Equiv.neg (Indices n)).tsum_eq (fun m => weight t m * boundary q A m)]
  apply tsum_congr
  intro m
  rw [boundary_dual hq A B h, ← mul_assoc]
  congr 1
  simp only [weight, star, pow_sum hq, ← prod_mul_distrib, Equiv.neg_apply, Pi.neg_apply]
  apply prod_congr rfl
  intro i _
  rw [mul_zpow, inv_zpow, inv_zpow, zpow_neg]
  have he := zpow_ne_zero (m i) hq
  field_simp

end LanglandsAutomorphic.GodementJacquetCS.GJ
