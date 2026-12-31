import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace GV01
open Finset

def packOf (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, 16^i * f i

theorem pack_succ (n : ℕ) (f : ℕ → ℕ) :
    packOf (n+1) f = f 0 + 16 * packOf n (fun i => f (i+1)) := by
  unfold packOf
  rw [sum_range_succ', add_comm, Nat.pow_zero, one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

theorem pack_mod {m n : ℕ} (h : m ≤ n) (f : ℕ → ℕ) :
    packOf n f ≡ packOf m f [MOD 16^m] := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [packOf,sum_range_succ]
    exact (ih.add ((pow_dvd_pow 16 h).mul_right (f n)).modEq_zero_nat).trans
      (by rw [Nat.add_zero])

theorem pack_bound {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 1) :
    15 * packOf n f < 16^n := by
  induction n generalizing f with
  | zero => simp [packOf]
  | succ n ih =>
    have h := ih (f := fun i => f (i+1)) fun i => hf (i+1)
    rw [pack_succ,pow_succ]
    have h0 := hf 0
    omega

def coeff (f g : ℕ → ℕ) (t : ℕ) := ∑ j ∈ range (t+1), f j * g (t-j)

theorem coeff_succ (f g : ℕ → ℕ) (t : ℕ) :
    coeff f g (t+1) = f 0 * g (t+1) + coeff (fun i => f (i+1)) g t := by
  unfold coeff
  rw [sum_range_succ', add_comm]
  simp only [Nat.sub_zero,Nat.add_sub_add_right]

theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    packOf n (fun i => f i + g i) = packOf n f + packOf n g := by
  simp only [packOf, mul_add, sum_add_distrib]

theorem pack_mul_left (n : ℕ) (g : ℕ → ℕ) (a : ℕ) :
    packOf n (fun i => a * g i) = a * packOf n g := by
  simp only [packOf, mul_sum, mul_left_comm a]

end GV01
