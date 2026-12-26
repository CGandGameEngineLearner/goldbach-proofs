import Conjectures.Oeis.A153330Goal3.Strata.Strips

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

/-!
Rational bounds for alternating intervals in Abel summation. The first
eight terms are evaluated explicitly. Pairing consecutive differences
gives a telescoping upper bound for the rest.
-/
namespace Strata.Drift
open Finset
variable {x y : ℚ} {n p : ℕ}

def alt (x : ℚ) (j : ℕ) := 1/(x+2*j+1) - 1/(x+2*j+2)
def residueTail (x : ℚ) (j : ℕ) := 1/(2*(x+2*j))
def fee (x : ℚ) := ∑ j ∈ range 8, alt x j + residueTail x 8

theorem alt_prod (hx : 0 ≤ x) (j : ℕ) :
    alt x j = 1/((x+2*j+1)*(x+2*j+2)) := by
  unfold alt
  field_simp
  ring

theorem alt_ge (hx : 0 ≤ x) (j : ℕ) : 0 ≤ alt x j := by
  rw [alt_prod hx]
  positivity

theorem alt_mono (hx : 0 ≤ x) (hy : x ≤ y) (j : ℕ) : alt y j ≤ alt x j := by
  rw [alt_prod hx,alt_prod (hx.trans hy)]
  have h := hx.trans hy
  gcongr

theorem alt_pair (hx : 0 ≤ x) (hj : 8 ≤ n) :
    alt x n + residueTail x (n+1) ≤ residueTail x n := by
  have hn : (8:ℚ) ≤ n := by exact_mod_cast hj
  have hp : 0 < x+2*n := by linarith
  rw [alt_prod hx,residueTail,residueTail]
  push_cast
  rw [show x+2*((n:ℚ)+1)=x+2*n+2 by ring]
  field_simp
  linarith

theorem alt_sum (hx : 0 ≤ x) (n : ℕ) : ∑ j ∈ range n, alt x j ≤ fee x := by
  have h : ∀ k : ℕ, 8 ≤ k → ∑ j ∈ range k, alt x j + residueTail x k ≤ fee x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rw [sum_range_succ,add_assoc]
      exact (add_le_add le_rfl (alt_pair hx hk)).trans ih
  have hh := h (n+8) (by omega)
  apply le_trans _ (le_trans (le_add_of_nonneg_right
    (show 0 ≤ residueTail x (n+8) by unfold residueTail; positivity)) hh)
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  exact fun j _ _ => alt_ge hx j

theorem fee_zero (hx : 0 ≤ x) : fee x ≤ fee 0 := by
  unfold fee
  apply add_le_add (sum_le_sum fun j _ => alt_mono le_rfl hx j)
  unfold residueTail
  gcongr

def ratio (p : ℕ) : ℚ := M / (size p:ℚ)

set_option maxRecDepth 8192 in
theorem small_fees : ∀ i : Fin 22, fee (ratio (i.val+6)) ≤ α (i.val+6) := by
  decide +kernel

theorem big_fee : fee 0 ≤ β := by decide +kernel

theorem ratio_ge (p : ℕ) : 0 ≤ ratio p := by
  unfold ratio
  positivity

theorem fee_le (hp : 6 ≤ p) : fee (ratio p) ≤ α p := by
  by_cases h : p < 28
  · have ht : fee (ratio (p-6+6)) ≤ α (p-6+6) := small_fees ⟨p-6,by omega⟩
    rwa [Nat.sub_add_cancel hp] at ht
  rw [α,ite_eq_right h]
  exact (fee_zero (ratio_ge _)).trans big_fee

end Strata.Drift

namespace Strata.Drift
open Finset
variable {n j t u p : ℕ}

def inverse (t : ℕ) : ℚ := 1/((M:ℚ)+t)
def diff (t : ℕ) := inverse t - inverse (t+1)
def gate (p t : ℕ) : ℚ := if t / size p % 2 = 1 then 1 else 0

theorem M_pos : 0 < M := by decide

theorem inverse_ge (t : ℕ) : 0 ≤ inverse t := by unfold inverse; positivity

theorem diff_ge (t : ℕ) : 0 ≤ diff t := by
  rw [diff,sub_nonneg,inverse,inverse]
  have hm := M_pos
  gcongr
  omega

theorem inv_sum (a n : ℕ) : ∑ t ∈ range n, diff (a+t) = inverse a - inverse (a+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,diff,← add_assoc]
    ring

theorem diff_sum (n : ℕ) : ∑ t ∈ range n, diff t ≤ 1/(M:ℚ) := by
  have ht := (inv_sum 0 n).le.trans (sub_le_self _ (inverse_ge _))
  simpa [inverse] using ht

theorem gate_ge (p t : ℕ) : 0 ≤ gate p t := by unfold gate; split <;> norm_num

theorem gate_interval (p j : ℕ) (ht : t < size p) :
    gate p (j*size p + t) = if j % 2 = 1 then 1 else 0 := by
  rw [gate,add_comm,Nat.add_mul_div_right _ _ (size_pos _),Nat.div_eq_of_lt ht,zero_add]

theorem inv_scaled (p j : ℕ) :
    (size p:ℚ) * inverse (j*size p) = 1/(ratio p+j) := by
  rw [inverse,ratio]
  have hn := size_pos p
  have hm := M_pos
  push_cast
  field_simp

theorem one_pair (p j : ℕ) :
    ∑ t ∈ range (2*size p), (size p:ℚ)*gate p (2*j*size p+t)*diff (2*j*size p+t)
    = alt (ratio p) j := by
  rw [two_mul, sum_range_add]
  have hz : ∑ t ∈ range (size p), (size p:ℚ)*gate p (2*j*size p+t)*diff (2*j*size p+t)
      = 0 := by
    apply sum_eq_zero
    intro t ht
    rw [gate_interval p (2*j) (mem_range.mp ht), ite_eq_right (by omega : ¬ (2*j) % 2=1)]
    ring
  rw [hz,zero_add]
  have he : (∑ t ∈ range (size p),
      (size p:ℚ)*gate p (2*j*size p+(size p+t))*diff (2*j*size p+(size p+t))) =
      (size p:ℚ)*∑ t ∈ range (size p), diff ((2*j+1)*size p+t) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [show 2*j*size p+(size p+t) = (2*j+1)*size p+t by ring,
      gate_interval p (2*j+1) (mem_range.mp ht),ite_eq_left (by omega : (2*j+1) % 2=1),mul_one]
  rw [he,inv_sum,mul_sub,show (2*j+1)*size p+size p=(2*j+2)*size p by ring,
    inv_scaled,inv_scaled,alt]
  push_cast
  ring

theorem pair_prefix (p n : ℕ) :
    ∑ t ∈ range (2*n*size p), (size p:ℚ)*gate p t*diff t =
      ∑ j ∈ range n, alt (ratio p) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)*size p=2*n*size p+2*size p by ring,
        sum_range_add,sum_range_succ,ih,one_pair]

theorem gate_cost (hp : 6 ≤ p) (n : ℕ) :
    ∑ t ∈ range n, (size p:ℚ)*gate p t*diff t ≤ α p := by
  have hh : n ≤ 2*n*size p := (by omega : n ≤ 2*n).trans
    (Nat.le_mul_of_pos_right _ (size_pos _))
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hh)
    (fun t _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (gate_ge ..)) (diff_ge ..)))
  rw [pair_prefix]
  exact (alt_sum (ratio_ge _) n).trans (fee_le hp)

end Strata.Drift

end A153330Goal3Proof
