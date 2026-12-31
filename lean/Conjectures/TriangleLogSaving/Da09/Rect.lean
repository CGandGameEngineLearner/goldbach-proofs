import Conjectures.TriangleLogSaving.Da09.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Lad

open scoped Topology

theorem rectNum {K N : ℕ} {h V d r : ℝ} (hk : 1 ≤ K) (hh : 0 < h)
    (hs : h*K ≤ 1/100000) (_hv : 200 ≤ V) (hd : d = 2^(K-1)*V)
    (hv1 : V*d = (N:ℝ)/2) (hr1 : 1+160*h ≤ r) (hr2 : r ≤ 2*(1-200*h))
    (hr3 : r^K = (1+200*h)*2^(K-1)) (a b : ℕ) (hab : a+b=K ∨ a+b+1=K) :
    let A := (1-150*h)*V*r^a
    let B := (1-130*h)*V*r^b
    (N:ℝ)/4 ≤ A*B ∧ ((1+h)*A)*((1+h)*B) ≤ (N:ℝ)/2 := by
  intro A B
  have hr : h ≤ 1/100000 := by
    have ht : (1:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith
  let z := (1-150*h)*(1-130*h)*(1+200*h)
  have ht : 1-200*h ≤ z ∧ z ≤ 1-20*h := by
    have ht0 : 1-280*h ≤ (1-150*h)*(1-130*h) := by nlinarith
    have ht1 : (1-150*h)*(1-130*h) ≤ 1-270*h := by nlinarith
    unfold z
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ht0 (show 0 ≤ 1+200*h by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_right ht1 (show 0 ≤ 1+200*h by positivity)]
  have ht2 : (1+h)^2*z ≤ 1 := by
    have ht3 : (1+h)^2 ≤ 1+3*h := by nlinarith
    nlinarith [mul_le_mul ht3 ht.2 (by linarith) (by positivity)]
  let m := if a+b=K then (1:ℝ) else r
  have hm : 1 ≤ m ∧ m ≤ 2*(1-200*h) := by dsimp [m];split <;> constructor <;> linarith
  have he : r^a*r^b*m = r^K := by
    rw [← pow_add]
    unfold m
    split
    · rename_i h';rw [h',mul_one]
    · rw [← pow_succ,hab.resolve_left (by assumption)]
  have hu : A*B*m = z*((N:ℝ)/2) := by
    rw [← hv1,hd]
    dsimp [A,B,z]
    linear_combination ((1-150*h)*(1-130*h)*V^2) * (he.trans hr3)
  have hp : 0 < m := by linarith
  constructor
  · apply le_of_mul_le_mul_right _ hp
    rw [hu]
    linarith only [mul_le_mul_of_nonneg_right (show m ≤ 2*z by linarith) (Nat.cast_nonneg (α := ℝ) N)]
  · apply le_of_mul_le_mul_right _ hp
    rw [show (1+h)*A*((1+h)*B)*m = (1+h)^2*(A*B*m) by ring,hu,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ht2.trans hm.1) (by positivity) |>.trans_eq (mul_comm _ _)

end Lad
