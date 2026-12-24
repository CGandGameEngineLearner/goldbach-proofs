import Conjectures.ArxivProblems.BalancedDenseHalf.Names

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace State

set_option maxHeartbeats 1800000 in
theorem eq40 : EqualRow 40 := by
  intro z t h
  have he : p40.value (feed z.vec t) =
      100000000000000000000 * z.slack 40 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p40,Expr.value,slack,in0,in1,in5,in6,in8,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,moment,tailTerm,tangent,Z,U,N,M,r,D,c,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p40.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq41 : EqualRow 41 := by
  intro z t h
  have he : p41.value (feed z.vec t) =
      600000000000000000000 * z.slack 41 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p41,Expr.value,slack,in0,in1,in4,in5,in6,in7,in8,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,tangent,Z,W,F,U,N,B,M,r,D,c,d,beta,Nat.cast_ofNat]
    ring
  change 0 ≤ p41.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq42 : EqualRow 42 := by
  intro z t h
  have he : p42.value (feed z.vec t) =
      3249000000000000000000000000000000 * z.slack 42 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p42,Expr.value,slack,in0,in1,in4,in5,in6,in8,in9,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,lambda,tailTerm,tangent,Z,K,U,N,M,r,D,c,d,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p42.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq43 : EqualRow 43 := by
  intro z t h
  have he : p43.value (feed z.vec t) =
      200000000 * z.slack 43 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p43,Expr.value,slack,in0,in4,d,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p43.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq44 : EqualRow 44 := by
  intro z t h
  have he : p44.value (feed z.vec t) =
      200000000 * z.slack 44 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p44,Expr.value,slack,in1,in7,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p44.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq45 : EqualRow 45 := by
  intro z t h
  have he : p45.value (feed z.vec t) =
      200000000 * z.slack 45 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p45,Expr.value,slack,in0,in1,in4,in7,B,r,d,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p45.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq46 : EqualRow 46 := by
  intro z t h
  have he : p46.value (feed z.vec t) =
      3249000000000000 * z.slack 46 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p46,Expr.value,slack,in0,in5,K,c,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p46.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq47 : EqualRow 47 := by
  intro z t h
  have he : p47.value (feed z.vec t) =
      1000000000000 * z.slack 47 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p47,Expr.value,slack,in0,in9,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p47.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq48 : EqualRow 48 := by
  intro z t h
  have he : p48.value (feed z.vec t) =
      200000000000000 * z.slack 48 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p48,Expr.value,slack,in0,in4,in9,d,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p48.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq49 : EqualRow 49 := by
  intro z t h
  have he : p49.value (feed z.vec t) =
      200000000 * z.slack 49 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p49,Expr.value,slack,in0,in1,in4,in7,X,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p49.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

end State
end

end BDH
