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
theorem eq50 : EqualRow 50 := by
  intro z t h
  have he : p50.value (feed z.vec t) =
      12996000000000000000000 * z.slack 50 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p50,Expr.value,slack,in0,in1,in5,in8,K,c,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p50.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq51 : EqualRow 51 := by
  intro z t h
  have he : p51.value (feed z.vec t) =
      100000000000000000000 * z.slack 51 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p51,Expr.value,slack,in0,in1,in5,in6,in8,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,moment,tailTerm,tangent,Z,U,N,M,r,D,c,d,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p51.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq52 : EqualRow 52 := by
  intro z t h
  have he : p52.value (feed z.vec t) =
      100000000000000000000 * z.slack 52 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p52,Expr.value,slack,in0,in1,in5,in6,in8,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,moment,tailTerm,tangent,Z,U,N,M,r,D,c,d,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p52.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq53 : EqualRow 53 := by
  intro z t h
  have he : p53.value (feed z.vec t) =
      3000000000000000000 * z.slack 53 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p53,Expr.value,slack,in0,in1,in4,in7,in9,in10,parameter,show (15:ℕ)*0 = 0 by decide,tangent,W,F,d,beta,Nat.cast_ofNat]
    ring
  change 0 ≤ p53.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq54 : EqualRow 54 := by
  intro z t h
  have he : p54.value (feed z.vec t) =
      649800000000000000000000000000 * z.slack 54 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p54,Expr.value,slack,in0,in1,in4,in5,in6,in8,in9,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,lambda,tailTerm,tangent,Z,K,U,N,M,r,D,c,d,target,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p54.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq55 : EqualRow 55 := by
  intro z t h
  have he : p55.value (feed z.vec t) =
      200000000 * z.slack 55 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p55,Expr.value,slack,in0,in1,in4,in7,X,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p55.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq56 : EqualRow 56 := by
  intro z t h
  have he : p56.value (feed z.vec t) =
      1000000 * z.slack 56 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p56,Expr.value,slack,in0,in1,Nat.cast_ofNat]
    ring
  change 0 ≤ p56.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq57 : EqualRow 57 := by
  intro z t h
  have he : p57.value (feed z.vec t) =
      3249000000000000000000 * z.slack 57 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p57,Expr.value,slack,in0,in1,in5,in8,K,c,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p57.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq58 : EqualRow 58 := by
  intro z t h
  have he : p58.value (feed z.vec t) =
      3249000000000000000000000000 * z.slack 58 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p58,Expr.value,slack,in0,in1,in5,in8,outside,c,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p58.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq59 : EqualRow 59 := by
  intro z t h
  have he : p59.value (feed z.vec t) =
      1000000000000 * z.slack 59 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p59,Expr.value,slack,in0,in1,in7,in8,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p59.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

end State
end

end BDH
