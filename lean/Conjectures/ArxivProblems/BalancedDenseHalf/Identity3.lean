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
theorem eq30 : EqualRow 30 := by
  intro z t h
  have he : p30.value (feed z.vec t) =
      1000000000000 * z.slack 30 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p30,Expr.value,slack,in0,in4,in9,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p30.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq31 : EqualRow 31 := by
  intro z t h
  have he : p31.value (feed z.vec t) =
      1000000000000 * z.slack 31 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p31,Expr.value,slack,in0,in1,in2,in3,a,y,r,c,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p31.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq32 : EqualRow 32 := by
  intro z t h
  have he : p32.value (feed z.vec t) =
      1000000000000000000 * z.slack 32 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p32,Expr.value,slack,in0,in2,in3,in4,in5,in6,in7,in8,balance,y,N,B,M,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p32.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq33 : EqualRow 33 := by
  intro z t h
  have he : p33.value (feed z.vec t) =
      300000000000000 * z.slack 33 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p33,Expr.value,slack,in0,in1,in4,in7,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,score,tangent,F,X,B,r,d,beta,Nat.cast_ofNat]
    ring
  change 0 ≤ p33.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq34 : EqualRow 34 := by
  intro z t h
  have he : p34.value (feed z.vec t) =
      600000000000000 * z.slack 34 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p34,Expr.value,slack,in0,in1,in4,in7,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,score,tangent,F,X,B,r,d,beta,Nat.cast_ofNat]
    ring
  change 0 ≤ p34.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq35 : EqualRow 35 := by
  intro z t h
  have he : p35.value (feed z.vec t) =
      600000000000000 * z.slack 35 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p35,Expr.value,slack,in0,in1,in4,in7,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,score,tangent,F,X,B,r,d,beta,Nat.cast_ofNat]
    ring
  change 0 ≤ p35.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq36 : EqualRow 36 := by
  intro z t h
  have he : p36.value (feed z.vec t) =
      300000000000000 * z.slack 36 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p36,Expr.value,slack,in0,in1,in4,in7,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,score,tangent,F,X,B,r,d,beta,Nat.cast_ofNat]
    ring
  change 0 ≤ p36.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq37 : EqualRow 37 := by
  intro z t h
  have he : p37.value (feed z.vec t) =
      300000000000000 * z.slack 37 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p37,Expr.value,slack,in0,in1,in4,in7,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,tangent,F,X,B,r,d,beta,Nat.cast_ofNat]
    ring
  change 0 ≤ p37.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq38 : EqualRow 38 := by
  intro z t h
  have he : p38.value (feed z.vec t) =
      300000000000000 * z.slack 38 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p38,Expr.value,slack,in0,in1,in4,in7,in10,parameter,show (15:ℕ)*0 = 0 by decide,tangent,W,F,d,beta,Nat.cast_ofNat]
    ring
  change 0 ≤ p38.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq39 : EqualRow 39 := by
  intro z t h
  have he : p39.value (feed z.vec t) =
      100000000000000000000 * z.slack 39 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p39,Expr.value,slack,in0,in1,in5,in6,in8,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,moment,tailTerm,tangent,Z,U,N,M,r,D,c,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p39.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

end State
end

end BDH
