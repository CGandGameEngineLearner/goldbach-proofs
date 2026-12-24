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
theorem eq20 : EqualRow 20 := by
  intro z t h
  have he : p20.value (feed z.vec t) =
      3249000000000000000000000000 * z.slack 20 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p20,Expr.value,slack,in0,in1,in4,in5,in6,in7,in8,K,X,N,M,r,c,d,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p20.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq21 : EqualRow 21 := by
  intro z t h
  have he : p21.value (feed z.vec t) =
      1000000 * z.slack 21 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p21,Expr.value,slack,in0,in1,Nat.cast_ofNat]
    ring
  change 0 ≤ p21.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq22 : EqualRow 22 := by
  intro z t h
  have he : p22.value (feed z.vec t) =
      3249000000000000000000000000 * z.slack 22 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p22,Expr.value,slack,in0,in1,in4,in5,in6,in7,in8,K,X,N,M,r,c,d,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p22.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq23 : EqualRow 23 := by
  intro z t h
  have he : p23.value (feed z.vec t) =
      1000000000000 * z.slack 23 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p23,Expr.value,slack,in0,in1,in3,a,y,r,c,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p23.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq24 : EqualRow 24 := by
  intro z t h
  have he : p24.value (feed z.vec t) =
      1000000000000000000 * z.slack 24 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p24,Expr.value,slack,in0,in1,in4,in5,in6,in7,in8,U,N,B,M,r,c,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p24.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq25 : EqualRow 25 := by
  intro z t h
  have he : p25.value (feed z.vec t) =
      3249000000000000000000000000 * z.slack 25 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p25,Expr.value,slack,in0,in2,in3,in4,in5,in6,in7,in8,onLeft,a,y,X,N,M,c,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p25.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq26 : EqualRow 26 := by
  intro z t h
  have he : p26.value (feed z.vec t) =
      3249000000000000000000000000 * z.slack 26 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p26,Expr.value,slack,in0,in2,in3,in4,in5,in6,in7,in8,onRight,gap,y,X,N,B,M,c,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p26.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq27 : EqualRow 27 := by
  intro z t h
  have he : p27.value (feed z.vec t) =
      1000000000000 * z.slack 27 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p27,Expr.value,slack,in0,in4,in9,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p27.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq28 : EqualRow 28 := by
  intro z t h
  have he : p28.value (feed z.vec t) =
      1000000000000 * z.slack 28 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p28,Expr.value,slack,in0,in1,in2,in3,a,y,r,c,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p28.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq29 : EqualRow 29 := by
  intro z t h
  have he : p29.value (feed z.vec t) =
      1000000000000000000 * z.slack 29 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p29,Expr.value,slack,in0,in2,in3,in4,in5,in6,in7,in8,balance,y,N,B,M,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p29.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

end State
end

end BDH
