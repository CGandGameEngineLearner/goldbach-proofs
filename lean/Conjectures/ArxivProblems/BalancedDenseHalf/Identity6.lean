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
theorem eq60 : EqualRow 60 := by
  intro z t h
  have he : p60.value (feed z.vec t) =
      1000000000000 * z.slack 60 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p60,Expr.value,slack,in0,in1,in7,in8,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p60.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq61 : EqualRow 61 := by
  intro z t h
  have he : p61.value (feed z.vec t) =
      3249000000000000000000000000 * z.slack 61 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p61,Expr.value,slack,in0,in1,in4,in5,in6,in7,in8,outside,X,N,M,r,c,d,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p61.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq62 : EqualRow 62 := by
  intro z t h
  have he : p62.value (feed z.vec t) =
      1000000000000 * z.slack 62 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p62,Expr.value,slack,in0,in1,in3,a,y,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p62.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq63 : EqualRow 63 := by
  intro z t h
  have he : p63.value (feed z.vec t) =
      1000000000000000000 * z.slack 63 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p63,Expr.value,slack,in0,in1,in6,in7,in8,U,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p63.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq64 : EqualRow 64 := by
  intro z t h
  have he : p64.value (feed z.vec t) =
      3249000000000000000000000000 * z.slack 64 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p64,Expr.value,slack,in0,in2,in3,in5,in8,onLeft,a,y,c,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p64.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq65 : EqualRow 65 := by
  intro z t h
  have he : p65.value (feed z.vec t) =
      3249000000000000000000000000 * z.slack 65 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p65,Expr.value,slack,in0,in2,in3,in4,in5,in6,in7,in8,onRight,gap,y,c,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p65.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq66 : EqualRow 66 := by
  intro z t h
  have he : p66.value (feed z.vec t) =
      1000000000000 * z.slack 66 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p66,Expr.value,slack,in0,in1,in2,in3,a,y,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p66.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq67 : EqualRow 67 := by
  intro z t h
  have he : p67.value (feed z.vec t) =
      1000000000000000000 * z.slack 67 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p67,Expr.value,slack,in0,in2,in3,in4,in5,in6,in7,in8,balance,y,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p67.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq68 : EqualRow 68 := by
  intro z t h
  have he : p68.value (feed z.vec t) =
      1000000000000 * z.slack 68 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p68,Expr.value,slack,in0,in1,in2,in3,a,y,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p68.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq69 : EqualRow 69 := by
  intro z t h
  have he : p69.value (feed z.vec t) =
      1000000000000000000 * z.slack 69 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p69,Expr.value,slack,in0,in2,in3,in4,in5,in6,in7,in8,balance,y,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p69.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

end State
end

end BDH
