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
theorem eq10 : EqualRow 10 := by
  intro z t h
  have he : p10.value (feed z.vec t) =
      1000000 * z.slack 10 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p10,Expr.value,slack,in5,in6,in8,N,M,Nat.cast_ofNat]
    ring
  change 0 ≤ p10.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq11 : EqualRow 11 := by
  intro z t h
  have he : p11.value (feed z.vec t) =
      4000000000000 * z.slack 11 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p11,Expr.value,slack,in0,in1,in4,in7,X,r,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p11.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq12 : EqualRow 12 := by
  intro z t h
  have he : p12.value (feed z.vec t) =
      1000000000000 * z.slack 12 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p12,Expr.value,slack,in0,in1,in7,Nat.cast_ofNat]
    ring
  change 0 ≤ p12.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq13 : EqualRow 13 := by
  intro z t h
  have he : p13.value (feed z.vec t) =
      1000000000000 * z.slack 13 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p13,Expr.value,slack,in0,in1,in7,r,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p13.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq14 : EqualRow 14 := by
  intro z t h
  have he : p14.value (feed z.vec t) =
      1000000000000 * z.slack 14 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p14,Expr.value,slack,in0,in1,in4,in7,B,r,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p14.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq15 : EqualRow 15 := by
  intro z t h
  have he : p15.value (feed z.vec t) =
      1000000000000000000 * z.slack 15 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p15,Expr.value,slack,in0,in1,in6,in7,in8,U,D,Nat.cast_ofNat]
    ring
  change 0 ≤ p15.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq16 : EqualRow 16 := by
  intro z t h
  have he : p16.value (feed z.vec t) =
      1000000000000000000 * z.slack 16 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p16,Expr.value,slack,in0,in1,in4,in5,in6,in7,in8,U,N,B,M,r,D,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p16.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq17 : EqualRow 17 := by
  intro z t h
  have he : p17.value (feed z.vec t) =
      1000000000000 * z.slack 17 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p17,Expr.value,slack,in0,in1,in8,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p17.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq18 : EqualRow 18 := by
  intro z t h
  have he : p18.value (feed z.vec t) =
      1000000000000 * z.slack 18 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p18,Expr.value,slack,in0,in1,in5,in6,in8,N,M,r,c,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p18.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq19 : EqualRow 19 := by
  intro z t h
  have he : p19.value (feed z.vec t) =
      3249000000000000 * z.slack 19 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p19,Expr.value,slack,in0,in5,K,c,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p19.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

end State
end

end BDH
