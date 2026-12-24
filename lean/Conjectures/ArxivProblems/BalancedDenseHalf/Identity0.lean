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
theorem eq0 : EqualRow 0 := by
  intro z t h
  have he : p0.value (feed z.vec t) =
      3249000000000000 * z.slack 0 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p0,Expr.value,slack,in0,in4,in5,in6,E,c,d,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p0.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq1 : EqualRow 1 := by
  intro z t h
  have he : p1.value (feed z.vec t) =
      4000000000000 * z.slack 1 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p1,Expr.value,slack,in0,in4,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p1.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq2 : EqualRow 2 := by
  intro z t h
  have he : p2.value (feed z.vec t) =
      3000000000000 * z.slack 2 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p2,Expr.value,slack,in0,in5,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p2.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq3 : EqualRow 3 := by
  intro z t h
  have he : p3.value (feed z.vec t) =
      1000000000000 * z.slack 3 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p3,Expr.value,slack,in0,in5,in6,M,c,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p3.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq4 : EqualRow 4 := by
  intro z t h
  have he : p4.value (feed z.vec t) =
      1000000000000 * z.slack 4 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p4,Expr.value,slack,in0,in6,U,D,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p4.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq5 : EqualRow 5 := by
  intro z t h
  have he : p5.value (feed z.vec t) =
      1000000000000000000 * z.slack 5 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p5,Expr.value,slack,in0,in4,in5,in6,U,M,D,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p5.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq6 : EqualRow 6 := by
  intro z t h
  have he : p6.value (feed z.vec t) =
      1000000000000000000 * z.slack 6 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p6,Expr.value,slack,in0,in4,in5,in6,E,U,D,c,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p6.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq7 : EqualRow 7 := by
  intro z t h
  have he : p7.value (feed z.vec t) =
      1000000000000 * z.slack 7 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p7,Expr.value,slack,in0,in4,d,Nat.cast_ofNat]
    ring
  change 0 ≤ p7.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq8 : EqualRow 8 := by
  intro z t h
  have he : p8.value (feed z.vec t) =
      12996000000000000 * z.slack 8 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p8,Expr.value,slack,in0,in5,K,c,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p8.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq9 : EqualRow 9 := by
  intro z t h
  have he : p9.value (feed z.vec t) =
      1000000 * z.slack 9 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p9,Expr.value,slack,in4,in7,X,Nat.cast_ofNat]
    ring
  change 0 ≤ p9.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

end State
end

end BDH
