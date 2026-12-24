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
theorem eq70 : EqualRow 70 := by
  intro z t h
  have he : p70.value (feed z.vec t) =
      200000000 * z.slack 70 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p70,Expr.value,slack,in0,in4,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p70.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq71 : EqualRow 71 := by
  intro z t h
  have he : p71.value (feed z.vec t) =
      1000000000000 * z.slack 71 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p71,Expr.value,slack,in0,in5,c,Nat.cast_ofNat]
    ring
  change 0 ≤ p71.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq72 : EqualRow 72 := by
  intro z t h
  have he : p72.value (feed z.vec t) =
      324900000000000000000000000000000000 * z.slack 72 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p72,Expr.value,slack,in0,in1,in4,in5,in6,in8,in9,in10,in11,parameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,shortLambda,tailTerm,tangent,Z,K,U,N,M,r,D,c,d,target,Nat.cast_ofNat]
    ring
  change 0 ≤ p72.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq73 : EqualRow 73 := by
  intro z t h
  have he : p73.value (feed z.vec t) =
      200000000 * z.slack 73 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p73,Expr.value,slack,in0,in4,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p73.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq74 : EqualRow 74 := by
  intro z t h
  have he : p74.value (feed z.vec t) =
      1000000000000000000 * z.slack 74 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p74,Expr.value,slack,in0,in1,in5,in6,in7,A,M,d,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p74.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq75 : EqualRow 75 := by
  intro z t h
  have he : p75.value (feed z.vec t) =
      324900000000000000000000000000000000000000000000000000 * z.slack 75 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p75,Expr.value,slack,in0,in1,in4,in5,in6,in7,in10,in11,in12,parameter,lastParameter,show (15:ℕ)*0 = 0 by decide,show (15:ℕ)*1 = 15 by decide,tilted,lead,sf,A,W,F,K,U,B,M,r,D,c,d,target,cap,beta,Nat.cast_ofNat]
    ring
  change 0 ≤ p75.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq76 : EqualRow 76 := by
  intro z t h
  have he : p76.value (feed z.vec t) =
      1000000000000000000 * z.slack 76 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p76,Expr.value,slack,in0,in1,in5,in6,in7,A,M,d,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p76.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq77 : EqualRow 77 := by
  intro z t h
  have he : p77.value (feed z.vec t) =
      1000000000000 * z.slack 77 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p77,Expr.value,slack,in0,in1,in5,in6,A,M,d,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p77.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq78 : EqualRow 78 := by
  intro z t h
  have he : p78.value (feed z.vec t) =
      3249000000000000000000000000000000 * z.slack 78 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p78,Expr.value,slack,in0,in1,in4,in5,in6,in7,in8,lead,sf,A,U,M,D,d,target,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p78.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

set_option maxHeartbeats 1800000 in
theorem eq79 : EqualRow 79 := by
  intro z t h
  have he : p79.value (feed z.vec t) =
      1000000000000 * z.slack 79 (parameter t 0) (parameter t 1) (lastParameter t) := by
    simp only [p79,Expr.value,slack,in0,in1,in5,in6,A,M,d,cap,Nat.cast_ofNat]
    ring
  change 0 ≤ p79.value (feed z.vec t)
  rw [he]
  exact mul_nonneg (by norm_num) (h _ _ _ (lastNonneg t))

end State
end

end BDH
