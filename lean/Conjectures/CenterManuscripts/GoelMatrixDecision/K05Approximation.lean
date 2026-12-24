import Conjectures.CenterManuscripts.GoelMatrixDecision.K04Dirichlet

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open GrowthScale Recurrence

def logCut (D : ℕ) := 2 ^ fixedTower 0 (D+5)

theorem passed_logCut {D n : ℕ} (h : logCut D ≤ n) : D * (Nat.log 2 n + 1) ≤ n := by
  have le : D ≤ fixedTower 0 D :=
    GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl
  exact mul_log_le (le.trans Nat.lt_two_pow_self.le) h

def buffer (C T : ℕ) :=
  4 * (C * (4 * C + 1) + 4 * C * (4 * C) + T + 1)

def approxCut (C T : ℕ) := logCut (buffer C T * (4 * C))

variable {C T n m k N L l : ℕ}

theorem buffer_le (h : buffer C T * (L + 1) ≤ k)
    (e : 4 * C * l ≤ k + 1 + 4 * C * (4 * C)) :
    C * (L + 4 * C + l + 1) + T ≤ k := by
  have hx : buffer C T * L ≥ 4 * C * L := by
    apply Nat.mul_le_mul_right
    unfold buffer
    gcongr
    nlinarith
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold buffer at h hx
  linarith [Nat.zero_le k, Nat.zero_le (C*C)]

structure Approx (C T n m : ℕ) where
  p : ℕ
  q : ℕ
  k : ℕ
  r : ℤ
  l : ℤ
  N : ℕ
  hp : 0 < p
  pb : p ≤ 4 * C
  qp : q ≤ p
  left : (n : ℤ) = (k : ℤ) * p + r
  right : (m : ℤ) = (k : ℤ) * q + l
  r_le : r.natAbs ≤ N
  l_le : l.natAbs ≤ N
  log_le : Nat.log 2 n ≤ N
  large : C * (N + 1) + T ≤ k

theorem approximation (hc : 0 < C) (hn : approxCut C T ≤ n) (hm : m ≤ n) :
    Nonempty (Approx C T n m) := by
  let B := 4 * C
  have hb : 0 < B := by positivity
  have pos : 0 < n := lt_of_lt_of_le (by unfold approxCut logCut; positivity) hn
  obtain ⟨p, q, hp, pb, qp, e⟩ := approximate_slope pos hm hb
  let k := n / p
  let l := (m : ℤ) - k * q
  have bound : buffer C T * (Nat.log 2 n + 1) ≤ k := by
    rw [show k = _ from rfl, Nat.le_div_iff_mul_le hp]
    have main := passed_logCut hn
    rw [mul_right_comm]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pb)) main
  have rem := remainder_bound hp (qp.trans pb) (show k = n / p from rfl) e
  have small : n % p < 4 * C := (Nat.mod_lt n hp).trans_le pb
  refine ⟨⟨p, q, k, (n % p : ℕ), l, Nat.log 2 n + 4 * C + l.natAbs,
    hp, pb, qp, ?_, ?_, ?_, by omega, by omega, buffer_le bound rem⟩⟩
  · have h := Nat.div_add_mod n p
    rw [Nat.mul_comm] at h
    exact_mod_cast h.symm
  · dsimp only [l]; omega
  · simpa only [Int.natAbs_natCast] using
      (show n % p ≤ Nat.log 2 n + 4 * C + l.natAbs by omega)

theorem Approx.right_large (a : Approx C T n m) (hc : 0 < C) (hq : a.q ≠ 0) : T ≤ m := by
  have h := (Nat.add_le_add_right (Nat.le_mul_of_pos_left (a.N + 1) hc) T).trans a.large
  have hh : a.k ≤ a.k * a.q := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hq)
  have h' : (a.k : ℤ) ≤ (a.k : ℤ) * a.q := by exact_mod_cast hh
  have hr := a.right
  have hl := a.l_le
  omega
end OrbitMeet
