import Conjectures.CenterManuscripts.GoelMatrixDecision.M04Polynomial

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

def raySize (d H B : ℕ) := growth d H B + d * growth d H B * H + 1
def rayLength (d H B : ℕ) := searchAt (d+d) (raySize d H B + raySize d H B)
def raySearch (d H B : ℕ) := B * rayLength d H B + B

def Short {d : ℕ} (X Y : Path d) (D : ℕ) := ∃ n ≤ D, ∃ m ≤ D, X n = Y m

variable {d H p r B n m D : ℕ} {A C : Mat d} {v w : Vec d} {X Y : Path d}

theorem Short.mono (s : Short X Y B) (le : B ≤ D) : Short X Y D := by
  obtain ⟨n, h, m, g, e⟩ := s
  exact ⟨n, h.trans le, m, g.trans le, e⟩

theorem Short.swap (s : Short X Y B) : Short Y X B := by
  obtain ⟨n, h, m, g, e⟩ := s
  exact ⟨m, g, n, h, e.symm⟩

theorem restrict_bounds (ha : MatBound H A) (hv : VecBound H v) (hp : p ≤ B) (hr : r ≤ B) :
    MatBound (raySize d H B) (A ^ p) ∧ VecBound (raySize d H B) (orbit A v r) := by
  have hd := (Fintype.card_fin d).le
  unfold raySize
  constructor
  · exact (ha.pow hd p).mono ((growth_mono le_rfl le_rfl hp).trans
      (le_trans le_self_add le_self_add))
  · apply (ha.orbit hv hd r).mono
    refine le_trans ?_ (le_trans le_add_self le_self_add)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (growth_mono le_rfl le_rfl hr))

theorem ray_coord (ha : MatBound H A) (hv : VecBound H v) (hp : p ≤ B) (hr : r ≤ B)
    (i : Fin d) :
    Realized d (raySize d H B) (fun k ↦ orbit A v (p*k+r) i) := by
  obtain ⟨h, g⟩ := restrict_bounds ha hv hp hr
  exact (Realized.coord h g (Nat.succ_pos _) i).of_eq fun k ↦
    congrFun (orbit_ray A v p r k).symm i

theorem ray_hit (ha : MatBound H A) (hv : VecBound H v) (hc : MatBound H C) (hw : VecBound H w)
    (hit : orbit A v n = orbit C w m) (a : OnRay B n m) :
    Short (orbit A v) (orbit C w) (raySearch d H B) := by
  let f (i : Fin d) (k : ℕ) := orbit A v (a.p*k+a.r) i - orbit C w (a.q*k+a.l) i
  have obs (i) : Realized (d+d) (raySize d H B + raySize d H B) (f i) :=
    (ray_coord ha hv a.pb a.rb i).sub (ray_coord hc hw a.qb a.lb i)
  have zero (i) : f i a.k = 0 := by unfold f; rw [← a.left, ← a.right, hit, sub_self]
  obtain ⟨k, hk, eq⟩ := Realized.simultaneous obs zero
  have bound (p r) (hp : p ≤ B) (hr : r ≤ B) : p*k+r ≤ raySearch d H B :=
    Nat.add_le_add (Nat.mul_le_mul hp hk) hr
  exact ⟨_, bound _ _ a.pb a.rb, _, bound _ _ a.qb a.lb,
    funext fun i ↦ sub_eq_zero.mp (eq i)⟩

theorem strip_hit (ha : MatBound H A) (hv : VecBound H v) (hc : MatBound H C) (hw : VecBound H w)
    (hit : orbit A v n = orbit C w m) (hn : n ≤ B) (hb : 1 ≤ B) :
    Short (orbit A v) (orbit C w) (raySearch d H B) :=
  ray_hit ha hv hc hw hit ⟨0, 1, n, 0, m, Nat.zero_le _, hb, hn, Nat.zero_le _, by simp, by simp⟩
end OrbitMeet
