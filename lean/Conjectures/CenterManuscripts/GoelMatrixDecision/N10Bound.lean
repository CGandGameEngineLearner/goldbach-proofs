import Conjectures.CenterManuscripts.GoelMatrixDecision.N09PolySearch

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

def tailBound (d H : ℕ) :=
  exponentialSize d H + polySearch d (stepSize d H) (scale.dim (stage d H))

def orbitBound (d H : ℕ) :=
  raySearch d H (d+1) + (repeatStep d * tailBound d H + repeatStep d + d)

variable {d H n m r s : ℕ} {A B : Mat d} {v w : Vec d}

theorem tail_hit (ha : MatBound H A) (hv : VecBound H v) (hb : MatBound H B) (hw : VecBound H w)
    (hr : r < repeatStep d) (hs : s < repeatStep d) (hit : tailOrbit A v r n = tailOrbit B w s m) :
    Short (tailOrbit A v r) (tailOrbit B w s) (tailBound d H) := by
  obtain ⟨S⟩ := spectrum ha hv hr
  obtain ⟨T⟩ := spectrum hb hw hs
  obtain ⟨hA, hV⟩ := tail_bound ha hv hr
  obtain ⟨hB, hW⟩ := tail_bound hb hw hs
  by_cases g : S.HasGrowth
  · by_cases g' : T.HasGrowth
    · exact (exponential_hit ha hv hb hw hr hs S T g g' hit).mono le_self_add
    · exact (polynomial_hit hB hW hA hV (T.polynomial g') hit.symm).swap.mono le_add_self
  · exact (polynomial_hit hA hV hB hW (S.polynomial g) hit).mono le_add_self

theorem bounded_intersection (ha : MatBound H A) (hv : VecBound H v)
    (hb : MatBound H B) (hw : VecBound H w) (hit : orbit A v n = orbit B w m) :
    Short (orbit A v) (orbit B w) (orbitBound d H) := by
  rcases lt_or_ge n d with hn|hn
  · exact (strip_hit ha hv hb hw hit (show n ≤ d+1 by omega) (Nat.succ_pos d)).mono le_self_add
  rcases lt_or_ge m d with hm|hm
  · exact (strip_hit hb hw ha hv hit.symm (show m ≤ d+1 by omega) (Nat.succ_pos d)).swap.mono
      le_self_add
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let L := repeatStep d
  have small (k) : k % L < repeatStep d := Nat.mod_lt _ (repeatStep_pos d)
  have found : tailOrbit A v (a % L) (a/L) = tailOrbit B w (b % L) (b/L) := by
    rw [tail_eq, tail_eq]
    simpa only [L, Nat.div_add_mod] using hit
  obtain ⟨i, hi, j, hj, short⟩ := tail_hit ha hv hb hw (small a) (small b) found
  rw [tail_eq, tail_eq] at short
  have limit (k l) (hk : k ≤ tailBound d H) : repeatStep d*k + l % L + d ≤ orbitBound d H :=
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hk) (small l).le) d).trans
      le_add_self
  exact ⟨_, limit i a hi, _, limit j b hj, short⟩
end OrbitMeet
