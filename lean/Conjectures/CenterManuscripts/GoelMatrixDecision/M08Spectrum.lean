import Conjectures.CenterManuscripts.GoelMatrixDecision.M07Roots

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

abbrev scale : GrowthScale := fixedTower 0
def stage (d H : ℕ) := prep d H + 45
def stepSize (d H : ℕ) := raySize d H (d + repeatStep d)

variable {d H r : ℕ} {A C : Mat d} {v w : Vec d}

def tailOrbit (A : Mat d) (v : Vec d) (r : ℕ) : Path d :=
  orbit (A ^ repeatStep d) (orbit A v (r+d))

theorem tail_eq (A : Mat d) (v : Vec d) (r n : ℕ) :
    tailOrbit A v r n = orbit A v (repeatStep d*n+r+d) := by
  rw [Nat.add_assoc, orbit_ray]
  rfl

theorem tail_bound (ha : MatBound H A) (hv : VecBound H v) (hr : r < repeatStep d) :
    MatBound (stepSize d H) (A ^ repeatStep d) ∧
      VecBound (stepSize d H) (orbit A v (r+d)) :=
  restrict_bounds ha hv le_add_self (by omega)

theorem spectrum (ha : MatBound H A) (hv : VecBound H v) (hr : r < repeatStep d) :
    Nonempty (Spectrum scale (stage d H) d (tailOrbit A v r)) := by
  have hd : d ≤ prep d H := by unfold prep; omega
  have hL : repeatStep d ≤ prep d H := by unfold prep; omega
  have cap : stepSize d H ≤ prep d H := by unfold stepSize prep; omega
  have le : prep d H ≤ scale.dim (stage d H) :=
    GrowthScale.le_dim_of_le_add_two (by unfold stage; omega)
  obtain ⟨E, order, hu⟩ := shifted_solution ha hv
  choose row eq root using fun i ↦ exists_scalar (hu i) order hd hL hr
  refine ⟨⟨hd.trans le, row, ?_, ?_, ?_,
    forward_rows _ (tail_bound ha hv hr).1 (hd.trans le) (cap.trans le)⟩⟩
  · intro n i
    rw [tail_eq]
    exact eq i n
  · intro i j a b h
    obtain ⟨α, ma, ea⟩ := root i a
    obtain ⟨β, mb, eb⟩ := root j b
    rw [← ea, ← eb] at h ⊢
    exact same_root ma mb order h
  · intro i a h
    obtain ⟨α, mem, e⟩ := root i a
    rw [← e] at h ⊢
    exact torsion_root mem order h

def exponentialSize (d H : ℕ) :=
  raySearch d (stepSize d H) (rayCap scale (matchedAt scale (stage d H)))

theorem exponential_hit {s n m : ℕ} (ha : MatBound H A) (hv : VecBound H v)
    (hc : MatBound H C) (hw : VecBound H w) (hr : r < repeatStep d) (hs : s < repeatStep d)
    (S : Spectrum scale (stage d H) d (tailOrbit A v r))
    (T : Spectrum scale (stage d H) d (tailOrbit C w s))
    (grow : S.HasGrowth) (grow' : T.HasGrowth) (hit : tailOrbit A v r n = tailOrbit C w s m) :
    Short (tailOrbit A v r) (tailOrbit C w s) (exponentialSize d H) := by
  obtain ⟨a⟩ := Spectrum.ray_of_growth S T grow grow' hit
  obtain ⟨left, ini⟩ := tail_bound ha hv hr
  obtain ⟨right, init⟩ := tail_bound hc hw hs
  exact ray_hit left ini right init hit a
end OrbitMeet
