import Conjectures.CenterManuscripts.GoelMatrixDecision.N08Dynamics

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

def lineWidth (d H R : ℕ) := modWindow d H (obsPeriod d R)
def lineStart (d H R : ℕ) := obsStart d H R + H^d + lineWidth d H R
def valueCap (d H N : ℕ) := d * H * samples d H N + H
def firstBound (d H R : ℕ) :=
  firstCap (R+1) (changeCap d H (growth d H (lineWidth d H R))) (valueCap d H (lineStart d H R))
def lineCap (d H R : ℕ) := lineStart d H R + lineWidth d H R * firstBound d H R
def chartSearch (d H R : ℕ) := valueCap d H (lineCap d H R) + lineCap d H R

namespace Chart

variable {d H R n m : ℕ} {A : Mat d} {v : Vec d} {U : Path d} (F : Chart R H d U)

theorem close (ha : MatBound H A) (hv : VecBound H v)
    (hm : m ≤ lineCap d H R) (sign : 0 ≤ F.value (orbit A v m))
    (dvd : F.e ∣ F.value (orbit A v m)) (good : F.Good (orbit A v m)) :
    Short U (orbit A v) (chartSearch d H R) := by
  obtain ⟨i, hi, eq⟩ := F.sufficient sign dvd good
  have small : i ≤ valueCap d H (lineCap d H R) := hi.trans (F.value_le (samples_le ha hv hm))
  exact ⟨i, small.trans le_self_add, m, hm.trans le_add_self, eq⟩

include F in
theorem search (ha : MatBound H A) (hv : VecBound H v) (hit : U n = orbit A v m) :
    Short U (orbit A v) (chartSearch d H R) := by
  obtain ⟨sign, dvd, good⟩ := F.necessary hit
  rcases le_or_gt m (obsStart d H R + H ^ d) with early|late
  · exact F.close ha hv ((early.trans le_self_add).trans le_self_add) sign dvd good
  obtain ⟨b,p,k,bl,bh,ph,eq,cong⟩ :=
    through_index A v F.w F.c F.pos F.slope (repeatStep_pos (obsDim d R)) late dvd
  have bp : b ≤ lineStart d H R := bh
  have pp : p ≤ lineWidth d H R := ph
  have gp (j) : F.Good (orbit A v (b+p*j)) :=
    F.good_later ha hv (by omega) (by omega) (cong j).1 good
  let z (j : ℕ) := F.value (orbit A v (b+p*j))
  have hp : MatBound (growth d H (lineWidth d H R)) (A ^ p) :=
    (ha.pow (Fintype.card_fin d).le p).mono (growth_mono le_rfl le_rfl pp)
  have initial : (z 0).natAbs ≤ valueCap d H (lineStart d H R) := by
    simp only [z, mul_zero, add_zero]
    exact F.value_le (samples_le ha hv bp)
  have existsGood : ∃ j, 0 ≤ z j := ⟨k, by unfold z; rwa [← eq]⟩
  obtain ⟨j, small, pos⟩ := first_hit_bound (F.change_bound hp) (F.change_deg _)
    (mul_self_pos.mpr F.ne) (F.line_step A v b p gp) initial existsGood
  have ml : b+p*j ≤ lineCap d H R := Nat.add_le_add bp (Nat.mul_le_mul pp small)
  exact F.close ha hv ml pos (cong j).2 (gp j)

end Chart

def polySearch (d H R : ℕ) := chartSearch d (chartCap d H R) R + raySearch d H 1

theorem polynomial_hit {d H R n m : ℕ} {A B : Mat d} {v w : Vec d}
    (ha : MatBound H A) (hv : VecBound H v) (hb : MatBound H B) (hw : VecBound H w)
    (poly : IsPoly (orbit A v) R) (hit : orbit A v n = orbit B w m) :
    Short (orbit A v) (orbit B w) (polySearch d H R) := by
  by_cases ne : (A-1).mulVec v = 0
  · have eq : orbit A v 0 = orbit B w m := (fixed ne 0).trans ((fixed ne n).symm.trans hit)
    exact (strip_hit ha hv hb hw eq (Nat.zero_le 1) le_rfl).mono le_add_self
  obtain ⟨F⟩ := chart ha hv poly ne
  have le : H ≤ chartCap d H R := by unfold chartCap; omega
  exact (F.search (hb.mono le) (hw.mono le) hit).mono le_self_add
end OrbitMeet
