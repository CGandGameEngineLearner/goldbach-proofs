import Conjectures.CenterManuscripts.GoelMatrixDecision.N07Criterion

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

open Matrix Polynomial

def changeCap (d H B : ℕ) := H * (d * (d * H * B * H) + H * H + H * 1)

namespace Chart

variable {d H R B : ℕ} {A : Mat d} {y : Vec d} {U : Path d} (F : Chart R H d U)

noncomputable def changePoly (A : Mat d) : ℤ[X] :=
  C F.D * ((∑ i, C ((F.w ᵥ* A) i) * F.P i) - C (F.D * F.c) - C F.D * X)

theorem change_deg (A : Mat d) : (F.changePoly A).natDegree ≤ R+1 := by
  apply (natDegree_C_mul_le ..).trans
  refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le ..).trans (max_le ?_ (by rw [natDegree_C]; omega))
    exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (natDegree_C_mul_le ..).trans ((F.deg i).trans (Nat.le_succ _))
  · exact (natDegree_C_mul_le ..).trans (by simp)

theorem change_bound (ha : MatBound B A) :
    PolyBound (changeCap d H B) (F.changePoly A) := by
  have coeff (i) : ((F.w ᵥ* A) i).natAbs ≤ d * H * B :=
    F.row.dot (w := fun k ↦ A k i) (fun k ↦ ha k i) (Fintype.card_fin d).le
  have total : PolyBound (d * (d*H*B*H)) (∑ i, C ((F.w ᵥ* A) i) * F.P i) := by
    have h := PolyBound.sum (s := univ) (fun i _ ↦ PolyBound.scale (coeff i) (F.coeff i))
    rwa [card_univ, Fintype.card_fin] at h
  apply PolyBound.scale F.scale
  refine (total.sub (PolyBound.const ?_)).sub (PolyBound.scale F.scale PolyBound.term)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul F.scale F.offset

theorem change_eval (A : Mat d) (good : F.Good y) :
    (F.changePoly A).eval (F.value y) =
      F.D * F.D * (F.value (A.mulVec y) - F.value y) := by
  have total : (∑ i, C ((F.w ᵥ* A) i) * F.P i).eval (F.value y) =
      F.D * (F.w ⬝ᵥ A.mulVec y) := by
    rw [eval_finsetSum, dotProduct_mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [eval_mul, eval_C, good i, mul_left_comm]
  rw [changePoly, eval_mul, eval_C, eval_sub, eval_sub, total, eval_C, eval_mul, eval_C, eval_X]
  unfold value
  ring

theorem line_step (A : Mat d) (v : Vec d) (b p : ℕ)
    (good : ∀ j, F.Good (orbit A v (b+p*j))) (j : ℕ) :
    (F.changePoly (A^p)).eval (F.value (orbit A v (b+p*j))) =
      F.D * F.D * (F.value (orbit A v (b+p*(j+1))) - F.value (orbit A v (b+p*j))) := by
  rw [F.change_eval _ (good j), Nat.mul_succ, ← Nat.add_assoc, orbit_add A v (b+p*j) p]

end Chart
end OrbitMeet
