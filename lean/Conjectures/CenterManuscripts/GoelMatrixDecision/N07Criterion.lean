import Conjectures.CenterManuscripts.GoelMatrixDecision.N06Chart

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

open Recurrence Polynomial

def obsDim (d R : ℕ) := limb (d+1) R + 1*d
def obsBound (H R : ℕ) := limb (H+H) R + H*H
def obsStart (d H R : ℕ) := startAt (obsDim d R) (obsBound H R)
def obsPeriod (d R : ℕ) := repeatStep (obsDim d R)

namespace Chart

variable {d H R n m : ℕ} {A : Mat d} {v y : Vec d} {U : Path d} (F : Chart R H d U)

def value (y : Vec d) := F.w ⬝ᵥ y - F.c

def Good (y : Vec d) := ∀ i, (F.P i).eval (F.value y) = F.D * y i

theorem necessary (hit : U n = y) : 0 ≤ F.value y ∧ F.e ∣ F.value y ∧ F.Good y := by
  have eq : F.value y = F.e * n := hit ▸ F.read n
  refine ⟨eq.symm ▸ mul_nonneg F.pos.le (Int.natCast_nonneg n), ⟨n, eq⟩, ?_⟩
  intro i
  rw [eq, ← hit]
  exact F.point n i

theorem sufficient (sign : 0 ≤ F.value y) (dvd : F.e ∣ F.value y) (good : F.Good y) :
    ∃ n ≤ (F.value y).natAbs, U n = y := by
  obtain ⟨k, hk⟩ := dvd
  have zero : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ sign) F.pos
  have eq : F.value y = F.e * (k.toNat : ℤ) := by rw [Int.toNat_of_nonneg zero, hk]
  refine ⟨k.toNat, ?_, ?_⟩
  · rw [eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 F.pos.ne')
  · funext i
    apply mul_left_cancel₀ F.ne
    rw [← F.point, ← eq]
    exact good i

include F in
theorem one_le : 1 ≤ H := le_trans (Int.natAbs_pos.2 F.pos.ne') F.slope

theorem value_le {B : ℕ} (hy : VecBound B y) : (F.value y).natAbs ≤ d*H*B+H :=
  (Int.natAbs_sub_le ..).trans (Nat.add_le_add (F.row.dot hy (Fintype.card_fin d).le) F.offset)

theorem good_rec (ha : MatBound H A) (hv : VecBound H v) (i : Fin d) :
    Realized (obsDim d R) (obsBound H R) (fun k ↦
      (F.P i).eval (F.value (orbit A v k)) - F.D * orbit A v k i) := by
  have z : Realized (d+1) (H+H) (fun k ↦ F.value (orbit A v k)) :=
    (Realized.observe ha hv F.row).sub (Realized.const F.offset F.one_le)
  exact (z.eval_poly (F.one_le.trans le_self_add) (F.deg i) ((F.coeff i).mono le_self_add)).sub
    ((Realized.const F.scale F.one_le).mul (Realized.coord ha hv F.one_le i))

theorem good_later (ha : MatBound H A) (hv : VecBound H v)
    (hn : obsStart d H R < n) (hm : obsStart d H R < m)
    (eq : n ≡ m [MOD obsPeriod d R]) (good : F.Good (orbit A v n)) :
    F.Good (orbit A v m) :=
  fun i ↦ sub_eq_zero.mp (((F.good_rec ha hv i).periodic n m hn hm eq).1
    (sub_eq_zero.mpr (good i)))

end Chart
end OrbitMeet
