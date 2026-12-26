import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Build
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M21

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Geo.Tate.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
-- Reopen Mathlib names before entering the local namespace.
open WeierstrassCurve
namespace OgpMobiusProof

/-! A marked point of order five with a varying additional level. -/
noncomputable section
namespace OGP.Geo
open Polynomial WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
  RamanujanPeterssonGeneral Dw Finset

def curve {R : Type} [CommRing R] (s : R) := tnf s (s-1)
def model : WeierstrassCurve ℤ[X] := curve X
def disc : ℤ[X] := model.Δ
def cover (M : ℕ) : Poly := model.Φ (M:ℤ)
def exclude (M : ℕ) : Poly := ∏ j ∈ Ico 1 (5*M), model.ΨSq (j:ℤ)

theorem map_model {R : Type} [CommRing R] (f : ℤ[X] →+* R) :
    model.map f = curve (f X) := by
  ext <;> simp [model,curve,tnf,WeierstrassCurve.map]

theorem disc_at {R : Type} [CommRing R] (f : ℤ[X] →+* R) :
    f disc = (curve (f X)).Δ := by
  rw [disc,← map_model f,WeierstrassCurve.map_Δ]

theorem disc_ne : disc ≠ 0 := by
  intro h
  have a := disc_at (evalRingHom (0:ℤ))
  rw [h] at a
  norm_num [curve,tnf_Δ] at a

theorem cover_monic (M : ℕ) : (cover M).Monic := by
  simpa only [C_0,zero_mul,sub_zero,cover] using model.monic_Φ_sub_C_mul_ΨSq (M:ℤ) 0

theorem cover_map {R : Type} [CommRing R] (f : ℤ[X] →+* R) (M : ℕ) :
    (cover M).map f = (curve (f X)).Φ (M:ℤ) := by
  rw [cover,← map_model f,WeierstrassCurve.map_Φ]

variable {F : Type} [Field F] [DecidableEq F] {s : F}

theorem elliptic (u : (curve s).Δ ≠ 0) : (curve s).IsElliptic :=
  (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr u)

theorem origin (u : (curve s).Δ ≠ 0) : (curve s).toAffine.Nonsingular 0 0 :=
  tnf_nonsingular_zero _ _ u

theorem origin_order (u : (curve s).Δ ≠ 0) :
    addOrderOf (Point.some 0 0 (origin u)) = 5 := (five_iff u).mpr rfl

theorem origin_two (u : (curve s).Δ ≠ 0) :
    2 • (Point.some 0 0 (origin u) : (curve s).toAffine.Point) ≠ 0 := by
  intro h
  have e := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [origin_order u] at e
  exact (by decide : ¬5 ∣ 2) e

theorem cover_regular (M : ℕ) (m : 0 < M) : Regular (cover M) := by
  classical
  have u : (curve (inc X)).Δ ≠ 0 := by rw [← disc_at inc]; exact (map_ne_zero_iff inc incl).mpr disc_ne
  haveI := elliptic u
  rw [Regular,cover_map]
  simpa only [C_0,zero_mul,sub_zero] using separable_Φ_sub _ (m:=M)
    (Nat.cast_ne_zero.mpr m.ne') (origin u) (origin_two u)

theorem cover_at (M : ℕ) (s x : F) :
    atXY s x (cover M) = ((curve s).Φ (M:ℤ)).eval x := by
  have e := cover_map (atS s) M
  rw [atS_X] at e
  rw [← e,eval_map]
  rfl

theorem exclude_at (M : ℕ) (s x : F) :
    atXY s x (exclude M) = ∏ j ∈ Ico 1 (5*M), ((curve s).ΨSq (j:ℤ)).eval x := by
  rw [exclude,map_prod]
  apply prod_congr rfl
  intro j _
  have e := map_model (atS s)
  rw [atS_X] at e
  rw [← e,WeierstrassCurve.map_ΨSq,eval_map]
  rfl
end OGP.Geo
