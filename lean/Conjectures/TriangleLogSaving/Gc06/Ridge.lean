import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- The CFZ counting framework and normalizations are from the verified GreenTao2008 project.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open GreenTao
structure Ridge (k : ℕ) where
  c : Fin k → Fin k → ℤ
  diag : ∀ i, c i i = 0
  nz : ∀ i j, i ≠ j → c i j ≠ 0
  cap : ∀ i j, (c i j).natAbs ≤ k

def lin {k N : ℕ} (R : Ridge k) (j : Fin k) (x : Fin k → ZMod N) : ZMod N :=
  ∑ i, (R.c j i : ZMod N) * x i

theorem linInd {k N : ℕ} (R : Ridge k) (j : Fin k) (f : ZMod N → ℝ) :
    IndepOf j (fun x => f (lin R j x)) := by
  intro x y h
  apply congrArg f
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · simp [hi, R.diag]
  rw [h i hi]

theorem coeff {k N : ℕ} (R : Ridge k) (hk : k < N) (j i : Fin k) (hi : i ≠ j) :
    (R.c j i : ZMod N) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro d
  have h := Int.natAbs_le_of_dvd_ne_zero d (R.nz j i (Ne.symm hi))
  have := R.cap j i
  omega

end TileC
