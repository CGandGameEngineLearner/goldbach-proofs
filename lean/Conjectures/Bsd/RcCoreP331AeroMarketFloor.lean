import Mathlib
import Conjectures.Bsd.ClosureRcCoreP331V1

/- SPDX-License-Identifier: Apache-2.0
Proof of Conjectures.Bsd.RcCoreP331AeroMarketFloor
(Conjectures.Bsd.RcCoreP331V1.Aero.AeroMarketFloorProp).
Adapted to the interface in Conjectures.Bsd.ClosureRcCoreP331V1
(originating from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace RcCoreP331AeroMarketFloorProof

open Conjectures.Bsd.RcCoreP331V1.Aero

private def mkFloor {S K A : Type} [Field K] [AddCommMonoid A] [Module K A]
    (P : Market S K) : Floor P A where
  carrier := ULift.{1, 0} {f : Reader S K A → EReal // ∃ D : Device S A, ∀ R, f R = P.worth (read R D)}
  ord :=
    { le := fun x y => ∀ R : Reader S K A, x.down.val R ≤ y.down.val R
      le_refl := fun _ _ => le_rfl
      le_trans := fun _ _ _ hxy hyz R => (hxy R).trans (hyz R)
      le_antisymm := fun x y hxy hyx => by
        cases x with
        | up x =>
          cases y with
          | up y =>
            congr 1
            apply Subtype.ext
            funext R
            exact le_antisymm (hxy R) (hyx R) }
  mint := fun D => ULift.up ⟨fun R => P.worth (read R D), ⟨D, fun _ => rfl⟩⟩
  run := fun R x => x.down.val R
  onto := by
    rintro ⟨⟨f, ⟨D, hD⟩⟩⟩
    refine ⟨D, ?_⟩
    apply ULift.ext
    apply Subtype.ext
    funext R
    exact (hD R).symm
  formula := fun _ _ => rfl
  le_iff := Iff.rfl

private theorem read_bonus {S K A : Type} [Field K] [AddCommMonoid A] [Module K A]
    (R : Reader S K A) (D : Device S A) (c : ℝ) :
    read R (D.bonus c) = (read R D).bonus c := rfl

end RcCoreP331AeroMarketFloorProof

theorem Conjectures.Bsd.RcCoreP331AeroMarketFloor : (Conjectures.Bsd.RcCoreP331V1.Aero.AeroMarketFloorProp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S K A _ _ _ P
    exact ⟨RcCoreP331AeroMarketFloorProof.mkFloor P⟩
  · intro S K A _ _ _ P F D c R
    rw [F.formula, F.formula, RcCoreP331AeroMarketFloorProof.read_bonus, P.bonus]
  · intro S K A _ _ _ P F D E e hloc hval hw
    have heq (R : Conjectures.Bsd.RcCoreP331V1.Aero.Reader S K A) :
        F.run R (F.mint D) = F.run R (F.mint E) := by
      rw [F.formula, F.formula]
      exact P.iso e hloc (fun x => congrArg R.eval (hval x)) hw
    exact ⟨F.le_iff.mpr fun R => (heq R).le, F.le_iff.mpr fun R => (heq R).ge⟩
