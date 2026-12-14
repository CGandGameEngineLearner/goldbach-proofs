import Conjectures.Goldbach.F8Direct.FixedPointProgram
import Conjectures.Goldbach.F8Direct.FixedTrigKernel
import Conjectures.Goldbach.F8Direct.FixedConstants

namespace F8Direct.FixedTrigProgram
open FixedPoint

def polynomialProgram (cs : Nat → Int × Int) (bs : List Bounds) : List Step := [
  ⟨.mul 0 0, bs.getD 0 zeroBound⟩,
  ⟨.rational (cs 4).1 (cs 4).2, bs.getD 1 zeroBound⟩,
  ⟨.mul 1 0, bs.getD 2 zeroBound⟩,
  ⟨.rational (cs 3).1 (cs 3).2, bs.getD 3 zeroBound⟩,
  ⟨.add 0 1, bs.getD 4 zeroBound⟩,
  ⟨.mul 4 0, bs.getD 5 zeroBound⟩,
  ⟨.rational (cs 2).1 (cs 2).2, bs.getD 6 zeroBound⟩,
  ⟨.add 0 1, bs.getD 7 zeroBound⟩,
  ⟨.mul 7 0, bs.getD 8 zeroBound⟩,
  ⟨.rational (cs 1).1 (cs 1).2, bs.getD 9 zeroBound⟩,
  ⟨.add 0 1, bs.getD 10 zeroBound⟩,
  ⟨.mul 10 0, bs.getD 11 zeroBound⟩,
  ⟨.rational (cs 0).1 (cs 0).2, bs.getD 12 zeroBound⟩,
  ⟨.add 0 1, bs.getD 13 zeroBound⟩
]

noncomputable def polynomialValue (cs : Nat → Int × Int) (u : ℝ) : ℝ :=
  (cs 0).1/(cs 0).2+u*u*((cs 1).1/(cs 1).2+u*u*((cs 2).1/(cs 2).2+
    u*u*((cs 3).1/(cs 3).2+u*u*((cs 4).1/(cs 4).2))))

theorem polynomial_value (cs : Nat → Int × Int) (bs : List Bounds) (u : ℝ) :
    (evalProgram [u] (polynomialProgram cs bs)).getD 0 0 = polynomialValue cs u := by
  simp [polynomialProgram,evalProgram,evalStep,polynomialValue]

theorem polynomial_bound (cs : Nat → Int × Int) (bs : List Bounds) (seed : Bounds) :
    (programBounds [seed] (polynomialProgram cs bs)).getD 0 zeroBound =
      bs.getD 13 zeroBound := rfl

def cosCoefficients : Nat → Int × Int
  | 0 => (1,1)
  | 1 => (-1,2)
  | 2 => (1,24)
  | 3 => (-1,720)
  | _ => (1,40320)

def sinCoefficients : Nat → Int × Int
  | 0 => (1,1)
  | 1 => (-1,6)
  | 2 => (1,120)
  | 3 => (-1,5040)
  | _ => (1,362880)

theorem cos_value (u : ℝ) : polynomialValue cosCoefficients u = FixedTrig.cos8 u := by
  norm_num [polynomialValue,cosCoefficients,FixedTrig.cos8]
  ring

theorem sin_value (u : ℝ) : u*polynomialValue sinCoefficients u = FixedTrig.sin9 u := by
  norm_num [polynomialValue,sinCoefficients,FixedTrig.sin9]
  ring

theorem polynomial_contains (cs : Nat → Int × Int) (bs : List Bounds) {seed : Bounds} {u : ℝ}
    (hu : Contains FixedConstants.scale seed u)
    (hc : checkProgram FixedConstants.scale [seed] (polynomialProgram cs bs) = true) :
    Contains FixedConstants.scale (bs.getD 13 zeroBound) (polynomialValue cs u) := by
  have h := result_sound FixedConstants.scale_pos (polynomialProgram cs bs)
    (encloses_cons (encloses_nil FixedConstants.scale) hu) hc 0
  rw [polynomial_value,polynomial_bound] at h
  exact h

theorem cos_polynomial_contains (bs : List Bounds) {seed : Bounds} {u : ℝ}
    (hu : Contains FixedConstants.scale seed u)
    (hc : checkProgram FixedConstants.scale [seed] (polynomialProgram cosCoefficients bs) = true) :
    Contains FixedConstants.scale (bs.getD 13 zeroBound) (FixedTrig.cos8 u) := by
  rw [← cos_value]
  exact polynomial_contains cosCoefficients bs hu hc

theorem sin_polynomial_contains (bs : List Bounds) {seed result : Bounds} {u : ℝ}
    (hu : Contains FixedConstants.scale seed u)
    (hc : checkProgram FixedConstants.scale [seed] (polynomialProgram sinCoefficients bs) = true)
    (hm : MulCheck FixedConstants.scale seed (bs.getD 13 zeroBound) result) :
    Contains FixedConstants.scale result (FixedTrig.sin9 u) := by
  rw [← sin_value]
  exact mul_sound FixedConstants.scale_pos hu (polynomial_contains sinCoefficients bs hu hc) hm

end F8Direct.FixedTrigProgram
