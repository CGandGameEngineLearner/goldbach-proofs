import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Core

namespace X13

open Polynomial

noncomputable def red2 (a : ℤ[X]) : (ZMod 2)[X] :=
  a.map (Int.castRingHom (ZMod 2))

def Disk (u : ℤ[X]) (v : ℚ[X]) (s : ℕ) : Prop :=
  ∃ (k : ℤ) (A : ℤ[X]) (L : ℚ[X]), Odd k ∧ A.natDegree ≤ 3 ∧ L.natDegree ≤ 1 ∧
    rat A = C ((k : ℚ)*2^s)*(v-g) + rat u*L ∧
    ¬ ∃ l : (ZMod 2)[X], l.natDegree ≤ 1 ∧ red2 A = red2 u*l

end X13
