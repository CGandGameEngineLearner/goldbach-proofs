import Conjectures.TriangleLogSaving.Lp01.PBase
import Mathlib.Data.Fin.VecNotation

namespace LP01

def w : Fin 12 → ℕ := ![86675647, 86725837, 86704617, 87033677, 87254297, 87276307, 87303527, 87320777, 87334952, 87638057, 87792212, 87813007]
def x : Fin 12 → ℕ := ![71664, 82929, 3400244463, 3400125768, 575834, 633399, 3399855918, 3399838668, 3399824493, 3399521388, 1113749, 1170099]
def z : ℕ := 3400180418
def probe (i : Fin 12) : Finset ℕ := if i = 0 then {x 0,z} else {x i}
def probes : Finset ℕ := Finset.univ.image w
def readAt (h : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i => w i = h)).biUnion probe

end LP01
