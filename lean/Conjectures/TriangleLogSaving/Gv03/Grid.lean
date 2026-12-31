import Conjectures.TriangleLogSaving.Gv03.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace CellP

def stepM (n : ℕ) := (range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt (Real.log n)) then (2:ℕ)^j else 0
def step (n : ℕ) := 2 * stepM n
def start (n : ℕ) := (n+3)/4
def finish (n : ℕ) := (n+1)/2
def seg (n : ℕ) := Ico (start n) (finish n)
def bigB (n : ℕ) := (seg n).filter (fun x => (n-x).Prime)
def rough (n : ℕ) := (seg n).filter (fun x => tau n < Real.log (n-x).minFac)
def seen (n x : ℕ) :=
  ((rough n).filter (fun v => v % step n = x % step n)).card
def block (n a : ℕ) :=
  (seg n).filter (fun x => (x - start n) / step n = a)
def freq (n : ℕ) := (seg n).card / step n
def edge (n a : ℕ) := n+1 - min (finish n) (start n + a * step n)
def extent (n : ℕ) := ((seg n).card : ℝ) / step n
def rate (n : ℕ) := extent n * rat (oddP (boundP n))
def hits (n a Q z : ℕ) :=
  ((range Q).erase a).filter (fun b => good (oddP (boundP n)) (step n) a {b} z)

end CellP
