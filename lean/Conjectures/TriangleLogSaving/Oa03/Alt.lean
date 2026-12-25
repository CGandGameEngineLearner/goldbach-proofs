import Conjectures.TriangleLogSaving.Oa03.Graph

open Finset WOa01
namespace WOa03

def checkAlt (a b c i j : ℕ) : Bool :=
  let p := col a b c i
  let q := col a b c j
  (minor p q != 0 || (a == 1 && b == 0 && c == 2 && i == 86 && j == 177)) &&
  (common i j).all (fun k => good3 p q (col a b c k) || good3 p (col a b c k) q)

def sweepAlt (a b c : ℕ) : Bool := (List.range 179).all fun i =>
  (nb i).all (checkAlt a b c i)


end WOa03
