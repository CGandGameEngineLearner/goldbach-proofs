import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

namespace Large

def tgt : ℚ := 425/6498
def floorCost : ℚ := 4*tgt-1/4

structure Recipe where
  full : Bool
  size : ℚ
  impossible : Bool
  slope : ℚ
  weight : ℚ

inductive Chart where
  | empty
  | solve (r : Recipe)
  | cutX (i j : Chart)
  | cutU (i j : Chart)
  | cutG (i j : Chart)

def both (a b : ℚ) (f : ℚ → Bool) : Bool := f a && f b

def testQuad (m n : ℚ) : Bool :=
  if n ≤ -floorCost then decide (0 ≤ 4*m+2*n+floorCost)
  else decide (n^2 ≤ 4*floorCost*m)

def Recipe.portion (r : Recipe) (h : ℚ) : ℚ := if r.full then h else r.size

def Recipe.split (r : Recipe) (p x : ℚ) : Bool :=
  let h := 1-p-x
  let w := r.portion h
  decide (1/2-p ≤ w) && decide (w ≤ h)

def Recipe.vertex (r : Recipe) (p x y u g : ℚ) : Bool :=
  let h := 1-p-x
  let j := 1-p-y
  let a := r.portion h
  let b := r.portion j
  let cheap := tgt-((a+b)/4-a*b)*u-a*b*g
  let inc := (a*b-(1/2-p)*(a+b)/2)*u+(h*j-a*b)*g
  let e := tgt-(x+y)/4+x*y+inc
  let base := 4*tgt-(x+y)/2+x*y
  let v := if r.slope < 0 then 22/23*inc else if r.slope = 0 then
      base+22/23*e-156/575*x*y else
      base+(16*r.slope-2)*e-8*r.slope^2*x*y
  let H := g*h*j
  let α := r.weight
  let q := (1-α)*u
  let A := v-(2*α-1)*H
  let D := (q^2/4+α*q)*h*j+α^2*H
  decide (0 ≤ cheap) &&
    if r.impossible then decide (x*y/4 ≤ e)
    else testQuad (A-D) (q*(h+j)/4-2*A)

def Recipe.verify (r : Recipe) (p x y u v g k : ℚ) : Bool :=
  decide (0 ≤ r.weight) && decide (r.weight ≤ 13/20) &&
  decide (r.slope ≤ 0 ∨ 1/8 ≤ r.slope) &&
  both x y (r.split p) &&
  both x y fun a => both x y fun b =>
    both u v fun c => both g k fun d => r.vertex p a b c d

def Chart.valid (p x y u v g k : ℚ) : Chart → Bool
  | .empty => decide (3/2 < 2*g+u)
  | .solve r => r.verify p x y u v g k
  | .cutX i j => valid p x ((x+y)/2) u v g k i && valid p ((x+y)/2) y u v g k j
  | .cutU i j => valid p x y u ((u+v)/2) g k i && valid p x y ((u+v)/2) v g k j
  | .cutG i j => valid p x y u v g ((g+k)/2) i && valid p x y u v ((g+k)/2) k j

end Large

end BDH
