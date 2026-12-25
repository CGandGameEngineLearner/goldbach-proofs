import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.RidgeFocus
-- SPDX-License-Identifier: Apache-2.0

namespace Linnik2.Skew.Band.Sedge.Oak
noncomputable section
open Finset
open Willow

def packed (j : ℕ) := miss j 0 + radix * book j topIndex
def includeStep (z : ℕ) : ℕ → ℕ
 | 0 => z
 | k+1 => includeStep z k ||| (z >>> (30*(k+1)))
def cond (z s d : ℕ) := z &&& includeStep (z >>> (30*s)) d
def linear (x : ℕ) (i r : ℕ) :=
  if i ≠ 0 ∧ x % radix = 0 then full else ((i-2)*full - (r % radix))/(i+1)
def tap (x : ℕ) : ℕ → ℕ × ℕ × ℕ
 | 0 => (x,0,0)
 | i+1 =>
   let q := tap x i
   let m := linear q.1 i q.2.1
   (q.1 >>> 30,(q.2.1 >>> 30) +
     (if 2 ≤ i then full - min m q.2.2 else 0) * (x >>> 30),m)

def payout (z i : ℕ) := (tap z (i+1)).2.2

def descend (j i z : ℕ) : ℕ → ℕ → ℕ
 | 0,_ => 0
 | _+1,0 => 0
 | m+1,t+1 =>
    let a := if t = 0 ∨ i ≤ t+1 then 0
      else if place j (i-(t+1)) then full else min (payout z (t+1)) (payout z t)
    a + descend j i z m t
def piece (j i d y : ℕ) :=
  let z := cond (packed j) (y*d) d
  descend j i z d (i-y*d)
def act (j i d : ℕ) :=
  ((List.range (i / d + 1)).map (piece j i d)).sum / (i+1)
def present (j d : ℕ) := act j (Willow.b j / step) d

end
end Linnik2.Skew.Band.Sedge.Oak

namespace Linnik2.Skew.Band.Sedge.Oak
noncomputable section
open Finset
open Willow

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem talliesVerified :
((((((present 80 6 = 760962) ∧
(present 81 6 = 755937)) ∧
((present 82 6 = 750850) ∧
((present 83 6 = 746653) ∧
(present 84 6 = 741267)))) ∧
(((present 85 6 = 735831) ∧
((present 86 6 = 731331) ∧
(present 87 6 = 725504))) ∧
((present 88 6 = 719632) ∧
((present 89 6 = 714752) ∧
(present 90 6 = 708382))))) ∧
((((present 91 6 = 701957) ∧
(present 92 6 = 696560)) ∧
((present 93 6 = 689475) ∧
((present 94 6 = 682301) ∧
(present 95 6 = 676142)))) ∧
(((present 96 6 = 667983) ∧
((present 97 6 = 659753) ∧
(present 98 6 = 652468))) ∧
((present 99 6 = 642793) ∧
((present 100 6 = 633016) ∧
(present 101 6 = 624172)))))) ∧
(((((present 102 6 = 612342) ∧
(present 103 6 = 600485)) ∧
((present 104 6 = 589383) ∧
((present 105 6 = 574736) ∧
(present 106 6 = 559917)))) ∧
(((present 107 6 = 545857) ∧
((present 108 6 = 527208) ∧
(present 109 6 = 508399))) ∧
((present 110 6 = 490054) ∧
((present 111 6 = 465878) ∧
(present 112 6 = 441400))))) ∧
((((present 113 6 = 416712) ∧
(present 114 6 = 384345)) ∧
((present 115 6 = 350712) ∧
((present 116 6 = 316013) ∧
(present 117 6 = 269018)))) ∧
(((present 118 6 = 220970) ∧
((present 119 6 = 180504) ∧
(present 120 6 = 127694))) ∧
((present 121 6 = 71718) ∧
((present 122 6 = 39795) ∧
(present 123 6 = 12327))))))) :=
⟨⟨⟨⟨⟨(by decide +kernel),
(by decide +kernel)⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩,
⟨⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨(by decide +kernel),
(by decide +kernel)⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩,
⟨⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(by decide +kernel),
(by decide +kernel)⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩,
⟨⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨(by decide +kernel),
(by decide +kernel)⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩,
⟨⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩⟩⟩⟩

theorem count80 : present 80 6 = 760962 := talliesVerified.1.1.1.1.1
theorem count81 : present 81 6 = 755937 := talliesVerified.1.1.1.1.2
theorem count82 : present 82 6 = 750850 := talliesVerified.1.1.1.2.1
theorem count83 : present 83 6 = 746653 := talliesVerified.1.1.1.2.2.1
theorem count84 : present 84 6 = 741267 := talliesVerified.1.1.1.2.2.2
theorem count85 : present 85 6 = 735831 := talliesVerified.1.1.2.1.1
theorem count86 : present 86 6 = 731331 := talliesVerified.1.1.2.1.2.1
theorem count87 : present 87 6 = 725504 := talliesVerified.1.1.2.1.2.2
theorem count88 : present 88 6 = 719632 := talliesVerified.1.1.2.2.1
theorem count89 : present 89 6 = 714752 := talliesVerified.1.1.2.2.2.1
theorem count90 : present 90 6 = 708382 := talliesVerified.1.1.2.2.2.2
theorem count91 : present 91 6 = 701957 := talliesVerified.1.2.1.1.1
theorem count92 : present 92 6 = 696560 := talliesVerified.1.2.1.1.2
theorem count93 : present 93 6 = 689475 := talliesVerified.1.2.1.2.1
theorem count94 : present 94 6 = 682301 := talliesVerified.1.2.1.2.2.1
theorem count95 : present 95 6 = 676142 := talliesVerified.1.2.1.2.2.2
theorem count96 : present 96 6 = 667983 := talliesVerified.1.2.2.1.1
theorem count97 : present 97 6 = 659753 := talliesVerified.1.2.2.1.2.1
theorem count98 : present 98 6 = 652468 := talliesVerified.1.2.2.1.2.2
theorem count99 : present 99 6 = 642793 := talliesVerified.1.2.2.2.1
theorem count100 : present 100 6 = 633016 := talliesVerified.1.2.2.2.2.1
theorem count101 : present 101 6 = 624172 := talliesVerified.1.2.2.2.2.2
theorem count102 : present 102 6 = 612342 := talliesVerified.2.1.1.1.1
theorem count103 : present 103 6 = 600485 := talliesVerified.2.1.1.1.2
theorem count104 : present 104 6 = 589383 := talliesVerified.2.1.1.2.1
theorem count105 : present 105 6 = 574736 := talliesVerified.2.1.1.2.2.1
theorem count106 : present 106 6 = 559917 := talliesVerified.2.1.1.2.2.2
theorem count107 : present 107 6 = 545857 := talliesVerified.2.1.2.1.1
theorem count108 : present 108 6 = 527208 := talliesVerified.2.1.2.1.2.1
theorem count109 : present 109 6 = 508399 := talliesVerified.2.1.2.1.2.2
theorem count110 : present 110 6 = 490054 := talliesVerified.2.1.2.2.1
theorem count111 : present 111 6 = 465878 := talliesVerified.2.1.2.2.2.1
theorem count112 : present 112 6 = 441400 := talliesVerified.2.1.2.2.2.2
theorem count113 : present 113 6 = 416712 := talliesVerified.2.2.1.1.1
theorem count114 : present 114 6 = 384345 := talliesVerified.2.2.1.1.2
theorem count115 : present 115 6 = 350712 := talliesVerified.2.2.1.2.1
theorem count116 : present 116 6 = 316013 := talliesVerified.2.2.1.2.2.1
theorem count117 : present 117 6 = 269018 := talliesVerified.2.2.1.2.2.2
theorem count118 : present 118 6 = 220970 := talliesVerified.2.2.2.1.1
theorem count119 : present 119 6 = 180504 := talliesVerified.2.2.2.1.2.1
theorem count120 : present 120 6 = 127694 := talliesVerified.2.2.2.1.2.2
theorem count121 : present 121 6 = 71718 := talliesVerified.2.2.2.2.1
theorem count122 : present 122 6 = 39795 := talliesVerified.2.2.2.2.2.1
theorem count123 : present 123 6 = 12327 := talliesVerified.2.2.2.2.2.2

end
end Linnik2.Skew.Band.Sedge.Oak
