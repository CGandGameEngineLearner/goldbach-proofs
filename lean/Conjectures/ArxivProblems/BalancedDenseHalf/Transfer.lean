import Conjectures.ArxivProblems.BalancedDenseHalf.Identity0
import Conjectures.ArxivProblems.BalancedDenseHalf.Identity1
import Conjectures.ArxivProblems.BalancedDenseHalf.Identity2
import Conjectures.ArxivProblems.BalancedDenseHalf.Identity3
import Conjectures.ArxivProblems.BalancedDenseHalf.Identity4
import Conjectures.ArxivProblems.BalancedDenseHalf.Identity5
import Conjectures.ArxivProblems.BalancedDenseHalf.Identity6
import Conjectures.ArxivProblems.BalancedDenseHalf.Identity7

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section
namespace State

theorem equalRows (i : ℕ) (hi : i < 80) : EqualRow i := by
  match i with
  | 0 => exact eq0
  | 1 => exact eq1
  | 2 => exact eq2
  | 3 => exact eq3
  | 4 => exact eq4
  | 5 => exact eq5
  | 6 => exact eq6
  | 7 => exact eq7
  | 8 => exact eq8
  | 9 => exact eq9
  | 10 => exact eq10
  | 11 => exact eq11
  | 12 => exact eq12
  | 13 => exact eq13
  | 14 => exact eq14
  | 15 => exact eq15
  | 16 => exact eq16
  | 17 => exact eq17
  | 18 => exact eq18
  | 19 => exact eq19
  | 20 => exact eq20
  | 21 => exact eq21
  | 22 => exact eq22
  | 23 => exact eq23
  | 24 => exact eq24
  | 25 => exact eq25
  | 26 => exact eq26
  | 27 => exact eq27
  | 28 => exact eq28
  | 29 => exact eq29
  | 30 => exact eq30
  | 31 => exact eq31
  | 32 => exact eq32
  | 33 => exact eq33
  | 34 => exact eq34
  | 35 => exact eq35
  | 36 => exact eq36
  | 37 => exact eq37
  | 38 => exact eq38
  | 39 => exact eq39
  | 40 => exact eq40
  | 41 => exact eq41
  | 42 => exact eq42
  | 43 => exact eq43
  | 44 => exact eq44
  | 45 => exact eq45
  | 46 => exact eq46
  | 47 => exact eq47
  | 48 => exact eq48
  | 49 => exact eq49
  | 50 => exact eq50
  | 51 => exact eq51
  | 52 => exact eq52
  | 53 => exact eq53
  | 54 => exact eq54
  | 55 => exact eq55
  | 56 => exact eq56
  | 57 => exact eq57
  | 58 => exact eq58
  | 59 => exact eq59
  | 60 => exact eq60
  | 61 => exact eq61
  | 62 => exact eq62
  | 63 => exact eq63
  | 64 => exact eq64
  | 65 => exact eq65
  | 66 => exact eq66
  | 67 => exact eq67
  | 68 => exact eq68
  | 69 => exact eq69
  | 70 => exact eq70
  | 71 => exact eq71
  | 72 => exact eq72
  | 73 => exact eq73
  | 74 => exact eq74
  | 75 => exact eq75
  | 76 => exact eq76
  | 77 => exact eq77
  | 78 => exact eq78
  | 79 => exact eq79
  | n + 80 => omega

theorem Meets.single {z : State} {i : ℕ} (p : z.Pass i) : z.Meets (2^i) := by
  intro j hj
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hj
  exact hj ▸ p

theorem Meets.join {z : State} {m n : ℕ} (h : z.Meets m) (k : z.Meets n) :
    z.Meets (m ||| n) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (h i) (k i)

theorem Meets.allowed {z : State} {m : ℕ} (h : z.Meets m) (hm : m < 2^80) :
    Allowed m z.vec := by
  intro i hi t
  have hi' : m.testBit i = true := by
    change m >>> i % (1 <<< 1) = 1 at hi
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_one] at hi
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    exact hi
  have ht : i < 80 := by
    by_contra! hu
    have hz : m < 2^i := hm.trans_le (Nat.pow_le_pow_right (by decide) hu)
    rw [Nat.testBit_lt_two_pow hz] at hi'
    contradiction
  exact equalRows i ht z t (h i hi')

theorem Meets.exclude {z : State} {m : ℕ} {b : Cell} (h : z.Meets m)
    (hm : m < 2^80) (hf : Refuted m b) (hb : b.Holds z.vec) : False :=
  hf.sound (h.allowed hm) hb

end State
end


end BDH
