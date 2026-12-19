import Conjectures.Goldbach.F8Direct.FixedPointProgram
import Conjectures.Goldbach.F8Direct.FixedLogKernel
import Conjectures.Goldbach.F8Direct.FixedConstants

namespace F8Direct.FixedLogProgram
open FixedPoint

def program (a b : Int) (k : Nat) (bs : List Bounds) : List Step := [
  ⟨.rational a b, bs.getD 0 zeroBound⟩,
  ⟨.mul 0 0, bs.getD 1 zeroBound⟩,
  ⟨.rational 1 11, bs.getD 2 zeroBound⟩,
  ⟨.mul 1 0, bs.getD 3 zeroBound⟩,
  ⟨.rational 1 9, bs.getD 4 zeroBound⟩,
  ⟨.add 0 1, bs.getD 5 zeroBound⟩,
  ⟨.mul 4 0, bs.getD 6 zeroBound⟩,
  ⟨.rational 1 7, bs.getD 7 zeroBound⟩,
  ⟨.add 0 1, bs.getD 8 zeroBound⟩,
  ⟨.mul 7 0, bs.getD 9 zeroBound⟩,
  ⟨.rational 1 5, bs.getD 10 zeroBound⟩,
  ⟨.add 0 1, bs.getD 11 zeroBound⟩,
  ⟨.mul 10 0, bs.getD 12 zeroBound⟩,
  ⟨.rational 1 3, bs.getD 13 zeroBound⟩,
  ⟨.add 0 1, bs.getD 14 zeroBound⟩,
  ⟨.mul 13 0, bs.getD 15 zeroBound⟩,
  ⟨.rational 1 1, bs.getD 16 zeroBound⟩,
  ⟨.add 0 1, bs.getD 17 zeroBound⟩,
  ⟨.mul 17 0, bs.getD 18 zeroBound⟩,
  ⟨.rational 2 1, bs.getD 19 zeroBound⟩,
  ⟨.mul 0 1, bs.getD 20 zeroBound⟩,
  ⟨.rational k 1, bs.getD 21 zeroBound⟩,
  ⟨.mul 0 22, bs.getD 22 zeroBound⟩,
  ⟨.add 0 2, bs.getD 23 zeroBound⟩
]

noncomputable def horner (u : ℝ) : ℝ :=
  2*(u*(1+u*u*(1/3+u*u*(1/5+u*u*(1/7+u*u*(1/9+u*u*(1/11)))))))

theorem horner_eq_series (u : ℝ) : horner u = FixedLog.series6 u := by
  norm_num [horner, FixedLog.series6, Finset.sum_range_succ]
  ring

theorem program_value (a b : Int) (k : Nat) (bs : List Bounds) (x : ℝ) :
    (evalProgram [x] (program a b k bs)).getD 0 0 =
      (k:ℝ)*x + horner ((a:ℝ)/(b:ℝ)) := by
  simp [program, evalProgram, evalStep, horner]

theorem program_bound (a b : Int) (k : Nat) (bs : List Bounds) (seed : Bounds) :
    (programBounds [seed] (program a b k bs)).getD 0 zeroBound =
      bs.getD 23 zeroBound := by
  rfl

theorem program_contains (a b : Int) (k : Nat) (bs : List Bounds)
    (hc : checkProgram FixedConstants.scale [FixedConstants.logTwo]
      (program a b k bs) = true) :
    Contains FixedConstants.scale (bs.getD 23 zeroBound)
      ((k:ℝ)*Real.log 2 + FixedLog.series6 ((a:ℝ)/(b:ℝ))) := by
  have hs := result_sound FixedConstants.scale_pos (program a b k bs)
    (encloses_cons (encloses_nil FixedConstants.scale) FixedConstants.log_two_contains) hc 0
  rw [program_bound, program_value, horner_eq_series] at hs
  exact hs

def errorTicks : Int := 562950

theorem error_transfer {b c : Bounds} {x y : ℝ}
    (hy : Contains FixedConstants.scale b y)
    (he : |x-y| ≤ 1/500000000)
    (hl : c.lo ≤ b.lo-errorTicks) (hh : b.hi+errorTicks ≤ c.hi) :
    Contains FixedConstants.scale c x := by
  have hlr : (c.lo:ℝ) ≤ (b.lo:ℝ)-562950 := by
    exact_mod_cast hl
  have hhr : (b.hi:ℝ)+562950 ≤ (c.hi:ℝ) := by
    exact_mod_cast hh
  have hscale : (0:ℝ) < (FixedConstants.scale:ℝ) := by
    exact_mod_cast FixedConstants.scale_pos
  have helo := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hscale.le
  have hehi := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hscale.le
  have herr : (FixedConstants.scale:ℝ)/500000000 ≤ 562950 := by
    norm_num [FixedConstants.scale]
  rcases hy with ⟨hyl,hyh⟩
  constructor <;> linarith

def primeProgram (p k : Nat) (bs : List Bounds) : List Step :=
  program ((p:Int)-(2:Int)^k) ((p:Int)+(2:Int)^k) k bs

theorem prime_log_contains (p k : Nat) (bs : List Bounds) (c : Bounds)
    (hlo : 2*2^k ≤ 3*p) (hhi : 3*p ≤ 4*2^k)
    (hc : checkProgram FixedConstants.scale [FixedConstants.logTwo]
      (primeProgram p k bs) = true)
    (hl : c.lo ≤ (bs.getD 23 zeroBound).lo-errorTicks)
    (hh : (bs.getD 23 zeroBound).hi+errorTicks ≤ c.hi) :
    Contains FixedConstants.scale c (Real.log (p:ℝ)) := by
  have hloR : (2:ℝ)*2^k ≤ 3*(p:ℝ) := by exact_mod_cast hlo
  have hhiR : 3*(p:ℝ) ≤ 4*2^k := by exact_mod_cast hhi
  have he := FixedLog.reduced_log_error (p := (p:ℝ)) (a := (2:ℝ)^k)
    (by positivity) (by linarith) (by linarith)
  rw [Real.log_pow] at he
  have hs := program_contains ((p:Int)-(2:Int)^k) ((p:Int)+(2:Int)^k) k bs hc
  simp only [Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] at hs
  exact error_transfer hs he hl hh

end F8Direct.FixedLogProgram
