import RectTemplate
import UnitProfile

open Real
namespace GoldbachEnergy
open MathExpr

def capFormula (m : Nat) (lz rz : Bool) : MathExpr :=
  let a := MathExpr.varRef 0
  let b := MathExpr.varRef 1
  let c := MathExpr.varRef 2
  let q₀ := MathExpr.varRef 3
  let q := MathExpr.varRef 4
  let h := MathExpr.varRef 5
  let W := MathExpr.varRef 6
  let l := MathExpr.varRef 7
  let r := MathExpr.varRef 8
  let U := sizeExpr l
  let V := sizeExpr r
  let R := exp' (divide a (C 2))
  let t := trivialExpr q a b U V (angleExpr r)
  let z := verticalExpr q V R (slowExpr rz r)
  plus (minimum c (divide (times b (sqrt' (divide (C 2) q₀))) U))
    (scaleExpr b q (exp' a) R (profileExpr m q h W l r lz rz) (C 304) t z)

def unitFormula := profileExpr 32 (C 68719476736) (C (4/32)) (C 7) (C 0) (C 0) true true

theorem unitFormula_real (v : Nat → ℝ) : unitFormula.real v = unitCap 68719476736 := by
  have h := profileExpr_real v 32 68719476736 (C 68719476736) (C (4/32)) (C 7) (C 0) (C 0) true true
    (by norm_num [C,real]) (by norm_num [C,real]) (by norm_num [C,real]) (by norm_num [C,real])
    (by norm_num [C,real]) (by norm_num [C,real]) (by norm_num [C,real])
  simpa [unitFormula,unitCap,C,real] using h

theorem capFormula_real (v : Nat → ℝ) (m Q : Nat) (lz rz : Bool) (hq : v 4=Q)
    (hl : 0 ≤ v 7) (hr : 0 ≤ v 8) (hh : 0 ≤ v 5) (hw : 0 ≤ v 6)
    (hzl : lz=true ↔ v 7=0) (hzr : rz=true ↔ v 8=0) :
    (capFormula m lz rz).real v =
      rectAmountWithUnit 304 (v 0) (v 1) (v 2) (v 3) Q m (v 5) (v 6) (v 7) (v 8) := by
  have hq' : (MathExpr.varRef 4).real v = Q := hq
  have hp := profileExpr_real v m Q (.varRef 4) (.varRef 5) (.varRef 6) (.varRef 7) (.varRef 8)
    lz rz hq' hl hr hh hw hzl hzr
  simp only [capFormula,rectAmountWithUnit,plus,minimum,times,divide,exp',sqrt',real,OpCode.value,
    scaleExpr_real v _ (.varRef 4) _ _ _ _ _ _ Q hq',hp,trivialExpr_real v (.varRef 4) _ _ _ _ _ Q hq',
    verticalExpr_real v (.varRef 4) _ _ _ Q hq',size_real,angle_real,slow_real v (.varRef 8) rz hzr]
  <;> norm_num [C,real,div_eq_mul_inv]

#print axioms unitFormula_real
#print axioms capFormula_real
end GoldbachEnergy
