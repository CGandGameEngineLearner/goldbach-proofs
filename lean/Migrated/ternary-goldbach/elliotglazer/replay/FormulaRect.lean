import FormulaProfile
import RectReduction

open Real TernaryGoldbach.Explicit
namespace GoldbachEnergy.MathExpr

def verticalExpr (q V R gap : MathExpr) :=
  let D := log' (divide (times (times (C 512) (power q 9)) (plus q (C 1))) (C (355/1000)))
  let coef := times (plus (divide (C 2) (log' (C 2))) (C (48/10)))
    (plus (times (C 2) (plus D (C 37))) (C (26/10)))
  divide (times (times coef (sqrt' (times (C 2) pi))) (plus (C 1) (divide (sqrt' V) R))) (times pi gap)

def trivialExpr (q a b U V θ : MathExpr) :=
  let mag := maximum (abs' (minus a (log' V))) (abs' (minus b (log' U)))
  times (divide (jExpr q (C 0)) (log' (C 5))) (sqrt' (plus (power mag 2) (power θ 2)))

def scaleExpr (b q E R G U T V : MathExpr) :=
  let sq := sqrt' q
  let first := times (divide (times b sq) R) G
  let correction := times (times (plus (C 1) sq) (divide (log' q) (log' (C 2)))) (plus (C 1) b)
  plus first (times (divide b E) (plus (times sq (plus (plus (plus U (C 7)) T) V)) correction))

def rectExpr (m : ℕ) (a b c q₀ q h W l r : MathExpr) (lz rz : Bool) :=
  let U := sizeExpr l
  let V := sizeExpr r
  let R := exp' (divide a (C 2))
  let t := trivialExpr q a b U V (angleExpr r)
  let v := verticalExpr q V R (slowExpr rz r)
  plus (minimum c (divide (times b (sqrt' (divide (C 2) q₀))) U))
    (scaleExpr b q (exp' a) R (profileExpr m q h W l r lz rz)
      (profileExpr 32 q (C (4/32)) (C 7) (C 0) (C 0) true true) t v)

theorem verticalExpr_real (v : ℕ → ℝ) (q V R gap : MathExpr) (Q : ℕ) (hq : q.real v=Q) :
    (verticalExpr q V R gap).real v = verticalBox (DN Q) (V.real v) (R.real v) (gap.real v) := by
  simp [verticalExpr,verticalBox,DN,leftCoeff,divide,plus,times,sqrt',log',C,real,OpCode.value,
    real_power,hq,div_eq_mul_inv]
  <;> norm_num

theorem trivialExpr_real (v : ℕ → ℝ) (q a b U V θ : MathExpr) (Q : ℕ) (hq : q.real v=Q) :
    (trivialExpr q a b U V θ).real v = trivialBox Q (a.real v) (b.real v) (U.real v) (V.real v) (θ.real v) := by
  have hj := jExpr_real v q (C 0) Q hq (by simp [C,real])
  simp [trivialExpr,trivialBox,logNormBox,abs',maximum,minus,divide,plus,times,sqrt',log',C,real,
    OpCode.value,real_power,div_eq_mul_inv,abs_eq_max_neg,sub_eq_add_neg] at *
  exact Or.inl (Or.inl hj)

theorem scaleExpr_real (v : ℕ → ℝ) (b q E R G U T V : MathExpr) (Q : ℕ) (hq : q.real v=Q) :
    (scaleExpr b q E R G U T V).real v =
      rectScale (b.real v) Q (E.real v) (R.real v) (G.real v) (U.real v) (T.real v) (V.real v) := by
  simp [scaleExpr,rectScale,divide,plus,times,sqrt',log',C,real,OpCode.value,hq,div_eq_mul_inv]

theorem rectExpr_real (v : ℕ → ℝ) (m Q : ℕ) (a b c q₀ q h W l r : MathExpr) (lz rz : Bool)
    (hq : q.real v=Q) (hl : 0 ≤ l.real v) (hr : 0 ≤ r.real v)
    (hh : 0 ≤ h.real v) (hw : 0 ≤ W.real v)
    (hzl : lz=true ↔ l.real v=0) (hzr : rz=true ↔ r.real v=0) :
    (rectExpr m a b c q₀ q h W l r lz rz).real v =
      rectAmount (a.real v) (b.real v) (c.real v) (q₀.real v) Q m (h.real v) (W.real v) (l.real v) (r.real v) := by
  have hu := profileExpr_real v 32 Q q (C (4/32)) (C 7) (C 0) (C 0) true true hq
    (by norm_num [C,real]) (by norm_num [C,real]) (by norm_num [C,real]) (by norm_num [C,real])
    (by norm_num [C,real]) (by norm_num [C,real])
  simp only [rectExpr,rectAmount,plus,minimum,times,divide,exp',sqrt',real,OpCode.value,
    scaleExpr_real v _ q _ _ _ _ _ _ Q hq,profileExpr_real v m Q q h W l r lz rz hq hl hr hh hw hzl hzr,
    trivialExpr_real v q _ _ _ _ _ Q hq,verticalExpr_real v q _ _ _ Q hq,hu,size_real,angle_real,
    slow_real v r rz hzr]
  norm_num [C,real,div_eq_mul_inv] at hu ⊢

#print axioms rectExpr_real
end GoldbachEnergy.MathExpr
