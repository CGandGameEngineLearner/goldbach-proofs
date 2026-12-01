import ScaledEntries
import CappedFormula

open GoldbachEnergy
namespace ScaledGrid

/-- A closed expression whose real value is enclosed by two integer endpoints. -/
structure CertifiedExpression where
  b : Bounds
  expr : MathExpr
  sound : b.Holds (expr.real (fun _ => 0))

def CertifiedExpression.zero : CertifiedExpression :=
  ⟨⟨0,0⟩,.rational 0,by simp [Bounds.Holds,MathExpr.real]⟩

def CertifiedExpression.step {e a : Nat → Entry} (op : Op) (s : Bounds)
    (x y : CertifiedExpression) (look : op.Lookups e a) (ok : op.test e a s x.b y.b=true) :
    CertifiedExpression :=
  ⟨s,(op.code s.lo).expr x.expr y.expr,by
    rw [expr_value]
    exact eval_one op look x.sound y.sound ok⟩

theorem CertifiedExpression.unit_upper (u : CertifiedExpression) (shape : u.expr=unitFormula)
    (bound : u.b.hi ≤ 304*scale) : unitCap 68719476736 ≤ 304 := by
  have hi := u.sound.2
  rw [shape,unitFormula_real] at hi
  apply hi.trans
  unfold val
  rw [div_le_iff₀ (by norm_num [scale] : (0:ℝ)<scale)]
  exact_mod_cast bound

#print axioms CertifiedExpression.unit_upper
end ScaledGrid
