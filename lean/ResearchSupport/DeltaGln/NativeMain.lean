import ResearchSupport.DeltaGln.RatProducts
import ResearchSupport.DeltaGln.DeltaMain
import ResearchSupport.DeltaGln.FrozenAudit

set_option autoImplicit false
noncomputable section
namespace GoldbachGL.Native

theorem supplied : CompletedFamily deltaAngle := Rational.completed

theorem analyticInput : AnalyticInput := input_of_completed deltaAngle_sign supplied

theorem four : TH8009 ∧ TH8007 ∧ TH8008 ∧ Parent := four_tasks analyticInput

theorem frozen : Frozen.refTH8009 ∧ Frozen.refTH8007 ∧ Frozen.refTH8008 ∧ Frozen.refParent :=
  four

end GoldbachGL.Native
