import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs25

namespace F8Direct.FixedTrigs
open FixedPoint

def cert1201 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1995913676176670,1995913677865534⟩ 4514

theorem trig1201 : Contains FixedConstants.scale ⟨-265809398697206,-265808776269478⟩
    (Real.cos (1000*Real.log (1201:ℝ))) ∧
    Contains FixedConstants.scale ⟨-92595119003436,-92593342036910⟩
      (Real.sin (1000*Real.log (1201:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1995913676176670,1995913677865534⟩ cert1201 = true := by decide
  have h := FixedTrigCertificate.sound cert1201 FixedIntegerLogs.log1201 hc
  exact h

def cert1202 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1996147945270780,1996147948085544⟩ 4515

theorem trig1202 : Contains FixedConstants.scale ⟨-110468043082469,-110465095094063⟩
    (Real.cos (1000*Real.log (1202:ℝ))) ∧
    Contains FixedConstants.scale ⟨-258893043786564,-258891852211769⟩
      (Real.sin (1000*Real.log (1202:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1996147945270780,1996147948085544⟩ cert1202 = true := by decide
  have h := FixedTrigCertificate.sound cert1202 FixedIntegerLogs.log1202 hc
  exact h

end F8Direct.FixedTrigs
