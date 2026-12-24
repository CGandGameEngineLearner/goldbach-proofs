import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.EnvelopeDataPart0
import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.EnvelopeDataPart16
import Mathlib.Data.Nat.Basic

namespace LonelyRunner

/- Each cell contains two kernel certificates, three matrix bounds, and a density bound. -/
open CellValues
private def envelopeBlocks : Array (Array ℕ) := #[data0, data1, data2, data3, data4, data5, data6, data7, data8, data9, data10, data11, data12, data13, data14, data15, data16, data17, data18, data19, data20, data21, data22, data23, data24, data25, data26, data27, data28, data29, data30, data31]
def envelopeWord (i : ℕ) := ((envelopeBlocks[i/64]?).getD #[])[i % 64]?.getD 0
def envelopeDigit (i k : ℕ) := (envelopeWord i >>> (32*k)) % 2^32

end LonelyRunner
