import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG2R12N2Batch_L0_1
import ProfileG2R12N2Batch_L1_0
import ProfileG2R12N2Batch_L2_0
import ProfileG2R12N2Batch_L4_0
open ScaledGrid
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cap13 : (directNode ProfileTape1positive.tape.fetch v13 wv13 184).b.hi*1000 ≤ 315*scale := by decide +kernel
#print axioms checked12
end ProfileG2R12N2
open ScaledGrid ExpLookup
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 34) : ExpEntry (etab.fetch i) :=
  expTest_sound (sampleAt_checked samples bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG2R12N2
