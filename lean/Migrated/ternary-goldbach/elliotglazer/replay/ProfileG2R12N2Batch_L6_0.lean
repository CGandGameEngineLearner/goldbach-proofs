import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG2R12N2Batch_L1_0
import ProfileG2R12N2Batch_L4_0
import ProfileG2R12N2Batch_L5_0
open ScaledGrid
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG2R12N2
open ScaledGrid ExpLookup
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem atanOK (i : Nat) (hi : i < 10) : AtanEntry (atab.fetch i) :=
  atanTest_sound atab.fetch i (aa i (Nat.zero_le _) hi)
#print axioms expOK
#print axioms atanOK
end ProfileG2R12N2
