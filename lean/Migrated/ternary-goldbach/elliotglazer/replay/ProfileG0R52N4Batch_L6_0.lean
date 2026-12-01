import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R52N4Batch_L1_0
import ProfileG0R52N4Batch_L1_1
import ProfileG0R52N4Batch_L2_0
import ProfileG0R52N4Batch_L4_2
import ProfileG0R52N4Batch_L5_0
open ScaledGrid
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cap55 : (directNode ProfileTape1positive.tape.fetch v55 wv55 184).b.hi*1000 ≤ 315*scale := by decide +kernel
#print axioms checked52
end ProfileG0R52N4
open ScaledGrid ExpLookup
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem atanOK (i : Nat) (hi : i < 18) : AtanEntry (atab.fetch i) :=
  atanTest_sound atab.fetch i (aa i (Nat.zero_le _) hi)
#print axioms expOK
#print axioms atanOK
end ProfileG0R52N4
