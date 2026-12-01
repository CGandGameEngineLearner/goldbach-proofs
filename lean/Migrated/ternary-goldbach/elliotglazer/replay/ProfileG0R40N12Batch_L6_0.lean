import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R40N12Batch_L1_0
import ProfileG0R40N12Batch_L1_3
import ProfileG0R40N12Batch_L2_1
import ProfileG0R40N12Batch_L4_6
import ProfileG0R40N12Batch_L5_0
import ProfileG0R40N12Batch_L5_1
open ScaledGrid
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cap51 : (directNode ProfileTape1positive.tape.fetch v51 wv51 184).b.hi*1000 ≤ 315*scale := by decide +kernel
#print axioms checked40
end ProfileG0R40N12
open ScaledGrid ExpLookup
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem atanOK (i : Nat) (hi : i < 50) : AtanEntry (atab.fetch i) :=
  atanTest_sound atab.fetch i (aa i (Nat.zero_le _) hi)
#print axioms expOK
#print axioms atanOK
end ProfileG0R40N12
