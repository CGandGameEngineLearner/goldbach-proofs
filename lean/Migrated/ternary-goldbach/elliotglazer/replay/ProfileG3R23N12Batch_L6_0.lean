import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape1positive
import ProfileTape4positive
import ProfileTape8positive
import ScaledEntries
import DirectSound
import ProfileTape16positiveFormula
import ProfileTape1positiveFormula
import ProfileTape4positiveFormula
import ProfileTape8positiveFormula
import ProfileNumbers
import ProfileG3R23N12Batch_L1_0
import ProfileG3R23N12Batch_L1_3
import ProfileG3R23N12Batch_L2_1
import ProfileG3R23N12Batch_L4_7
import ProfileG3R23N12Batch_L5_0
import ProfileG3R23N12Batch_L5_1
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cap34 : (directNode ProfileTape1positive.tape.fetch v34 wv34 184).b.hi*1000 ≤ 315*scale := by decide +kernel
#print axioms checked23
end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem atanOK (i : Nat) (hi : i < 52) : AtanEntry (atab.fetch i) :=
  atanTest_sound atab.fetch i (aa i (Nat.zero_le _) hi)
#print axioms expOK
#print axioms atanOK
end ProfileG3R23N12
