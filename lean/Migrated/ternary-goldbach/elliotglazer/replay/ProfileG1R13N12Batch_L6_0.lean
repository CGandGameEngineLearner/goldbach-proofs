import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L1_0
import ProfileG1R13N12Batch_L1_3
import ProfileG1R13N12Batch_L2_1
import ProfileG1R13N12Batch_L4_6
import ProfileG1R13N12Batch_L5_0
import ProfileG1R13N12Batch_L5_1
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cap24 : (directNode ProfileTape1positive.tape.fetch v24 wv24 184).b.hi*1000 ≤ 315*scale := by decide +kernel
#print axioms checked13
end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem atanOK (i : Nat) (hi : i < 50) : AtanEntry (atab.fetch i) :=
  atanTest_sound atab.fetch i (aa i (Nat.zero_le _) hi)
#print axioms expOK
#print axioms atanOK
end ProfileG1R13N12
