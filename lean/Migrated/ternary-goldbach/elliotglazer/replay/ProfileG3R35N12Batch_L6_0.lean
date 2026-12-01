import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG3R35N12Batch_L1_0
import ProfileG3R35N12Batch_L1_3
import ProfileG3R35N12Batch_L2_1
import ProfileG3R35N12Batch_L4_6
import ProfileG3R35N12Batch_L5_0
import ProfileG3R35N12Batch_L5_1
open ScaledGrid
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem cap46 : (directNode ProfileTape1positive.tape.fetch v46 wv46 184).b.hi*1000 ≤ 315*scale := by decide +kernel
#print axioms checked35
end ProfileG3R35N12
open ScaledGrid ExpLookup
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem atanOK (i : Nat) (hi : i < 50) : AtanEntry (atab.fetch i) :=
  atanTest_sound atab.fetch i (aa i (Nat.zero_le _) hi)
#print axioms expOK
#print axioms atanOK
end ProfileG3R35N12
