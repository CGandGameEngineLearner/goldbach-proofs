import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG2R12N2Batch_L1_0
import ProfileG2R12N2Batch_L2_0
open ScaledGrid
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check12 := directTest ProfileTape1positive.tape.fetch v12 wv12 etab.fetch atab.fetch 34 10
theorem cap12 : (directNode ProfileTape1positive.tape.fetch v12 wv12 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check13 := directTest ProfileTape1positive.tape.fetch v13 wv13 etab.fetch atab.fetch 34 10
end ProfileG2R12N2
open ScaledGrid ExpLookup
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 34 := segment_sound (size:=34) (by decide +kernel)
theorem a0 : Checked acheck 0 10 := segment_sound (size:=10) (by decide +kernel)
end ProfileG2R12N2
