import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R4N12Batch_L1_0
import ProfileG0R4N12Batch_L1_2
import ProfileG0R4N12Batch_L1_3
import ProfileG0R4N12Batch_L2_1
open ScaledGrid
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check12 := directTest ProfileTape1positive.tape.fetch v12 wv12 etab.fetch atab.fetch 160 50
theorem cap12 : (directNode ProfileTape1positive.tape.fetch v12 wv12 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check13 := directTest ProfileTape1positive.tape.fetch v13 wv13 etab.fetch atab.fetch 160 50
theorem cap13 : (directNode ProfileTape1positive.tape.fetch v13 wv13 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check14 := directTest ProfileTape1positive.tape.fetch v14 wv14 etab.fetch atab.fetch 160 50
theorem cap14 : (directNode ProfileTape1positive.tape.fetch v14 wv14 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check15 := directTest ProfileTape1positive.tape.fetch v15 wv15 etab.fetch atab.fetch 160 50
end ProfileG0R4N12
open ScaledGrid ExpLookup
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG0R4N12
