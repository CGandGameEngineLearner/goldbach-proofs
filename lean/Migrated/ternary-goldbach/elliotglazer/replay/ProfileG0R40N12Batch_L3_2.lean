import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R40N12Batch_L1_0
import ProfileG0R40N12Batch_L1_2
import ProfileG0R40N12Batch_L1_3
import ProfileG0R40N12Batch_L2_1
open ScaledGrid
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check48 := directTest ProfileTape1positive.tape.fetch v48 wv48 etab.fetch atab.fetch 160 50
theorem cap48 : (directNode ProfileTape1positive.tape.fetch v48 wv48 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check49 := directTest ProfileTape1positive.tape.fetch v49 wv49 etab.fetch atab.fetch 160 50
theorem cap49 : (directNode ProfileTape1positive.tape.fetch v49 wv49 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check50 := directTest ProfileTape1positive.tape.fetch v50 wv50 etab.fetch atab.fetch 160 50
theorem cap50 : (directNode ProfileTape1positive.tape.fetch v50 wv50 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check51 := directTest ProfileTape1positive.tape.fetch v51 wv51 etab.fetch atab.fetch 160 50
end ProfileG0R40N12
open ScaledGrid ExpLookup
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG0R40N12
