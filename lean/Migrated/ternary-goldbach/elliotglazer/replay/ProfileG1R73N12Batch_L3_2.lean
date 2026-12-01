import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R73N12Batch_L1_0
import ProfileG1R73N12Batch_L1_2
import ProfileG1R73N12Batch_L1_3
import ProfileG1R73N12Batch_L2_1
open ScaledGrid
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check81 := directTest ProfileTape1positive.tape.fetch v81 wv81 etab.fetch atab.fetch 154 50
theorem cap81 : (directNode ProfileTape1positive.tape.fetch v81 wv81 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check82 := directTest ProfileTape1positive.tape.fetch v82 wv82 etab.fetch atab.fetch 154 50
theorem cap82 : (directNode ProfileTape1positive.tape.fetch v82 wv82 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check83 := directTest ProfileTape1positive.tape.fetch v83 wv83 etab.fetch atab.fetch 154 50
theorem cap83 : (directNode ProfileTape1positive.tape.fetch v83 wv83 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check84 := directTest ProfileTape1positive.tape.fetch v84 wv84 etab.fetch atab.fetch 154 50
end ProfileG1R73N12
open ScaledGrid ExpLookup
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG1R73N12
