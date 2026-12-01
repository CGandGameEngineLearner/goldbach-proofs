import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L1_0
import ProfileG0R16N12Batch_L1_2
import ProfileG0R16N12Batch_L1_3
import ProfileG0R16N12Batch_L2_1
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check24 := directTest ProfileTape1positive.tape.fetch v24 wv24 etab.fetch atab.fetch 160 50
theorem cap24 : (directNode ProfileTape1positive.tape.fetch v24 wv24 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check25 := directTest ProfileTape1positive.tape.fetch v25 wv25 etab.fetch atab.fetch 160 50
theorem cap25 : (directNode ProfileTape1positive.tape.fetch v25 wv25 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check26 := directTest ProfileTape1positive.tape.fetch v26 wv26 etab.fetch atab.fetch 160 50
theorem cap26 : (directNode ProfileTape1positive.tape.fetch v26 wv26 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check27 := directTest ProfileTape1positive.tape.fetch v27 wv27 etab.fetch atab.fetch 160 50
end ProfileG0R16N12
open ScaledGrid ExpLookup
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG0R16N12
