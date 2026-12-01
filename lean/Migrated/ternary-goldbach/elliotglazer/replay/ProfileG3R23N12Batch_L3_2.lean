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
import ProfileG3R23N12Batch_L1_2
import ProfileG3R23N12Batch_L1_3
import ProfileG3R23N12Batch_L2_1
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check31 := directTest ProfileTape1positive.tape.fetch v31 wv31 etab.fetch atab.fetch 196 52
theorem cap31 : (directNode ProfileTape1positive.tape.fetch v31 wv31 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check32 := directTest ProfileTape1positive.tape.fetch v32 wv32 etab.fetch atab.fetch 196 52
theorem cap32 : (directNode ProfileTape1positive.tape.fetch v32 wv32 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check33 := directTest ProfileTape1positive.tape.fetch v33 wv33 etab.fetch atab.fetch 196 52
theorem cap33 : (directNode ProfileTape1positive.tape.fetch v33 wv33 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check34 := directTest ProfileTape1positive.tape.fetch v34 wv34 etab.fetch atab.fetch 196 52
end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG3R23N12
