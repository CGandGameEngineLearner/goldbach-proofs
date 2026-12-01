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
import ProfileG3R23N12Batch_L1_1
import ProfileG3R23N12Batch_L2_0
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check23 := directTest ProfileTape16positive.tape.fetch v23 wv23 etab.fetch atab.fetch 196 52
theorem cap23 : (directNode ProfileTape16positive.tape.fetch v23 wv23 656).b.hi*1000 ≤ 315*scale := by decide +kernel
def check24 := directTest ProfileTape8positive.tape.fetch v24 wv24 etab.fetch atab.fetch 196 52
theorem cap24 : (directNode ProfileTape8positive.tape.fetch v24 wv24 410).b.hi*1000 ≤ 315*scale := by decide +kernel
def check25 := directTest ProfileTape4positive.tape.fetch v25 wv25 etab.fetch atab.fetch 196 52
theorem cap25 : (directNode ProfileTape4positive.tape.fetch v25 wv25 286).b.hi*1000 ≤ 315*scale := by decide +kernel
def check26 := directTest ProfileTape4positive.tape.fetch v26 wv26 etab.fetch atab.fetch 196 52
theorem cap26 : (directNode ProfileTape4positive.tape.fetch v26 wv26 286).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R23N12
