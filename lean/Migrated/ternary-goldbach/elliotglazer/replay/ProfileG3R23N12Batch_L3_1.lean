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
import ProfileG3R23N12Batch_L1_2
import ProfileG3R23N12Batch_L2_0
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check27 := directTest ProfileTape4positive.tape.fetch v27 wv27 etab.fetch atab.fetch 196 52
theorem cap27 : (directNode ProfileTape4positive.tape.fetch v27 wv27 286).b.hi*1000 ≤ 315*scale := by decide +kernel
def check28 := directTest ProfileTape4positive.tape.fetch v28 wv28 etab.fetch atab.fetch 196 52
theorem cap28 : (directNode ProfileTape4positive.tape.fetch v28 wv28 286).b.hi*1000 ≤ 315*scale := by decide +kernel
def check29 := directTest ProfileTape4positive.tape.fetch v29 wv29 etab.fetch atab.fetch 196 52
theorem cap29 : (directNode ProfileTape4positive.tape.fetch v29 wv29 286).b.hi*1000 ≤ 315*scale := by decide +kernel
def check30 := directTest ProfileTape1positive.tape.fetch v30 wv30 etab.fetch atab.fetch 196 52
theorem cap30 : (directNode ProfileTape1positive.tape.fetch v30 wv30 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R23N12
