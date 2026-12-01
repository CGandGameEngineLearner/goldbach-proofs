import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L1_0
import ProfileG1R25N12Batch_L1_1
import ProfileG1R25N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check25 := directTest ProfileTape1positive.tape.fetch v25 wv25 etab.fetch atab.fetch 160 50
theorem cap25 : (directNode ProfileTape1positive.tape.fetch v25 wv25 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check26 := directTest ProfileTape1positive.tape.fetch v26 wv26 etab.fetch atab.fetch 160 50
theorem cap26 : (directNode ProfileTape1positive.tape.fetch v26 wv26 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check27 := directTest ProfileTape1positive.tape.fetch v27 wv27 etab.fetch atab.fetch 160 50
theorem cap27 : (directNode ProfileTape1positive.tape.fetch v27 wv27 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check28 := directTest ProfileTape1positive.tape.fetch v28 wv28 etab.fetch atab.fetch 160 50
theorem cap28 : (directNode ProfileTape1positive.tape.fetch v28 wv28 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R25N12
