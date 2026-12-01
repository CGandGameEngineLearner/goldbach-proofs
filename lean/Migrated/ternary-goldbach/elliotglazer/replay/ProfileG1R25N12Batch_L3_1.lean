import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L1_0
import ProfileG1R25N12Batch_L1_1
import ProfileG1R25N12Batch_L1_2
import ProfileG1R25N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check29 := directTest ProfileTape1positive.tape.fetch v29 wv29 etab.fetch atab.fetch 160 50
theorem cap29 : (directNode ProfileTape1positive.tape.fetch v29 wv29 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check30 := directTest ProfileTape1positive.tape.fetch v30 wv30 etab.fetch atab.fetch 160 50
theorem cap30 : (directNode ProfileTape1positive.tape.fetch v30 wv30 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check31 := directTest ProfileTape1positive.tape.fetch v31 wv31 etab.fetch atab.fetch 160 50
theorem cap31 : (directNode ProfileTape1positive.tape.fetch v31 wv31 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check32 := directTest ProfileTape1positive.tape.fetch v32 wv32 etab.fetch atab.fetch 160 50
theorem cap32 : (directNode ProfileTape1positive.tape.fetch v32 wv32 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R25N12
