import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R49N12Batch_L1_0
import ProfileG1R49N12Batch_L1_1
import ProfileG1R49N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check49 := directTest ProfileTape1positive.tape.fetch v49 wv49 etab.fetch atab.fetch 160 50
theorem cap49 : (directNode ProfileTape1positive.tape.fetch v49 wv49 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check50 := directTest ProfileTape1positive.tape.fetch v50 wv50 etab.fetch atab.fetch 160 50
theorem cap50 : (directNode ProfileTape1positive.tape.fetch v50 wv50 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check51 := directTest ProfileTape1positive.tape.fetch v51 wv51 etab.fetch atab.fetch 160 50
theorem cap51 : (directNode ProfileTape1positive.tape.fetch v51 wv51 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check52 := directTest ProfileTape1positive.tape.fetch v52 wv52 etab.fetch atab.fetch 160 50
theorem cap52 : (directNode ProfileTape1positive.tape.fetch v52 wv52 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R49N12
