import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R61N12Batch_L1_0
import ProfileG1R61N12Batch_L1_1
import ProfileG1R61N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R61N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check61 := directTest ProfileTape1positive.tape.fetch v61 wv61 etab.fetch atab.fetch 154 50
theorem cap61 : (directNode ProfileTape1positive.tape.fetch v61 wv61 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check62 := directTest ProfileTape1positive.tape.fetch v62 wv62 etab.fetch atab.fetch 154 50
theorem cap62 : (directNode ProfileTape1positive.tape.fetch v62 wv62 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check63 := directTest ProfileTape1positive.tape.fetch v63 wv63 etab.fetch atab.fetch 154 50
theorem cap63 : (directNode ProfileTape1positive.tape.fetch v63 wv63 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check64 := directTest ProfileTape1positive.tape.fetch v64 wv64 etab.fetch atab.fetch 154 50
theorem cap64 : (directNode ProfileTape1positive.tape.fetch v64 wv64 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R61N12
