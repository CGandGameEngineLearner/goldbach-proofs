import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R97N5Batch_L1_0
import ProfileG1R97N5Batch_L1_1
import ProfileG1R97N5Batch_L2_0
open ScaledGrid
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check97 := directTest ProfileTape1positive.tape.fetch v97 wv97 etab.fetch atab.fetch 70 22
theorem cap97 : (directNode ProfileTape1positive.tape.fetch v97 wv97 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check98 := directTest ProfileTape1positive.tape.fetch v98 wv98 etab.fetch atab.fetch 70 22
theorem cap98 : (directNode ProfileTape1positive.tape.fetch v98 wv98 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check99 := directTest ProfileTape1positive.tape.fetch v99 wv99 etab.fetch atab.fetch 70 22
theorem cap99 : (directNode ProfileTape1positive.tape.fetch v99 wv99 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check100 := directTest ProfileTape1positive.tape.fetch v100 wv100 etab.fetch atab.fetch 70 22
theorem cap100 : (directNode ProfileTape1positive.tape.fetch v100 wv100 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R97N5
