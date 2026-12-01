import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ProfileTape2touching
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileTape2touchingFormula
import ProfileNumbers
import ProfileG1R0N12Batch_L1_0
import ProfileG1R0N12Batch_L1_1
import ProfileG1R0N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check0 := directTest ProfileTape2touching.tape.fetch v0 wv0 etab.fetch atab.fetch 149 49
theorem cap0 : (directNode ProfileTape2touching.tape.fetch v0 wv0 215).b.hi*1000 ≤ 315*scale := by decide +kernel
def check1 := directTest ProfileTape2positive.tape.fetch v1 wv1 etab.fetch atab.fetch 149 49
theorem cap1 : (directNode ProfileTape2positive.tape.fetch v1 wv1 224).b.hi*1000 ≤ 315*scale := by decide +kernel
def check2 := directTest ProfileTape1positive.tape.fetch v2 wv2 etab.fetch atab.fetch 149 49
theorem cap2 : (directNode ProfileTape1positive.tape.fetch v2 wv2 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check3 := directTest ProfileTape1positive.tape.fetch v3 wv3 etab.fetch atab.fetch 149 49
theorem cap3 : (directNode ProfileTape1positive.tape.fetch v3 wv3 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R0N12
