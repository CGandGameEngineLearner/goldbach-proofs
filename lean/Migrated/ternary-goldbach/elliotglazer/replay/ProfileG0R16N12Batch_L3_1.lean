import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L1_0
import ProfileG0R16N12Batch_L1_1
import ProfileG0R16N12Batch_L1_2
import ProfileG0R16N12Batch_L2_0
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check20 := directTest ProfileTape1positive.tape.fetch v20 wv20 etab.fetch atab.fetch 160 50
theorem cap20 : (directNode ProfileTape1positive.tape.fetch v20 wv20 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check21 := directTest ProfileTape1positive.tape.fetch v21 wv21 etab.fetch atab.fetch 160 50
theorem cap21 : (directNode ProfileTape1positive.tape.fetch v21 wv21 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check22 := directTest ProfileTape1positive.tape.fetch v22 wv22 etab.fetch atab.fetch 160 50
theorem cap22 : (directNode ProfileTape1positive.tape.fetch v22 wv22 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check23 := directTest ProfileTape1positive.tape.fetch v23 wv23 etab.fetch atab.fetch 160 50
theorem cap23 : (directNode ProfileTape1positive.tape.fetch v23 wv23 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG0R16N12
