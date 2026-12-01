import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R85N12Batch_L1_0
import ProfileG1R85N12Batch_L1_1
import ProfileG1R85N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check85 := directTest ProfileTape1positive.tape.fetch v85 wv85 etab.fetch atab.fetch 154 50
theorem cap85 : (directNode ProfileTape1positive.tape.fetch v85 wv85 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check86 := directTest ProfileTape1positive.tape.fetch v86 wv86 etab.fetch atab.fetch 154 50
theorem cap86 : (directNode ProfileTape1positive.tape.fetch v86 wv86 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check87 := directTest ProfileTape1positive.tape.fetch v87 wv87 etab.fetch atab.fetch 154 50
theorem cap87 : (directNode ProfileTape1positive.tape.fetch v87 wv87 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check88 := directTest ProfileTape1positive.tape.fetch v88 wv88 etab.fetch atab.fetch 154 50
theorem cap88 : (directNode ProfileTape1positive.tape.fetch v88 wv88 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R85N12
