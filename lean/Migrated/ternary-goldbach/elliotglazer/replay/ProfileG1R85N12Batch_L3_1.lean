import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R85N12Batch_L1_0
import ProfileG1R85N12Batch_L1_1
import ProfileG1R85N12Batch_L1_2
import ProfileG1R85N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check89 := directTest ProfileTape1positive.tape.fetch v89 wv89 etab.fetch atab.fetch 154 50
theorem cap89 : (directNode ProfileTape1positive.tape.fetch v89 wv89 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check90 := directTest ProfileTape1positive.tape.fetch v90 wv90 etab.fetch atab.fetch 154 50
theorem cap90 : (directNode ProfileTape1positive.tape.fetch v90 wv90 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check91 := directTest ProfileTape1positive.tape.fetch v91 wv91 etab.fetch atab.fetch 154 50
theorem cap91 : (directNode ProfileTape1positive.tape.fetch v91 wv91 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check92 := directTest ProfileTape1positive.tape.fetch v92 wv92 etab.fetch atab.fetch 154 50
theorem cap92 : (directNode ProfileTape1positive.tape.fetch v92 wv92 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R85N12
