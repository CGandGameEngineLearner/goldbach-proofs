import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L1_0
import ProfileG1R13N12Batch_L1_1
import ProfileG1R13N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check13 := directTest ProfileTape1positive.tape.fetch v13 wv13 etab.fetch atab.fetch 166 50
theorem cap13 : (directNode ProfileTape1positive.tape.fetch v13 wv13 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check14 := directTest ProfileTape1positive.tape.fetch v14 wv14 etab.fetch atab.fetch 166 50
theorem cap14 : (directNode ProfileTape1positive.tape.fetch v14 wv14 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check15 := directTest ProfileTape1positive.tape.fetch v15 wv15 etab.fetch atab.fetch 166 50
theorem cap15 : (directNode ProfileTape1positive.tape.fetch v15 wv15 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check16 := directTest ProfileTape1positive.tape.fetch v16 wv16 etab.fetch atab.fetch 166 50
theorem cap16 : (directNode ProfileTape1positive.tape.fetch v16 wv16 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R13N12
