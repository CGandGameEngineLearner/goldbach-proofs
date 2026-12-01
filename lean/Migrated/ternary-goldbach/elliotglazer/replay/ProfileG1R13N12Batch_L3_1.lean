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
import ProfileG1R13N12Batch_L1_2
import ProfileG1R13N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check17 := directTest ProfileTape1positive.tape.fetch v17 wv17 etab.fetch atab.fetch 166 50
theorem cap17 : (directNode ProfileTape1positive.tape.fetch v17 wv17 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check18 := directTest ProfileTape1positive.tape.fetch v18 wv18 etab.fetch atab.fetch 166 50
theorem cap18 : (directNode ProfileTape1positive.tape.fetch v18 wv18 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check19 := directTest ProfileTape1positive.tape.fetch v19 wv19 etab.fetch atab.fetch 166 50
theorem cap19 : (directNode ProfileTape1positive.tape.fetch v19 wv19 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check20 := directTest ProfileTape2positive.tape.fetch v20 wv20 etab.fetch atab.fetch 166 50
theorem cap20 : (directNode ProfileTape2positive.tape.fetch v20 wv20 224).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R13N12
