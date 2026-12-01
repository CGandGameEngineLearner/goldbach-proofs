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
import ProfileG1R13N12Batch_L1_2
import ProfileG1R13N12Batch_L1_3
import ProfileG1R13N12Batch_L2_1
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check21 := directTest ProfileTape2positive.tape.fetch v21 wv21 etab.fetch atab.fetch 166 50
theorem cap21 : (directNode ProfileTape2positive.tape.fetch v21 wv21 224).b.hi*1000 ≤ 315*scale := by decide +kernel
def check22 := directTest ProfileTape1positive.tape.fetch v22 wv22 etab.fetch atab.fetch 166 50
theorem cap22 : (directNode ProfileTape1positive.tape.fetch v22 wv22 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check23 := directTest ProfileTape1positive.tape.fetch v23 wv23 etab.fetch atab.fetch 166 50
theorem cap23 : (directNode ProfileTape1positive.tape.fetch v23 wv23 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check24 := directTest ProfileTape1positive.tape.fetch v24 wv24 etab.fetch atab.fetch 166 50
end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG1R13N12
