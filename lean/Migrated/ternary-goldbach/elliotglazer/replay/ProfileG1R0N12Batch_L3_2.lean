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
import ProfileG1R0N12Batch_L1_2
import ProfileG1R0N12Batch_L1_3
import ProfileG1R0N12Batch_L2_1
open ScaledGrid
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check8 := directTest ProfileTape1positive.tape.fetch v8 wv8 etab.fetch atab.fetch 149 49
theorem cap8 : (directNode ProfileTape1positive.tape.fetch v8 wv8 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check9 := directTest ProfileTape1positive.tape.fetch v9 wv9 etab.fetch atab.fetch 149 49
theorem cap9 : (directNode ProfileTape1positive.tape.fetch v9 wv9 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check10 := directTest ProfileTape1positive.tape.fetch v10 wv10 etab.fetch atab.fetch 149 49
theorem cap10 : (directNode ProfileTape1positive.tape.fetch v10 wv10 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check11 := directTest ProfileTape1positive.tape.fetch v11 wv11 etab.fetch atab.fetch 149 49
end ProfileG1R0N12
open ScaledGrid ExpLookup
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG1R0N12
