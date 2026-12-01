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

def check101 := directTest ProfileTape1positive.tape.fetch v101 wv101 etab.fetch atab.fetch 70 22
end ProfileG1R97N5
open ScaledGrid ExpLookup
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem e48 : Checked echeck 48 70 := segment_sound (size:=22) (by decide +kernel)
theorem a0 : Checked acheck 0 22 := segment_sound (size:=22) (by decide +kernel)
end ProfileG1R97N5
