import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L1_0
import ProfileG1R25N12Batch_L1_2
import ProfileG1R25N12Batch_L1_3
import ProfileG1R25N12Batch_L2_1
open ScaledGrid
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check33 := directTest ProfileTape1positive.tape.fetch v33 wv33 etab.fetch atab.fetch 160 50
theorem cap33 : (directNode ProfileTape1positive.tape.fetch v33 wv33 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check34 := directTest ProfileTape1positive.tape.fetch v34 wv34 etab.fetch atab.fetch 160 50
theorem cap34 : (directNode ProfileTape1positive.tape.fetch v34 wv34 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check35 := directTest ProfileTape1positive.tape.fetch v35 wv35 etab.fetch atab.fetch 160 50
theorem cap35 : (directNode ProfileTape1positive.tape.fetch v35 wv35 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check36 := directTest ProfileTape1positive.tape.fetch v36 wv36 etab.fetch atab.fetch 160 50
end ProfileG1R25N12
open ScaledGrid ExpLookup
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG1R25N12
