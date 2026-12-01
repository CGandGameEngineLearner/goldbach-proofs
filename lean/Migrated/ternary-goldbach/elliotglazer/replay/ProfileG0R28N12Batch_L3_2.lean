import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R28N12Batch_L1_0
import ProfileG0R28N12Batch_L1_2
import ProfileG0R28N12Batch_L1_3
import ProfileG0R28N12Batch_L2_1
open ScaledGrid
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check36 := directTest ProfileTape1positive.tape.fetch v36 wv36 etab.fetch atab.fetch 154 50
theorem cap36 : (directNode ProfileTape1positive.tape.fetch v36 wv36 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check37 := directTest ProfileTape1positive.tape.fetch v37 wv37 etab.fetch atab.fetch 154 50
theorem cap37 : (directNode ProfileTape1positive.tape.fetch v37 wv37 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check38 := directTest ProfileTape1positive.tape.fetch v38 wv38 etab.fetch atab.fetch 154 50
theorem cap38 : (directNode ProfileTape1positive.tape.fetch v38 wv38 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check39 := directTest ProfileTape1positive.tape.fetch v39 wv39 etab.fetch atab.fetch 154 50
end ProfileG0R28N12
open ScaledGrid ExpLookup
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG0R28N12
