import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R52N4Batch_L1_0
import ProfileG0R52N4Batch_L1_1
import ProfileG0R52N4Batch_L2_0
open ScaledGrid
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check52 := directTest ProfileTape1positive.tape.fetch v52 wv52 etab.fetch atab.fetch 58 18
theorem cap52 : (directNode ProfileTape1positive.tape.fetch v52 wv52 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check53 := directTest ProfileTape1positive.tape.fetch v53 wv53 etab.fetch atab.fetch 58 18
theorem cap53 : (directNode ProfileTape1positive.tape.fetch v53 wv53 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check54 := directTest ProfileTape1positive.tape.fetch v54 wv54 etab.fetch atab.fetch 58 18
theorem cap54 : (directNode ProfileTape1positive.tape.fetch v54 wv54 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check55 := directTest ProfileTape1positive.tape.fetch v55 wv55 etab.fetch atab.fetch 58 18
end ProfileG0R52N4
open ScaledGrid ExpLookup
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG0R52N4
