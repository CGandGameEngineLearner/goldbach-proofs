import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R49N12Batch_L1_0
import ProfileG1R49N12Batch_L1_2
import ProfileG1R49N12Batch_L1_3
import ProfileG1R49N12Batch_L2_1
open ScaledGrid
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check57 := directTest ProfileTape1positive.tape.fetch v57 wv57 etab.fetch atab.fetch 160 50
theorem cap57 : (directNode ProfileTape1positive.tape.fetch v57 wv57 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check58 := directTest ProfileTape1positive.tape.fetch v58 wv58 etab.fetch atab.fetch 160 50
theorem cap58 : (directNode ProfileTape1positive.tape.fetch v58 wv58 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check59 := directTest ProfileTape1positive.tape.fetch v59 wv59 etab.fetch atab.fetch 160 50
theorem cap59 : (directNode ProfileTape1positive.tape.fetch v59 wv59 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check60 := directTest ProfileTape1positive.tape.fetch v60 wv60 etab.fetch atab.fetch 160 50
end ProfileG1R49N12
open ScaledGrid ExpLookup
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG1R49N12
