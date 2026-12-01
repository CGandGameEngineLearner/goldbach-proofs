import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R73N12Batch_L1_0
import ProfileG1R73N12Batch_L1_1
import ProfileG1R73N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check73 := directTest ProfileTape1positive.tape.fetch v73 wv73 etab.fetch atab.fetch 154 50
theorem cap73 : (directNode ProfileTape1positive.tape.fetch v73 wv73 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check74 := directTest ProfileTape1positive.tape.fetch v74 wv74 etab.fetch atab.fetch 154 50
theorem cap74 : (directNode ProfileTape1positive.tape.fetch v74 wv74 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check75 := directTest ProfileTape1positive.tape.fetch v75 wv75 etab.fetch atab.fetch 154 50
theorem cap75 : (directNode ProfileTape1positive.tape.fetch v75 wv75 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check76 := directTest ProfileTape1positive.tape.fetch v76 wv76 etab.fetch atab.fetch 154 50
theorem cap76 : (directNode ProfileTape1positive.tape.fetch v76 wv76 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R73N12
