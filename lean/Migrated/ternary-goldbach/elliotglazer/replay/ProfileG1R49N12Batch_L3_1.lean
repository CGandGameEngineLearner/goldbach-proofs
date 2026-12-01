import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R49N12Batch_L1_0
import ProfileG1R49N12Batch_L1_1
import ProfileG1R49N12Batch_L1_2
import ProfileG1R49N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check53 := directTest ProfileTape1positive.tape.fetch v53 wv53 etab.fetch atab.fetch 160 50
theorem cap53 : (directNode ProfileTape1positive.tape.fetch v53 wv53 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check54 := directTest ProfileTape1positive.tape.fetch v54 wv54 etab.fetch atab.fetch 160 50
theorem cap54 : (directNode ProfileTape1positive.tape.fetch v54 wv54 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check55 := directTest ProfileTape1positive.tape.fetch v55 wv55 etab.fetch atab.fetch 160 50
theorem cap55 : (directNode ProfileTape1positive.tape.fetch v55 wv55 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check56 := directTest ProfileTape1positive.tape.fetch v56 wv56 etab.fetch atab.fetch 160 50
theorem cap56 : (directNode ProfileTape1positive.tape.fetch v56 wv56 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R49N12
