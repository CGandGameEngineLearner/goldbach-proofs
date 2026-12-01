import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R37N12Batch_L1_0
import ProfileG1R37N12Batch_L1_1
import ProfileG1R37N12Batch_L1_2
import ProfileG1R37N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check41 := directTest ProfileTape1positive.tape.fetch v41 wv41 etab.fetch atab.fetch 154 50
theorem cap41 : (directNode ProfileTape1positive.tape.fetch v41 wv41 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check42 := directTest ProfileTape1positive.tape.fetch v42 wv42 etab.fetch atab.fetch 154 50
theorem cap42 : (directNode ProfileTape1positive.tape.fetch v42 wv42 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check43 := directTest ProfileTape1positive.tape.fetch v43 wv43 etab.fetch atab.fetch 154 50
theorem cap43 : (directNode ProfileTape1positive.tape.fetch v43 wv43 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check44 := directTest ProfileTape1positive.tape.fetch v44 wv44 etab.fetch atab.fetch 154 50
theorem cap44 : (directNode ProfileTape1positive.tape.fetch v44 wv44 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R37N12
