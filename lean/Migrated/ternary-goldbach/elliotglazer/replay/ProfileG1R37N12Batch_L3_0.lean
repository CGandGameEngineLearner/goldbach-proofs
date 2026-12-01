import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R37N12Batch_L1_0
import ProfileG1R37N12Batch_L1_1
import ProfileG1R37N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check37 := directTest ProfileTape1positive.tape.fetch v37 wv37 etab.fetch atab.fetch 154 50
theorem cap37 : (directNode ProfileTape1positive.tape.fetch v37 wv37 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check38 := directTest ProfileTape1positive.tape.fetch v38 wv38 etab.fetch atab.fetch 154 50
theorem cap38 : (directNode ProfileTape1positive.tape.fetch v38 wv38 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check39 := directTest ProfileTape1positive.tape.fetch v39 wv39 etab.fetch atab.fetch 154 50
theorem cap39 : (directNode ProfileTape1positive.tape.fetch v39 wv39 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check40 := directTest ProfileTape1positive.tape.fetch v40 wv40 etab.fetch atab.fetch 154 50
theorem cap40 : (directNode ProfileTape1positive.tape.fetch v40 wv40 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R37N12
