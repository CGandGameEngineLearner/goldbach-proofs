import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R28N12Batch_L1_0
import ProfileG0R28N12Batch_L1_1
import ProfileG0R28N12Batch_L1_2
import ProfileG0R28N12Batch_L2_0
open ScaledGrid
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check32 := directTest ProfileTape1positive.tape.fetch v32 wv32 etab.fetch atab.fetch 154 50
theorem cap32 : (directNode ProfileTape1positive.tape.fetch v32 wv32 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check33 := directTest ProfileTape1positive.tape.fetch v33 wv33 etab.fetch atab.fetch 154 50
theorem cap33 : (directNode ProfileTape1positive.tape.fetch v33 wv33 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check34 := directTest ProfileTape1positive.tape.fetch v34 wv34 etab.fetch atab.fetch 154 50
theorem cap34 : (directNode ProfileTape1positive.tape.fetch v34 wv34 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check35 := directTest ProfileTape1positive.tape.fetch v35 wv35 etab.fetch atab.fetch 154 50
theorem cap35 : (directNode ProfileTape1positive.tape.fetch v35 wv35 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG0R28N12
