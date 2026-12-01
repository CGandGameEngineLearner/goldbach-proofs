import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L1_0
import ProfileG0R16N12Batch_L1_1
import ProfileG0R16N12Batch_L2_0
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check16 := directTest ProfileTape1positive.tape.fetch v16 wv16 etab.fetch atab.fetch 160 50
theorem cap16 : (directNode ProfileTape1positive.tape.fetch v16 wv16 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check17 := directTest ProfileTape1positive.tape.fetch v17 wv17 etab.fetch atab.fetch 160 50
theorem cap17 : (directNode ProfileTape1positive.tape.fetch v17 wv17 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check18 := directTest ProfileTape1positive.tape.fetch v18 wv18 etab.fetch atab.fetch 160 50
theorem cap18 : (directNode ProfileTape1positive.tape.fetch v18 wv18 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check19 := directTest ProfileTape1positive.tape.fetch v19 wv19 etab.fetch atab.fetch 160 50
theorem cap19 : (directNode ProfileTape1positive.tape.fetch v19 wv19 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG0R16N12
