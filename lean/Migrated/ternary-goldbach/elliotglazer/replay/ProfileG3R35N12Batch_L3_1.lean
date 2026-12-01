import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG3R35N12Batch_L1_0
import ProfileG3R35N12Batch_L1_1
import ProfileG3R35N12Batch_L1_2
import ProfileG3R35N12Batch_L2_0
open ScaledGrid
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check39 := directTest ProfileTape1positive.tape.fetch v39 wv39 etab.fetch atab.fetch 154 50
theorem cap39 : (directNode ProfileTape1positive.tape.fetch v39 wv39 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check40 := directTest ProfileTape1positive.tape.fetch v40 wv40 etab.fetch atab.fetch 154 50
theorem cap40 : (directNode ProfileTape1positive.tape.fetch v40 wv40 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check41 := directTest ProfileTape1positive.tape.fetch v41 wv41 etab.fetch atab.fetch 154 50
theorem cap41 : (directNode ProfileTape1positive.tape.fetch v41 wv41 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check42 := directTest ProfileTape1positive.tape.fetch v42 wv42 etab.fetch atab.fetch 154 50
theorem cap42 : (directNode ProfileTape1positive.tape.fetch v42 wv42 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R35N12
