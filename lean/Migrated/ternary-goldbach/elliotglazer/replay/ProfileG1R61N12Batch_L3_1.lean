import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R61N12Batch_L1_0
import ProfileG1R61N12Batch_L1_1
import ProfileG1R61N12Batch_L1_2
import ProfileG1R61N12Batch_L2_0
open ScaledGrid
namespace ProfileG1R61N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check65 := directTest ProfileTape1positive.tape.fetch v65 wv65 etab.fetch atab.fetch 154 50
theorem cap65 : (directNode ProfileTape1positive.tape.fetch v65 wv65 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check66 := directTest ProfileTape1positive.tape.fetch v66 wv66 etab.fetch atab.fetch 154 50
theorem cap66 : (directNode ProfileTape1positive.tape.fetch v66 wv66 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check67 := directTest ProfileTape1positive.tape.fetch v67 wv67 etab.fetch atab.fetch 154 50
theorem cap67 : (directNode ProfileTape1positive.tape.fetch v67 wv67 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check68 := directTest ProfileTape1positive.tape.fetch v68 wv68 etab.fetch atab.fetch 154 50
theorem cap68 : (directNode ProfileTape1positive.tape.fetch v68 wv68 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R61N12
