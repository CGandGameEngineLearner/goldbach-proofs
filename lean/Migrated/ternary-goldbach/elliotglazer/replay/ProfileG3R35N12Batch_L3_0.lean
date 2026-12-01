import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG3R35N12Batch_L1_0
import ProfileG3R35N12Batch_L1_1
import ProfileG3R35N12Batch_L2_0
open ScaledGrid
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check35 := directTest ProfileTape1positive.tape.fetch v35 wv35 etab.fetch atab.fetch 154 50
theorem cap35 : (directNode ProfileTape1positive.tape.fetch v35 wv35 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check36 := directTest ProfileTape1positive.tape.fetch v36 wv36 etab.fetch atab.fetch 154 50
theorem cap36 : (directNode ProfileTape1positive.tape.fetch v36 wv36 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check37 := directTest ProfileTape1positive.tape.fetch v37 wv37 etab.fetch atab.fetch 154 50
theorem cap37 : (directNode ProfileTape1positive.tape.fetch v37 wv37 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check38 := directTest ProfileTape1positive.tape.fetch v38 wv38 etab.fetch atab.fetch 154 50
theorem cap38 : (directNode ProfileTape1positive.tape.fetch v38 wv38 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R35N12
