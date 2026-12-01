import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R85N12Batch_L1_0
import ProfileG1R85N12Batch_L1_2
import ProfileG1R85N12Batch_L1_3
import ProfileG1R85N12Batch_L2_1
open ScaledGrid
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check93 := directTest ProfileTape1positive.tape.fetch v93 wv93 etab.fetch atab.fetch 154 50
theorem cap93 : (directNode ProfileTape1positive.tape.fetch v93 wv93 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check94 := directTest ProfileTape1positive.tape.fetch v94 wv94 etab.fetch atab.fetch 154 50
theorem cap94 : (directNode ProfileTape1positive.tape.fetch v94 wv94 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check95 := directTest ProfileTape1positive.tape.fetch v95 wv95 etab.fetch atab.fetch 154 50
theorem cap95 : (directNode ProfileTape1positive.tape.fetch v95 wv95 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check96 := directTest ProfileTape1positive.tape.fetch v96 wv96 etab.fetch atab.fetch 154 50
end ProfileG1R85N12
open ScaledGrid ExpLookup
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG1R85N12
