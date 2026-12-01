import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R37N12Batch_L1_0
import ProfileG1R37N12Batch_L1_2
import ProfileG1R37N12Batch_L1_3
import ProfileG1R37N12Batch_L2_1
open ScaledGrid
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check45 := directTest ProfileTape1positive.tape.fetch v45 wv45 etab.fetch atab.fetch 154 50
theorem cap45 : (directNode ProfileTape1positive.tape.fetch v45 wv45 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check46 := directTest ProfileTape1positive.tape.fetch v46 wv46 etab.fetch atab.fetch 154 50
theorem cap46 : (directNode ProfileTape1positive.tape.fetch v46 wv46 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check47 := directTest ProfileTape1positive.tape.fetch v47 wv47 etab.fetch atab.fetch 154 50
theorem cap47 : (directNode ProfileTape1positive.tape.fetch v47 wv47 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check48 := directTest ProfileTape1positive.tape.fetch v48 wv48 etab.fetch atab.fetch 154 50
end ProfileG1R37N12
open ScaledGrid ExpLookup
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e0 : Checked echeck 0 48 := segment_sound (size:=48) (by decide +kernel)
end ProfileG1R37N12
