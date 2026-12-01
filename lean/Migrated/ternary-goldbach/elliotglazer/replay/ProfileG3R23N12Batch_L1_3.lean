import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape1positive
import ProfileTape4positive
import ProfileTape8positive
import ScaledEntries
import DirectSound
import ProfileTape16positiveFormula
import ProfileTape1positiveFormula
import ProfileTape4positiveFormula
import ProfileTape8positiveFormula
import ProfileNumbers
import ProfileG3R23N12Batch_L0_6
import ProfileG3R23N12Batch_L0_7
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v34 (i : Nat) := args34.getD i 0
def w34 : Table Entry := (.branch 96 (.leaf w34P0) (.leaf w34P96))
end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem samples0Ok : samples0.all Sample.check=true := by decide +kernel
theorem samples32Ok : samples32.all Sample.check=true := by decide +kernel
theorem samples64Ok : samples64.all Sample.check=true := by decide +kernel
theorem samples96Ok : samples96.all Sample.check=true := by decide +kernel
theorem samples128Ok : samples128.all Sample.check=true := by decide +kernel
theorem samples160Ok : samples160.all Sample.check=true := by decide +kernel
end ProfileG3R23N12
