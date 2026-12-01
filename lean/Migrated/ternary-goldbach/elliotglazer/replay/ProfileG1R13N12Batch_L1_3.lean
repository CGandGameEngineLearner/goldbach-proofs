import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L0_4
import ProfileG1R13N12Batch_L0_5
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v24 (i : Nat) := args24.getD i 0
def w24 : Table Entry := (.branch 96 (.leaf w24P0) (.leaf w24P96))
end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem samples0Ok : samples0.all Sample.check=true := by decide +kernel
theorem samples32Ok : samples32.all Sample.check=true := by decide +kernel
theorem samples64Ok : samples64.all Sample.check=true := by decide +kernel
theorem samples96Ok : samples96.all Sample.check=true := by decide +kernel
theorem samples128Ok : samples128.all Sample.check=true := by decide +kernel
theorem samples160Ok : samples160.all Sample.check=true := by decide +kernel
end ProfileG1R13N12
