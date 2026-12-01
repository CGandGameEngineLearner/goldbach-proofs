import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ProfileTape2touching
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileTape2touchingFormula
import ProfileNumbers
import ProfileG1R0N12Batch_L0_5
open ScaledGrid
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v11 (i : Nat) := args11.getD i 0
def w11 : Table Entry := (.branch 96 (.leaf w11P0) (.leaf w11P96))
end ProfileG1R0N12
open ScaledGrid ExpLookup
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem samples0Ok : samples0.all Sample.check=true := by decide +kernel
theorem samples32Ok : samples32.all Sample.check=true := by decide +kernel
theorem samples64Ok : samples64.all Sample.check=true := by decide +kernel
theorem samples96Ok : samples96.all Sample.check=true := by decide +kernel
theorem samples128Ok : samples128.all Sample.check=true := by decide +kernel
def bank : BankTree := (.branch 64 (.branch 32 (.leaf samples0) (.leaf samples32)) (.branch 32 (.leaf samples64) (.branch 32 (.leaf samples96) (.leaf samples128))))
end ProfileG1R0N12
