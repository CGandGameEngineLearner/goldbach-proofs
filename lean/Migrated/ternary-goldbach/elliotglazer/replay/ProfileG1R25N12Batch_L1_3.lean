import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L0_4
import ProfileG1R25N12Batch_L0_5
open ScaledGrid
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v36 (i : Nat) := args36.getD i 0
def w36 : Table Entry := (.branch 96 (.leaf w36P0) (.leaf w36P96))
end ProfileG1R25N12
open ScaledGrid ExpLookup
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem samples0Ok : samples0.all Sample.check=true := by decide +kernel
theorem samples32Ok : samples32.all Sample.check=true := by decide +kernel
theorem samples64Ok : samples64.all Sample.check=true := by decide +kernel
theorem samples96Ok : samples96.all Sample.check=true := by decide +kernel
theorem samples128Ok : samples128.all Sample.check=true := by decide +kernel
def bank : BankTree := (.branch 64 (.branch 32 (.leaf samples0) (.leaf samples32)) (.branch 32 (.leaf samples64) (.branch 32 (.leaf samples96) (.leaf samples128))))
end ProfileG1R25N12
