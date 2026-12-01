import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R40N12Batch_L0_4
import ProfileG0R40N12Batch_L0_5
open ScaledGrid
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v51 (i : Nat) := args51.getD i 0
def w51 : Table Entry := (.branch 96 (.leaf w51P0) (.leaf w51P96))
end ProfileG0R40N12
open ScaledGrid ExpLookup
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem samples0Ok : samples0.all Sample.check=true := by decide +kernel
theorem samples32Ok : samples32.all Sample.check=true := by decide +kernel
theorem samples64Ok : samples64.all Sample.check=true := by decide +kernel
theorem samples96Ok : samples96.all Sample.check=true := by decide +kernel
theorem samples128Ok : samples128.all Sample.check=true := by decide +kernel
def bank : BankTree := (.branch 64 (.branch 32 (.leaf samples0) (.leaf samples32)) (.branch 32 (.leaf samples64) (.branch 32 (.leaf samples96) (.leaf samples128))))
end ProfileG0R40N12
