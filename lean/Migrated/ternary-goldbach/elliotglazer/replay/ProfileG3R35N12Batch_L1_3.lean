import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG3R35N12Batch_L0_4
import ProfileG3R35N12Batch_L0_5
open ScaledGrid
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v46 (i : Nat) := args46.getD i 0
def w46 : Table Entry := (.branch 96 (.leaf w46P0) (.leaf w46P96))
end ProfileG3R35N12
open ScaledGrid ExpLookup
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem samples0Ok : samples0.all Sample.check=true := by decide +kernel
theorem samples32Ok : samples32.all Sample.check=true := by decide +kernel
theorem samples64Ok : samples64.all Sample.check=true := by decide +kernel
theorem samples96Ok : samples96.all Sample.check=true := by decide +kernel
theorem samples128Ok : samples128.all Sample.check=true := by decide +kernel
def bank : BankTree := (.branch 64 (.branch 32 (.leaf samples0) (.leaf samples32)) (.branch 32 (.leaf samples64) (.branch 32 (.leaf samples96) (.leaf samples128))))
end ProfileG3R35N12
