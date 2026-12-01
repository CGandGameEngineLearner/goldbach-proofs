import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R97N5Batch_L0_1
import ProfileG1R97N5Batch_L0_2
open ScaledGrid
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v100 (i : Nat) := args100.getD i 0
def w100 : Table Entry := (.branch 96 (.leaf w100P0) (.leaf w100P96))
def v101 (i : Nat) := args101.getD i 0
def w101 : Table Entry := (.branch 96 (.leaf w101P0) (.leaf w101P96))
end ProfileG1R97N5
open ScaledGrid ExpLookup
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem samples0Ok : samples0.all Sample.check=true := by decide +kernel
theorem samples32Ok : samples32.all Sample.check=true := by decide +kernel
theorem samples64Ok : samples64.all Sample.check=true := by decide +kernel
def bank : BankTree := (.branch 32 (.leaf samples0) (.branch 32 (.leaf samples32) (.leaf samples64)))
end ProfileG1R97N5
