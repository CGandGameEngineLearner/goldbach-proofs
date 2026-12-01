import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R52N4Batch_L0_1
import ProfileG0R52N4Batch_L0_2
open ScaledGrid
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v55 (i : Nat) := args55.getD i 0
def w55 : Table Entry := (.branch 96 (.leaf w55P0) (.leaf w55P96))
end ProfileG0R52N4
open ScaledGrid ExpLookup
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : samples.all Sample.check=true := by decide +kernel
def bankIds : Table Nat := (.leaf bankIdsP0)
end ProfileG0R52N4
