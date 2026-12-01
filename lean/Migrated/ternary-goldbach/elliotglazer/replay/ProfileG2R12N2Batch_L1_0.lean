import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG2R12N2Batch_L0_0
import ProfileG2R12N2Batch_L0_1
open ScaledGrid
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.leaf etabP0)
def atab : Table Entry := (.leaf atabP0)
def v12 (i : Nat) := args12.getD i 0
def w12 : Table Entry := (.branch 96 (.leaf w12P0) (.leaf w12P96))
def v13 (i : Nat) := args13.getD i 0
def w13 : Table Entry := (.branch 96 (.leaf w13P0) (.leaf w13P96))
end ProfileG2R12N2
open ScaledGrid ExpLookup
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : samples.all Sample.check=true := by decide +kernel
def bankIds : Table Nat := (.leaf bankIdsP0)
end ProfileG2R12N2
