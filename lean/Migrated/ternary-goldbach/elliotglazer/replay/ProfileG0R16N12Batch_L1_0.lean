import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L0_0
import ProfileG0R16N12Batch_L0_1
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.branch 96 (.leaf etabP0) (.leaf etabP96))
def atab : Table Entry := (.leaf atabP0)
def v16 (i : Nat) := args16.getD i 0
def w16 : Table Entry := (.branch 96 (.leaf w16P0) (.leaf w16P96))
def v17 (i : Nat) := args17.getD i 0
def w17 : Table Entry := (.branch 96 (.leaf w17P0) (.leaf w17P96))
def v18 (i : Nat) := args18.getD i 0
def w18 : Table Entry := (.branch 96 (.leaf w18P0) (.leaf w18P96))
end ProfileG0R16N12
