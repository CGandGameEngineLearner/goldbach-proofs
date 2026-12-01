import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L0_0
import ProfileG1R13N12Batch_L0_1
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.branch 96 (.leaf etabP0) (.leaf etabP96))
def atab : Table Entry := (.leaf atabP0)
def v13 (i : Nat) := args13.getD i 0
def w13 : Table Entry := (.branch 96 (.leaf w13P0) (.leaf w13P96))
def v14 (i : Nat) := args14.getD i 0
def w14 : Table Entry := (.branch 96 (.leaf w14P0) (.leaf w14P96))
def v15 (i : Nat) := args15.getD i 0
def w15 : Table Entry := (.branch 96 (.leaf w15P0) (.leaf w15P96))
end ProfileG1R13N12
