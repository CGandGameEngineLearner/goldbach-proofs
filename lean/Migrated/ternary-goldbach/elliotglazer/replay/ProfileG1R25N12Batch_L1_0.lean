import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L0_0
import ProfileG1R25N12Batch_L0_1
open ScaledGrid
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.branch 96 (.leaf etabP0) (.leaf etabP96))
def atab : Table Entry := (.leaf atabP0)
def v25 (i : Nat) := args25.getD i 0
def w25 : Table Entry := (.branch 96 (.leaf w25P0) (.leaf w25P96))
def v26 (i : Nat) := args26.getD i 0
def w26 : Table Entry := (.branch 96 (.leaf w26P0) (.leaf w26P96))
def v27 (i : Nat) := args27.getD i 0
def w27 : Table Entry := (.branch 96 (.leaf w27P0) (.leaf w27P96))
end ProfileG1R25N12
