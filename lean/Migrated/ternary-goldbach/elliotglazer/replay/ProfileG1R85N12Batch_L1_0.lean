import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R85N12Batch_L0_0
import ProfileG1R85N12Batch_L0_1
open ScaledGrid
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.branch 96 (.leaf etabP0) (.leaf etabP96))
def atab : Table Entry := (.leaf atabP0)
def v85 (i : Nat) := args85.getD i 0
def w85 : Table Entry := (.branch 96 (.leaf w85P0) (.leaf w85P96))
def v86 (i : Nat) := args86.getD i 0
def w86 : Table Entry := (.branch 96 (.leaf w86P0) (.leaf w86P96))
def v87 (i : Nat) := args87.getD i 0
def w87 : Table Entry := (.branch 96 (.leaf w87P0) (.leaf w87P96))
end ProfileG1R85N12
