import DirectData
import ScaledLiteral
import ProfileTape2positive
import ProfileG1R12N1Data_L0_0
open ScaledGrid
namespace ProfileG1R12N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.leaf etabP0)
def atab : Table Entry := (.leaf atabP0)
def v12 (i : Nat) := args12.getD i 0
def w12 : Table Entry := (.branch 96 (.leaf w12P0) (.branch 96 (.leaf w12P96) (.leaf w12P192)))
end ProfileG1R12N1
