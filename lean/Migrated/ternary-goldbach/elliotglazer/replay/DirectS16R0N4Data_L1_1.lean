import DirectData
import ScaledLiteral
import FixedTape1positive
import DirectS16R0N4Data_L0_2
open ScaledGrid
namespace DirectS16R0N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v3 (i : Nat) := args3.getD i 0
def w3 : Table Entry := (.branch 96 (.leaf w3P0) (.branch 96 (.leaf w3P96) (.leaf w3P192)))
end DirectS16R0N4
