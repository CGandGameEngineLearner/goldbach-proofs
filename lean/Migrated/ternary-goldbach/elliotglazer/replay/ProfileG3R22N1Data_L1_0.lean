import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R22N1Data_L0_0
import ProfileG3R22N1Data_L0_1
open ScaledGrid
namespace ProfileG3R22N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.leaf etabP0)
def atab : Table Entry := (.leaf atabP0)
def v22 (i : Nat) := args22.getD i 0
def w22 : Table Entry := (.branch 288 (.branch 96 (.leaf w22P0) (.branch 96 (.leaf w22P96) (.leaf w22P192))) (.branch 192 (.branch 96 (.leaf w22P288) (.leaf w22P384)) (.branch 96 (.leaf w22P480) (.leaf w22P576))))
end ProfileG3R22N1
