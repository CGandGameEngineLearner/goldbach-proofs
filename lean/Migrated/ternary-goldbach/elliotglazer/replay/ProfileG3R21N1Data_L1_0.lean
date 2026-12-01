import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R21N1Data_L0_0
import ProfileG3R21N1Data_L0_1
open ScaledGrid
namespace ProfileG3R21N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.leaf etabP0)
def atab : Table Entry := (.leaf atabP0)
def v21 (i : Nat) := args21.getD i 0
def w21 : Table Entry := (.branch 288 (.branch 96 (.leaf w21P0) (.branch 96 (.leaf w21P96) (.leaf w21P192))) (.branch 192 (.branch 96 (.leaf w21P288) (.leaf w21P384)) (.branch 96 (.leaf w21P480) (.leaf w21P576))))
end ProfileG3R21N1
