import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L0_0
import ProfileG3R12N9Data_L0_1
import ProfileG3R12N9Data_L0_2
import ProfileG3R12N9Data_L0_3
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.branch 96 (.leaf etabP0) (.leaf etabP96))
def atab : Table Entry := (.leaf atabP0)
def v12 (i : Nat) := args12.getD i 0
def w12 : Table Entry := (.branch 288 (.branch 96 (.leaf w12P0) (.branch 96 (.leaf w12P96) (.leaf w12P192))) (.branch 192 (.branch 96 (.leaf w12P288) (.leaf w12P384)) (.branch 96 (.leaf w12P480) (.leaf w12P576))))
def v13 (i : Nat) := args13.getD i 0
def w13 : Table Entry := (.branch 288 (.branch 96 (.leaf w13P0) (.branch 96 (.leaf w13P96) (.leaf w13P192))) (.branch 192 (.branch 96 (.leaf w13P288) (.leaf w13P384)) (.branch 96 (.leaf w13P480) (.leaf w13P576))))
def v14 (i : Nat) := args14.getD i 0
def w14 : Table Entry := (.branch 288 (.branch 96 (.leaf w14P0) (.branch 96 (.leaf w14P96) (.leaf w14P192))) (.branch 192 (.branch 96 (.leaf w14P288) (.leaf w14P384)) (.branch 96 (.leaf w14P480) (.leaf w14P576))))
end ProfileG3R12N9
