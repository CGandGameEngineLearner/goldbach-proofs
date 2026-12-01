import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape2touching
import ProfileTape8positive
import ProfileG3R0N12Data_L0_2
import ProfileG3R0N12Data_L0_3
import ProfileG3R0N12Data_L0_4
import ProfileG3R0N12Data_L0_5
open ScaledGrid
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v3 (i : Nat) := args3.getD i 0
def w3 : Table Entry := (.branch 192 (.branch 96 (.leaf w3P0) (.leaf w3P96)) (.branch 96 (.leaf w3P192) (.branch 96 (.leaf w3P288) (.leaf w3P384))))
def v4 (i : Nat) := args4.getD i 0
def w4 : Table Entry := (.branch 288 (.branch 96 (.leaf w4P0) (.branch 96 (.leaf w4P96) (.leaf w4P192))) (.branch 192 (.branch 96 (.leaf w4P288) (.leaf w4P384)) (.branch 96 (.leaf w4P480) (.leaf w4P576))))
def v5 (i : Nat) := args5.getD i 0
def w5 : Table Entry := (.branch 192 (.branch 96 (.leaf w5P0) (.leaf w5P96)) (.branch 96 (.leaf w5P192) (.branch 96 (.leaf w5P288) (.leaf w5P384))))
def v6 (i : Nat) := args6.getD i 0
def w6 : Table Entry := (.branch 192 (.branch 96 (.leaf w6P0) (.leaf w6P96)) (.branch 96 (.leaf w6P192) (.branch 96 (.leaf w6P288) (.leaf w6P384))))
end ProfileG3R0N12
