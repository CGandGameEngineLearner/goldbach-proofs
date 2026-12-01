import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape1touching
import ProfileG2R0N12Data_L0_1
import ProfileG2R0N12Data_L0_2
import ProfileG2R0N12Data_L0_3
open ScaledGrid
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def v3 (i : Nat) := args3.getD i 0
def w3 : Table Entry := (.branch 96 (.leaf w3P0) (.leaf w3P96))
def v4 (i : Nat) := args4.getD i 0
def w4 : Table Entry := (.branch 96 (.leaf w4P0) (.leaf w4P96))
def v5 (i : Nat) := args5.getD i 0
def w5 : Table Entry := (.branch 96 (.leaf w5P0) (.leaf w5P96))
def v6 (i : Nat) := args6.getD i 0
def w6 : Table Entry := (.branch 96 (.leaf w6P0) (.leaf w6P96))
end ProfileG2R0N12
