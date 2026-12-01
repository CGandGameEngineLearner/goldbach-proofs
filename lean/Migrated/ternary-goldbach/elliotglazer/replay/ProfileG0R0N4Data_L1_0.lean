import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape1touching
import ProfileG0R0N4Data_L0_0
import ProfileG0R0N4Data_L0_1
open ScaledGrid
namespace ProfileG0R0N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.leaf etabP0)
def atab : Table Entry := (.leaf atabP0)
def v0 (i : Nat) := args0.getD i 0
def w0 : Table Entry := (.branch 96 (.leaf w0P0) (.leaf w0P96))
def v1 (i : Nat) := args1.getD i 0
def w1 : Table Entry := (.branch 96 (.leaf w1P0) (.leaf w1P96))
def v2 (i : Nat) := args2.getD i 0
def w2 : Table Entry := (.branch 96 (.leaf w2P0) (.leaf w2P96))
end ProfileG0R0N4
