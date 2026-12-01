import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape2touching
import ProfileTape8positive
import ProfileG3R0N12Data_L0_0
import ProfileG3R0N12Data_L0_1
import ProfileG3R0N12Data_L0_2
open ScaledGrid
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.branch 96 (.leaf etabP0) (.branch 96 (.leaf etabP96) (.leaf etabP192)))
def atab : Table Entry := (.leaf atabP0)
def v0 (i : Nat) := args0.getD i 0
def w0 : Table Entry := (.branch 96 (.leaf w0P0) (.branch 96 (.leaf w0P96) (.leaf w0P192)))
def v1 (i : Nat) := args1.getD i 0
def w1 : Table Entry := (.branch 192 (.branch 96 (.leaf w1P0) (.leaf w1P96)) (.branch 96 (.leaf w1P192) (.branch 96 (.leaf w1P288) (.leaf w1P384))))
def v2 (i : Nat) := args2.getD i 0
def w2 : Table Entry := (.branch 192 (.branch 96 (.leaf w2P0) (.leaf w2P96)) (.branch 96 (.leaf w2P192) (.branch 96 (.leaf w2P288) (.leaf w2P384))))
end ProfileG3R0N12
