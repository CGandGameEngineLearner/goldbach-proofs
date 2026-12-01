import DirectData
import ScaledLiteral
import FixedTape1positive
import DirectS16R0N4Data_L0_0
import DirectS16R0N4Data_L0_1
open ScaledGrid
namespace DirectS16R0N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def etab : Table Entry := (.branch 96 (.leaf etabP0) (.leaf etabP96))
def atab : Table Entry := (.leaf atabP0)
def v0 (i : Nat) := args0.getD i 0
def w0 : Table Entry := (.branch 96 (.leaf w0P0) (.branch 96 (.leaf w0P96) (.leaf w0P192)))
def v1 (i : Nat) := args1.getD i 0
def w1 : Table Entry := (.branch 96 (.leaf w1P0) (.branch 96 (.leaf w1P96) (.leaf w1P192)))
def v2 (i : Nat) := args2.getD i 0
def w2 : Table Entry := (.branch 96 (.leaf w2P0) (.branch 96 (.leaf w2P96) (.leaf w2P192)))
end DirectS16R0N4
