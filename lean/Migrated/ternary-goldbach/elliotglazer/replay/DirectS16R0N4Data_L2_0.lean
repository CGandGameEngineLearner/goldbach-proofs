import DirectData
import ScaledLiteral
import FixedTape1positive
import DirectS16R0N4Data_L0_0
import DirectS16R0N4Data_L1_0
import DirectS16R0N4Data_L1_1
open ScaledGrid
namespace DirectS16R0N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv0 (i : Nat) := witness (w0.fetch i)
def wv1 (i : Nat) := witness (w1.fetch i)
def wv2 (i : Nat) := witness (w2.fetch i)
def wv3 (i : Nat) := witness (w3.fetch i)
end DirectS16R0N4
