import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R40N12Batch_L0_0
import ProfileG0R40N12Batch_L1_0
import ProfileG0R40N12Batch_L1_2
import ProfileG0R40N12Batch_L1_3
import ProfileG0R40N12Batch_L1_4
open ScaledGrid
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv48 (i : Nat) := witness (w48.fetch i)
def wv49 (i : Nat) := witness (w49.fetch i)
def wv50 (i : Nat) := witness (w50.fetch i)
def wv51 (i : Nat) := witness (w51.fetch i)
end ProfileG0R40N12
open ScaledGrid ExpLookup
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : bank.checked := ⟨⟨samples0Ok,samples32Ok⟩,⟨samples64Ok,⟨samples96Ok,samples128Ok⟩⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG0R40N12
