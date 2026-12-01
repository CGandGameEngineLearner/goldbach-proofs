import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L0_0
import ProfileG0R16N12Batch_L1_0
import ProfileG0R16N12Batch_L1_2
import ProfileG0R16N12Batch_L1_3
import ProfileG0R16N12Batch_L1_4
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv24 (i : Nat) := witness (w24.fetch i)
def wv25 (i : Nat) := witness (w25.fetch i)
def wv26 (i : Nat) := witness (w26.fetch i)
def wv27 (i : Nat) := witness (w27.fetch i)
end ProfileG0R16N12
open ScaledGrid ExpLookup
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : bank.checked := ⟨⟨samples0Ok,samples32Ok⟩,⟨samples64Ok,⟨samples96Ok,samples128Ok⟩⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG0R16N12
