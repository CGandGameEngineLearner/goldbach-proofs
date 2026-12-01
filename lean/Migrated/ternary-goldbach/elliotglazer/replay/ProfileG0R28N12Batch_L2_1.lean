import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R28N12Batch_L0_0
import ProfileG0R28N12Batch_L1_0
import ProfileG0R28N12Batch_L1_2
import ProfileG0R28N12Batch_L1_3
import ProfileG0R28N12Batch_L1_4
open ScaledGrid
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv36 (i : Nat) := witness (w36.fetch i)
def wv37 (i : Nat) := witness (w37.fetch i)
def wv38 (i : Nat) := witness (w38.fetch i)
def wv39 (i : Nat) := witness (w39.fetch i)
end ProfileG0R28N12
open ScaledGrid ExpLookup
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : bank.checked := ⟨⟨samples0Ok,samples32Ok⟩,⟨samples64Ok,⟨samples96Ok,samples128Ok⟩⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG0R28N12
