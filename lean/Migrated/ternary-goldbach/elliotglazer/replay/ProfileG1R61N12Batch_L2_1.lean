import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R61N12Batch_L0_0
import ProfileG1R61N12Batch_L1_0
import ProfileG1R61N12Batch_L1_2
import ProfileG1R61N12Batch_L1_3
import ProfileG1R61N12Batch_L1_4
open ScaledGrid
namespace ProfileG1R61N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv69 (i : Nat) := witness (w69.fetch i)
def wv70 (i : Nat) := witness (w70.fetch i)
def wv71 (i : Nat) := witness (w71.fetch i)
def wv72 (i : Nat) := witness (w72.fetch i)
end ProfileG1R61N12
open ScaledGrid ExpLookup
namespace ProfileG1R61N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : bank.checked := ⟨⟨samples0Ok,samples32Ok⟩,⟨samples64Ok,⟨samples96Ok,samples128Ok⟩⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG1R61N12
