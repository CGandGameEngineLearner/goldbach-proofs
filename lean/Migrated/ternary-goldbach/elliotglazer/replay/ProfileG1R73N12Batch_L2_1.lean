import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R73N12Batch_L0_0
import ProfileG1R73N12Batch_L1_0
import ProfileG1R73N12Batch_L1_2
import ProfileG1R73N12Batch_L1_3
import ProfileG1R73N12Batch_L1_4
open ScaledGrid
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv81 (i : Nat) := witness (w81.fetch i)
def wv82 (i : Nat) := witness (w82.fetch i)
def wv83 (i : Nat) := witness (w83.fetch i)
def wv84 (i : Nat) := witness (w84.fetch i)
end ProfileG1R73N12
open ScaledGrid ExpLookup
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : bank.checked := ⟨⟨samples0Ok,samples32Ok⟩,⟨samples64Ok,⟨samples96Ok,samples128Ok⟩⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG1R73N12
