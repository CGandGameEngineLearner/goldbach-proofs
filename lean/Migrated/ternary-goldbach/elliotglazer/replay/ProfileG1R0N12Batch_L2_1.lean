import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ProfileTape2touching
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileTape2touchingFormula
import ProfileNumbers
import ProfileG1R0N12Batch_L0_0
import ProfileG1R0N12Batch_L1_0
import ProfileG1R0N12Batch_L1_2
import ProfileG1R0N12Batch_L1_3
import ProfileG1R0N12Batch_L1_4
open ScaledGrid
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv8 (i : Nat) := witness (w8.fetch i)
def wv9 (i : Nat) := witness (w9.fetch i)
def wv10 (i : Nat) := witness (w10.fetch i)
def wv11 (i : Nat) := witness (w11.fetch i)
end ProfileG1R0N12
open ScaledGrid ExpLookup
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : bank.checked := ⟨⟨samples0Ok,samples32Ok⟩,⟨samples64Ok,⟨samples96Ok,samples128Ok⟩⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG1R0N12
