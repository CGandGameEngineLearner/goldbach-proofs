import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L0_0
import ProfileG1R13N12Batch_L1_0
import ProfileG1R13N12Batch_L1_2
import ProfileG1R13N12Batch_L1_3
import ProfileG1R13N12Batch_L1_4
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv21 (i : Nat) := witness (w21.fetch i)
def wv22 (i : Nat) := witness (w22.fetch i)
def wv23 (i : Nat) := witness (w23.fetch i)
def wv24 (i : Nat) := witness (w24.fetch i)
end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : bank.checked := ⟨⟨samples0Ok,⟨samples32Ok,samples64Ok⟩⟩,⟨samples96Ok,⟨samples128Ok,samples160Ok⟩⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG1R13N12
