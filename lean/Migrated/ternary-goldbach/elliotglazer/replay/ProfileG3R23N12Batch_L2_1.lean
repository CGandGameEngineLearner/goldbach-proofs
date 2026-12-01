import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape1positive
import ProfileTape4positive
import ProfileTape8positive
import ScaledEntries
import DirectSound
import ProfileTape16positiveFormula
import ProfileTape1positiveFormula
import ProfileTape4positiveFormula
import ProfileTape8positiveFormula
import ProfileNumbers
import ProfileG3R23N12Batch_L0_0
import ProfileG3R23N12Batch_L1_0
import ProfileG3R23N12Batch_L1_2
import ProfileG3R23N12Batch_L1_3
import ProfileG3R23N12Batch_L1_4
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv31 (i : Nat) := witness (w31.fetch i)
def wv32 (i : Nat) := witness (w32.fetch i)
def wv33 (i : Nat) := witness (w33.fetch i)
def wv34 (i : Nat) := witness (w34.fetch i)
end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : bank.checked := ⟨⟨samples0Ok,⟨samples32Ok,samples64Ok⟩⟩,⟨⟨samples96Ok,samples128Ok⟩,⟨samples160Ok,samples192Ok⟩⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG3R23N12
