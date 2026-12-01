import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R97N5Batch_L0_0
import ProfileG1R97N5Batch_L1_0
import ProfileG1R97N5Batch_L1_1
import ProfileG1R97N5Batch_L1_2
open ScaledGrid
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv97 (i : Nat) := witness (w97.fetch i)
def wv98 (i : Nat) := witness (w98.fetch i)
def wv99 (i : Nat) := witness (w99.fetch i)
def wv100 (i : Nat) := witness (w100.fetch i)
def wv101 (i : Nat) := witness (w101.fetch i)
end ProfileG1R97N5
open ScaledGrid ExpLookup
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem bankOk : bank.checked := ⟨samples0Ok,⟨samples32Ok,samples64Ok⟩⟩
def echeck := expTest bank.fetch bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG1R97N5
