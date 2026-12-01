import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R52N4Batch_L0_0
import ProfileG0R52N4Batch_L0_1
import ProfileG0R52N4Batch_L1_0
import ProfileG0R52N4Batch_L1_1
open ScaledGrid
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv52 (i : Nat) := witness (w52.fetch i)
def wv53 (i : Nat) := witness (w53.fetch i)
def wv54 (i : Nat) := witness (w54.fetch i)
def wv55 (i : Nat) := witness (w55.fetch i)
end ProfileG0R52N4
open ScaledGrid ExpLookup
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def echeck := expTest (sampleAt samples) bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG0R52N4
