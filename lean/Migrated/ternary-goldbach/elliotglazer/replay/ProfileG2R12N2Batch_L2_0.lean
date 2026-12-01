import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG2R12N2Batch_L0_0
import ProfileG2R12N2Batch_L0_1
import ProfileG2R12N2Batch_L1_0
open ScaledGrid
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv12 (i : Nat) := witness (w12.fetch i)
def wv13 (i : Nat) := witness (w13.fetch i)
end ProfileG2R12N2
open ScaledGrid ExpLookup
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def echeck := expTest (sampleAt samples) bankIds.fetch etab.fetch
def acheck := atanTest atab.fetch
end ProfileG2R12N2
