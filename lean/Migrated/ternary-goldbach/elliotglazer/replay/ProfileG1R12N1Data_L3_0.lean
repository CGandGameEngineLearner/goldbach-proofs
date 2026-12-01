import DirectData
import ScaledLiteral
import ProfileTape2positive
import ProfileG1R12N1Data_L1_0
import ProfileG1R12N1Data_L2_0
open ScaledGrid
namespace ProfileG1R12N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check12 := directTest ProfileTape2positive.tape.fetch v12 wv12 etab.fetch atab.fetch 32 8
theorem cap12 : (directNode ProfileTape2positive.tape.fetch v12 wv12 224).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG1R12N1
