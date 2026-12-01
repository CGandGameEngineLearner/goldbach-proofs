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
import ProfileG3R23N12Batch_L2_1
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e48 : Checked echeck 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem e96 : Checked echeck 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem e144 : Checked echeck 144 192 := segment_sound (size:=48) (by decide +kernel)
theorem e192 : Checked echeck 192 196 := segment_sound (size:=4) (by decide +kernel)
theorem a0 : Checked acheck 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem a48 : Checked acheck 48 52 := segment_sound (size:=4) (by decide +kernel)
end ProfileG3R23N12
