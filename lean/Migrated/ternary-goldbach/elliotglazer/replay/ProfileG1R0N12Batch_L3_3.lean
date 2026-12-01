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
import ProfileG1R0N12Batch_L2_1
open ScaledGrid
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R0N12
open ScaledGrid ExpLookup
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem e48 : Checked echeck 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem e96 : Checked echeck 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem e144 : Checked echeck 144 149 := segment_sound (size:=5) (by decide +kernel)
theorem a0 : Checked acheck 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem a48 : Checked acheck 48 49 := segment_sound (size:=1) (by decide +kernel)
end ProfileG1R0N12
