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
import ProfileG1R0N12Batch_L3_2
import ProfileG1R0N12Batch_L3_3
open ScaledGrid
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row11Part48 : Checked check11 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row11Part96 : Checked check11 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row11Part144 : Checked check11 144 185 := segment_sound (size:=41) (by decide +kernel)
end ProfileG1R0N12
open ScaledGrid ExpLookup
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ee : Checked echeck 0 149 := (Checked.join (Checked.join e0 e48) (Checked.join e96 e144))
theorem aa : Checked acheck 0 49 := (Checked.join a0 a48)
end ProfileG1R0N12
