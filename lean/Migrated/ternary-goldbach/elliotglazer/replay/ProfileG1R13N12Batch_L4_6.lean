import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L2_1
import ProfileG1R13N12Batch_L3_2
import ProfileG1R13N12Batch_L3_3
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row24Part96 : Checked check24 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row24Part144 : Checked check24 144 185 := segment_sound (size:=41) (by decide +kernel)
end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ee : Checked echeck 0 166 := (Checked.join (Checked.join e0 e48) (Checked.join e96 e144))
theorem aa : Checked acheck 0 50 := (Checked.join a0 a48)
end ProfileG1R13N12
