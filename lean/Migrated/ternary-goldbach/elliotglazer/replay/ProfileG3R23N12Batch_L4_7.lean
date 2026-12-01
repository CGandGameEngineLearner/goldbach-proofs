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
import ProfileG3R23N12Batch_L3_2
import ProfileG3R23N12Batch_L3_3
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row33Part96 : Checked check33 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row33Part144 : Checked check33 144 185 := segment_sound (size:=41) (by decide +kernel)
theorem row34Part0 : Checked check34 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem row34Part48 : Checked check34 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row34Part96 : Checked check34 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row34Part144 : Checked check34 144 185 := segment_sound (size:=41) (by decide +kernel)
end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem ee : Checked echeck 0 196 := (Checked.join (Checked.join e0 e48) (Checked.join e96 (Checked.join e144 e192)))
theorem aa : Checked acheck 0 52 := (Checked.join a0 a48)
end ProfileG3R23N12
