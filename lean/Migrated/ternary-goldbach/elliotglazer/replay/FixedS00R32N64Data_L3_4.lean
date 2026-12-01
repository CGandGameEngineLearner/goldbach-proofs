import ScaledLiteral
import FixedS00R32N64Data_L2_0
open ScaledGrid
namespace FixedS00R32N64
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem s4096 : Checked test 4096 4224 := segment_sound (size:=128) (by decide +kernel)
theorem s4224 : Checked test 4224 4352 := segment_sound (size:=128) (by decide +kernel)
theorem s4352 : Checked test 4352 4480 := segment_sound (size:=128) (by decide +kernel)
theorem s4480 : Checked test 4480 4608 := segment_sound (size:=128) (by decide +kernel)
theorem s4608 : Checked test 4608 4736 := segment_sound (size:=128) (by decide +kernel)
theorem s4736 : Checked test 4736 4864 := segment_sound (size:=128) (by decide +kernel)
theorem s4864 : Checked test 4864 4992 := segment_sound (size:=128) (by decide +kernel)
theorem s4992 : Checked test 4992 5120 := segment_sound (size:=128) (by decide +kernel)
end FixedS00R32N64
