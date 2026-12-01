import ScaledLiteral
import FixedS00R32N64Data_L2_0
open ScaledGrid
namespace FixedS00R32N64
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem s5120 : Checked test 5120 5248 := segment_sound (size:=128) (by decide +kernel)
theorem s5248 : Checked test 5248 5376 := segment_sound (size:=128) (by decide +kernel)
theorem s5376 : Checked test 5376 5504 := segment_sound (size:=128) (by decide +kernel)
theorem s5504 : Checked test 5504 5632 := segment_sound (size:=128) (by decide +kernel)
theorem s5632 : Checked test 5632 5760 := segment_sound (size:=128) (by decide +kernel)
theorem s5760 : Checked test 5760 5888 := segment_sound (size:=128) (by decide +kernel)
theorem s5888 : Checked test 5888 6016 := segment_sound (size:=128) (by decide +kernel)
theorem s6016 : Checked test 6016 6144 := segment_sound (size:=128) (by decide +kernel)
end FixedS00R32N64
