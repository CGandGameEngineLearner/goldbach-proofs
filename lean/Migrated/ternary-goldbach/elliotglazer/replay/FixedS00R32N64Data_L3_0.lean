import ScaledLiteral
import FixedS00R32N64Data_L2_0
open ScaledGrid
namespace FixedS00R32N64
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem s0 : Checked test 0 128 := segment_sound (size:=128) (by decide +kernel)
theorem s128 : Checked test 128 256 := segment_sound (size:=128) (by decide +kernel)
theorem s256 : Checked test 256 384 := segment_sound (size:=128) (by decide +kernel)
theorem s384 : Checked test 384 512 := segment_sound (size:=128) (by decide +kernel)
theorem s512 : Checked test 512 640 := segment_sound (size:=128) (by decide +kernel)
theorem s640 : Checked test 640 768 := segment_sound (size:=128) (by decide +kernel)
theorem s768 : Checked test 768 896 := segment_sound (size:=128) (by decide +kernel)
theorem s896 : Checked test 896 1024 := segment_sound (size:=128) (by decide +kernel)
end FixedS00R32N64
