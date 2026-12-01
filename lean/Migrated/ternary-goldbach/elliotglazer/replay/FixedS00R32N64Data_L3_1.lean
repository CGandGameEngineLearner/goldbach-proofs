import ScaledLiteral
import FixedS00R32N64Data_L2_0
open ScaledGrid
namespace FixedS00R32N64
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem s1024 : Checked test 1024 1152 := segment_sound (size:=128) (by decide +kernel)
theorem s1152 : Checked test 1152 1280 := segment_sound (size:=128) (by decide +kernel)
theorem s1280 : Checked test 1280 1408 := segment_sound (size:=128) (by decide +kernel)
theorem s1408 : Checked test 1408 1536 := segment_sound (size:=128) (by decide +kernel)
theorem s1536 : Checked test 1536 1664 := segment_sound (size:=128) (by decide +kernel)
theorem s1664 : Checked test 1664 1792 := segment_sound (size:=128) (by decide +kernel)
theorem s1792 : Checked test 1792 1920 := segment_sound (size:=128) (by decide +kernel)
theorem s1920 : Checked test 1920 2048 := segment_sound (size:=128) (by decide +kernel)
end FixedS00R32N64
