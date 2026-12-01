import ScaledLiteral
import FixedS00R32N64Data_L2_0
open ScaledGrid
namespace FixedS00R32N64
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem s2048 : Checked test 2048 2176 := segment_sound (size:=128) (by decide +kernel)
theorem s2176 : Checked test 2176 2304 := segment_sound (size:=128) (by decide +kernel)
theorem s2304 : Checked test 2304 2432 := segment_sound (size:=128) (by decide +kernel)
theorem s2432 : Checked test 2432 2560 := segment_sound (size:=128) (by decide +kernel)
theorem s2560 : Checked test 2560 2688 := segment_sound (size:=128) (by decide +kernel)
theorem s2688 : Checked test 2688 2816 := segment_sound (size:=128) (by decide +kernel)
theorem s2816 : Checked test 2816 2944 := segment_sound (size:=128) (by decide +kernel)
theorem s2944 : Checked test 2944 3072 := segment_sound (size:=128) (by decide +kernel)
end FixedS00R32N64
