import ScaledLiteral
import FixedS00R32N64Data_L2_0
open ScaledGrid
namespace FixedS00R32N64
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem s6144 : Checked test 6144 6272 := segment_sound (size:=128) (by decide +kernel)
theorem s6272 : Checked test 6272 6400 := segment_sound (size:=128) (by decide +kernel)
theorem s6400 : Checked test 6400 6518 := segment_sound (size:=118) (by decide +kernel)
end FixedS00R32N64
