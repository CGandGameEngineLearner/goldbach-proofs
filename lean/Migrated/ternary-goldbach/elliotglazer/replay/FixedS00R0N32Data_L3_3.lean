import ScaledData
import FixedS00R0N32Data_L2_0
open ScaledGrid
namespace FixedS00R0N32
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem s3072 : Checked test 3072 3200 := segment_sound (size:=128) (by decide +kernel)
theorem s3200 : Checked test 3200 3328 := segment_sound (size:=128) (by decide +kernel)
theorem s3328 : Checked test 3328 3456 := segment_sound (size:=128) (by decide +kernel)
theorem s3456 : Checked test 3456 3584 := segment_sound (size:=128) (by decide +kernel)
theorem s3584 : Checked test 3584 3712 := segment_sound (size:=128) (by decide +kernel)
theorem s3712 : Checked test 3712 3840 := segment_sound (size:=128) (by decide +kernel)
theorem s3840 : Checked test 3840 3924 := segment_sound (size:=84) (by decide +kernel)
end FixedS00R0N32
