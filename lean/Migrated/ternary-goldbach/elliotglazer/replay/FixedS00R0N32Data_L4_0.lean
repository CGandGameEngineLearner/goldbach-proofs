import ScaledData
import FixedS00R0N32Data_L2_0
import FixedS00R0N32Data_L3_0
import FixedS00R0N32Data_L3_1
import FixedS00R0N32Data_L3_2
import FixedS00R0N32Data_L3_3
open ScaledGrid
namespace FixedS00R0N32
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem checked : Checked test 0 3924 := (Checked.join (Checked.join (Checked.join (Checked.join s0 (Checked.join s128 s256)) (Checked.join (Checked.join s384 s512) (Checked.join s640 s768))) (Checked.join (Checked.join (Checked.join s896 s1024) (Checked.join s1152 s1280)) (Checked.join (Checked.join s1408 s1536) (Checked.join s1664 s1792)))) (Checked.join (Checked.join (Checked.join (Checked.join s1920 s2048) (Checked.join s2176 s2304)) (Checked.join (Checked.join s2432 s2560) (Checked.join s2688 s2816))) (Checked.join (Checked.join (Checked.join s2944 s3072) (Checked.join s3200 s3328)) (Checked.join (Checked.join s3456 s3584) (Checked.join s3712 s3840)))))
end FixedS00R0N32
