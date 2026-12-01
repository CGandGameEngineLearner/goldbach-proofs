import ScaledLiteral
import FixedS00R32N64Data_L2_0
import FixedS00R32N64Data_L3_0
import FixedS00R32N64Data_L3_1
import FixedS00R32N64Data_L3_2
import FixedS00R32N64Data_L3_3
import FixedS00R32N64Data_L3_4
import FixedS00R32N64Data_L3_5
import FixedS00R32N64Data_L3_6
open ScaledGrid
namespace FixedS00R32N64
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem checked : Checked test 0 6518 := (Checked.join (Checked.join (Checked.join (Checked.join (Checked.join s0 (Checked.join s128 s256)) (Checked.join s384 (Checked.join s512 s640))) (Checked.join (Checked.join s768 (Checked.join s896 s1024)) (Checked.join s1152 (Checked.join s1280 s1408)))) (Checked.join (Checked.join (Checked.join s1536 (Checked.join s1664 s1792)) (Checked.join s1920 (Checked.join s2048 s2176))) (Checked.join (Checked.join s2304 (Checked.join s2432 s2560)) (Checked.join (Checked.join s2688 s2816) (Checked.join s2944 s3072))))) (Checked.join (Checked.join (Checked.join (Checked.join s3200 (Checked.join s3328 s3456)) (Checked.join s3584 (Checked.join s3712 s3840))) (Checked.join (Checked.join s3968 (Checked.join s4096 s4224)) (Checked.join (Checked.join s4352 s4480) (Checked.join s4608 s4736)))) (Checked.join (Checked.join (Checked.join s4864 (Checked.join s4992 s5120)) (Checked.join s5248 (Checked.join s5376 s5504))) (Checked.join (Checked.join s5632 (Checked.join s5760 s5888)) (Checked.join (Checked.join s6016 s6144) (Checked.join s6272 s6400))))))
end FixedS00R32N64
