import GoldbachBand02Common
import GoldbachBand02Shard1_L0_4
namespace SmallGoldbach.GoldbachBand02
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr1_32 : Covered 16174015490 16178209794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_33 : Covered 16178209794 16182404098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_34 : Covered 16182404098 16186598402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_35 : Covered 16186598402 16190792706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_36 : Covered 16190792706 16194987010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_37 : Covered 16194987010 16199181314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_38 : Covered 16199181314 16203375618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr1_39 : Covered 16203375618 16207569922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r1_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand02
