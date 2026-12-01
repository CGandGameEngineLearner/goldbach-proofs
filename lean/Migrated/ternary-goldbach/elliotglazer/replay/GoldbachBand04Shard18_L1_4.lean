import GoldbachBand04Common
import GoldbachBand04Shard18_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_32 : Covered 41406948354 41411142658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_33 : Covered 41411142658 41415336962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_34 : Covered 41415336962 41419531266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_35 : Covered 41419531266 41423725570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_36 : Covered 41423725570 41427919874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_37 : Covered 41427919874 41432114178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_38 : Covered 41432114178 41436308482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_39 : Covered 41436308482 41440502786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
