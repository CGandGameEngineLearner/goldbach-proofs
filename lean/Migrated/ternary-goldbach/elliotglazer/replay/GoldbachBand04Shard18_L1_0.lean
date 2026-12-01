import GoldbachBand04Common
import GoldbachBand04Shard18_L0_0
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_0 : Covered 41272730626 41276924930 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_1 : Covered 41276924930 41281119234 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_2 : Covered 41281119234 41285313538 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_3 : Covered 41285313538 41289507842 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_4 : Covered 41289507842 41293702146 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_5 : Covered 41293702146 41297896450 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_6 : Covered 41297896450 41302090754 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_7 : Covered 41302090754 41306285058 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
