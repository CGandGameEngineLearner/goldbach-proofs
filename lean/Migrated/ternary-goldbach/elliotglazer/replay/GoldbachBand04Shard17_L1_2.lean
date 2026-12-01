import GoldbachBand04Common
import GoldbachBand04Shard17_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_16 : Covered 40802968578 40807162882 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_17 : Covered 40807162882 40811357186 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_18 : Covered 40811357186 40815551490 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_19 : Covered 40815551490 40819745794 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_20 : Covered 40819745794 40823940098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_21 : Covered 40823940098 40828134402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_22 : Covered 40828134402 40832328706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_23 : Covered 40832328706 40836523010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
