import GoldbachBand05Common
import GoldbachBand05Shard18_L0_2
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_16 : Covered 55835354114 55839548418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_17 : Covered 55839548418 55843742722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_18 : Covered 55843742722 55847937026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_19 : Covered 55847937026 55852131330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_20 : Covered 55852131330 55856325634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_21 : Covered 55856325634 55860519938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_22 : Covered 55860519938 55864714242 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_23 : Covered 55864714242 55868908546 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
