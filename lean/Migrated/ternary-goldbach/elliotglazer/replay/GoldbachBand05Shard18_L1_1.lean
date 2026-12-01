import GoldbachBand05Common
import GoldbachBand05Shard18_L0_1
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_8 : Covered 55801799682 55805993986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_9 : Covered 55805993986 55810188290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_10 : Covered 55810188290 55814382594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_11 : Covered 55814382594 55818576898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_12 : Covered 55818576898 55822771202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_13 : Covered 55822771202 55826965506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_14 : Covered 55826965506 55831159810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_15 : Covered 55831159810 55835354114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
