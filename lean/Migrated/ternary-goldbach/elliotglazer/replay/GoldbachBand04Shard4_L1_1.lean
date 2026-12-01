import GoldbachBand04Common
import GoldbachBand04Shard4_L0_1
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr4_8 : Covered 33790092290 33794286594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_9 : Covered 33794286594 33798480898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_10 : Covered 33798480898 33802675202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_11 : Covered 33802675202 33806869506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_12 : Covered 33806869506 33811063810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_13 : Covered 33811063810 33815258114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_14 : Covered 33815258114 33819452418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_14 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr4_15 : Covered 33819452418 33823646722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r4_15 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
