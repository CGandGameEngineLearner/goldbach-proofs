import GoldbachBand04Common
import GoldbachBand04Shard25_L0_8
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr25_64 : Covered 45299262466 45303456770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_65 : Covered 45303456770 45307651074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_66 : Covered 45307651074 45311845378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_67 : Covered 45311845378 45316039682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_68 : Covered 45316039682 45320233986 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_69 : Covered 45320233986 45324428290 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_70 : Covered 45324428290 45328622594 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr25_71 : Covered 45328622594 45332816898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r25_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
