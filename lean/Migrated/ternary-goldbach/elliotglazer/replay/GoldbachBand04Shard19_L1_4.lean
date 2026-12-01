import GoldbachBand04Common
import GoldbachBand04Shard19_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_32 : Covered 41943819266 41948013570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_33 : Covered 41948013570 41952207874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_34 : Covered 41952207874 41956402178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_35 : Covered 41956402178 41960596482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_36 : Covered 41960596482 41964790786 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_37 : Covered 41964790786 41968985090 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_38 : Covered 41968985090 41973179394 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_39 : Covered 41973179394 41977373698 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
