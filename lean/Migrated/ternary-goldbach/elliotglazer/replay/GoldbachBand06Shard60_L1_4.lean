import GoldbachBand06Common
import GoldbachBand06Shard60_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr60_32 : Covered 99925877762 99930072066 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_33 : Covered 99930072066 99934266370 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_34 : Covered 99934266370 99938460674 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_35 : Covered 99938460674 99942654978 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_36 : Covered 99942654978 99946849282 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_37 : Covered 99946849282 99951043586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_38 : Covered 99951043586 99955237890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr60_39 : Covered 99955237890 99959432194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r60_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
