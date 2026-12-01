import GoldbachBand06Common
import GoldbachBand06Shard42_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr42_40 : Covered 90295755778 90299950082 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_41 : Covered 90299950082 90304144386 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_42 : Covered 90304144386 90308338690 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_43 : Covered 90308338690 90312532994 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_44 : Covered 90312532994 90316727298 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_45 : Covered 90316727298 90320921602 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_46 : Covered 90320921602 90325115906 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr42_47 : Covered 90325115906 90329310210 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r42_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
