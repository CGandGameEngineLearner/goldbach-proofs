import GoldbachBand03Common
import GoldbachBand03Shard9_L0_0
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_0 : Covered 26777216002 26781410306 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_1 : Covered 26781410306 26785604610 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_2 : Covered 26785604610 26789798914 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_3 : Covered 26789798914 26793993218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_4 : Covered 26793993218 26798187522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_5 : Covered 26798187522 26802381826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_6 : Covered 26802381826 26806576130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_7 : Covered 26806576130 26810770434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
