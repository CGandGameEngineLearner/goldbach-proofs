import GoldbachBand06Common
import GoldbachBand06Shard9_L0_4
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr9_32 : Covered 72545461250 72549655554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_33 : Covered 72549655554 72553849858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_34 : Covered 72553849858 72558044162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_35 : Covered 72558044162 72562238466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_36 : Covered 72562238466 72566432770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_37 : Covered 72566432770 72570627074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_38 : Covered 72570627074 72574821378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr9_39 : Covered 72574821378 72579015682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r9_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
