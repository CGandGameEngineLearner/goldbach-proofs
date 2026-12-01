import GoldbachBand03Common
import GoldbachBand03Shard0_L0_4
namespace SmallGoldbach.GoldbachBand03
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr0_32 : Covered 22079595522 22083789826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_33 : Covered 22083789826 22087984130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_34 : Covered 22087984130 22092178434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_35 : Covered 22092178434 22096372738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_36 : Covered 22096372738 22100567042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_37 : Covered 22100567042 22104761346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_38 : Covered 22104761346 22108955650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_39 : Covered 22108955650 22113149954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand03
