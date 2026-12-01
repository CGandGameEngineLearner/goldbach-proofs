import GoldbachBand01Common
import GoldbachBand01Shard0_L0_4
namespace SmallGoldbach.GoldbachBand01
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr0_32 : Covered 11342177282 11346371586 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_33 : Covered 11346371586 11350565890 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_34 : Covered 11350565890 11354760194 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_35 : Covered 11354760194 11358954498 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_36 : Covered 11358954498 11363148802 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_37 : Covered 11363148802 11367343106 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_38 : Covered 11367343106 11371537410 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr0_39 : Covered 11371537410 11375731714 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r0_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand01
