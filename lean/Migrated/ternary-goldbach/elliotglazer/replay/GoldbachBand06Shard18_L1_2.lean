import GoldbachBand06Common
import GoldbachBand06Shard18_L0_2
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr18_16 : Covered 77310190594 77314384898 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_17 : Covered 77314384898 77318579202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_18 : Covered 77318579202 77322773506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_19 : Covered 77322773506 77326967810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_20 : Covered 77326967810 77331162114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_21 : Covered 77331162114 77335356418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_22 : Covered 77335356418 77339550722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr18_23 : Covered 77339550722 77343745026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r18_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
