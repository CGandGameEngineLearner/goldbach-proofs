import GoldbachBand04Common
import GoldbachBand04Shard2_L0_2
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr2_16 : Covered 32749904898 32754099202 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_17 : Covered 32754099202 32758293506 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_18 : Covered 32758293506 32762487810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_19 : Covered 32762487810 32766682114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_20 : Covered 32766682114 32770876418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_20 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_21 : Covered 32770876418 32775070722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_21 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_22 : Covered 32775070722 32779265026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_22 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr2_23 : Covered 32779265026 32783459330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r2_23 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
