import GoldbachBand04Common
import GoldbachBand04Shard23_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr23_32 : Covered 44091302914 44095497218 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_33 : Covered 44095497218 44099691522 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_34 : Covered 44099691522 44103885826 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_35 : Covered 44103885826 44108080130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_36 : Covered 44108080130 44112274434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_37 : Covered 44112274434 44116468738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_38 : Covered 44116468738 44120663042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr23_39 : Covered 44120663042 44124857346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r23_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
