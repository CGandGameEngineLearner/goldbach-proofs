import GoldbachBand04Common
import GoldbachBand04Shard15_L0_5
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_40 : Covered 39829890050 39834084354 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_41 : Covered 39834084354 39838278658 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_42 : Covered 39838278658 39842472962 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_43 : Covered 39842472962 39846667266 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_44 : Covered 39846667266 39850861570 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_45 : Covered 39850861570 39855055874 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_46 : Covered 39855055874 39859250178 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_47 : Covered 39859250178 39863444482 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
