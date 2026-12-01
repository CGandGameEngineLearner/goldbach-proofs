import GoldbachBand04Common
import GoldbachBand04Shard24_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr24_32 : Covered 44628173826 44632368130 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_33 : Covered 44632368130 44636562434 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_34 : Covered 44636562434 44640756738 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_35 : Covered 44640756738 44644951042 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_36 : Covered 44644951042 44649145346 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_37 : Covered 44649145346 44653339650 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_38 : Covered 44653339650 44657533954 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr24_39 : Covered 44657533954 44661728258 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r24_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
