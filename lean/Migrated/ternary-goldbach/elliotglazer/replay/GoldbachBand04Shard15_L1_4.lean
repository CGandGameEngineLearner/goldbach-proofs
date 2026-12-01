import GoldbachBand04Common
import GoldbachBand04Shard15_L0_4
namespace SmallGoldbach.GoldbachBand04
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr15_32 : Covered 39796335618 39800529922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_32 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_33 : Covered 39800529922 39804724226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_33 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_34 : Covered 39804724226 39808918530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_34 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_35 : Covered 39808918530 39813112834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_35 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_36 : Covered 39813112834 39817307138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_36 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_37 : Covered 39817307138 39821501442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_37 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_38 : Covered 39821501442 39825695746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr15_39 : Covered 39825695746 39829890050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r15_39 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand04
