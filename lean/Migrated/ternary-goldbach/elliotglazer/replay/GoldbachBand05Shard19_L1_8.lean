import GoldbachBand05Common
import GoldbachBand05Shard19_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr19_64 : Covered 56573551618 56577745922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_65 : Covered 56577745922 56581940226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_66 : Covered 56581940226 56586134530 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_67 : Covered 56586134530 56590328834 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_68 : Covered 56590328834 56594523138 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_69 : Covered 56594523138 56598717442 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_70 : Covered 56598717442 56602911746 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr19_71 : Covered 56602911746 56607106050 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r19_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
