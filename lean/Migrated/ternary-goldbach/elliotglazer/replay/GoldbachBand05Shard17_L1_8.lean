import GoldbachBand05Common
import GoldbachBand05Shard17_L0_8
namespace SmallGoldbach.GoldbachBand05
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr17_64 : Covered 55499809794 55504004098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_65 : Covered 55504004098 55508198402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_66 : Covered 55508198402 55512392706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_67 : Covered 55512392706 55516587010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_68 : Covered 55516587010 55520781314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_69 : Covered 55520781314 55524975618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_70 : Covered 55524975618 55529169922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr17_71 : Covered 55529169922 55533364226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r17_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand05
