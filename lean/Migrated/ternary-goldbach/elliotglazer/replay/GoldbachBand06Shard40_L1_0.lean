import GoldbachBand06Common
import GoldbachBand06Shard40_L0_0
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr40_0 : Covered 89054241794 89058436098 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_1 : Covered 89058436098 89062630402 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_2 : Covered 89062630402 89066824706 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_3 : Covered 89066824706 89071019010 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_4 : Covered 89071019010 89075213314 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_5 : Covered 89075213314 89079407618 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_6 : Covered 89079407618 89083601922 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr40_7 : Covered 89083601922 89087796226 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r40_7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
