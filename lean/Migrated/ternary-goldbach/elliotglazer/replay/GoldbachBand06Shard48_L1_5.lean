import GoldbachBand06Common
import GoldbachBand06Shard48_L0_5
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr48_40 : Covered 93516981250 93521175554 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_40 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_41 : Covered 93521175554 93525369858 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_41 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_42 : Covered 93525369858 93529564162 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_43 : Covered 93529564162 93533758466 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_43 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_44 : Covered 93533758466 93537952770 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_44 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_45 : Covered 93537952770 93542147074 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_45 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_46 : Covered 93542147074 93546341378 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_46 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr48_47 : Covered 93546341378 93550535682 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r48_47 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
