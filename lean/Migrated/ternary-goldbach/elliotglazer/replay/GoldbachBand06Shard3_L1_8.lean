import GoldbachBand06Common
import GoldbachBand06Shard3_L0_8
namespace SmallGoldbach.GoldbachBand06
open SmallGoldbach
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem pr3_64 : Covered 69458453506 69462647810 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_64 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_65 : Covered 69462647810 69466842114 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_65 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_66 : Covered 69466842114 69471036418 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_66 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_67 : Covered 69471036418 69475230722 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_67 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_68 : Covered 69475230722 69479425026 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_68 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_69 : Covered 69479425026 69483619330 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_69 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_70 : Covered 69483619330 69487813634 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_70 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pr3_71 : Covered 69487813634 69492007938 := checked_interval (halo := 3200) Power10.certifiedSource fac_eq r3_71 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end SmallGoldbach.GoldbachBand06
